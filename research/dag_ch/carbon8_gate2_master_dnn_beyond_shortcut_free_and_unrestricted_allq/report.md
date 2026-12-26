# Carbon #8 · Pushing Unrestricted Gate 2 (`MasterDNN`) Beyond Shortcut-Free Digraphs & Twin-Gram Ridge-Leverage PSD Certificates ($\forall q \ge 2$)

**Abstract.** In `DATG #108`, unrestricted Gate 2 (`MasterDNN`, $c_D \ge 1$) was established for every sinkless digraph free of alternative walks of lengths $2, \dots, s+1$ across arcs (`Thm 2`, Construction A) and for shortcut-free cores augmented by outdegree-one group insertions (`§4`, Constructions A and B), while allowing short-comparable twins incurred an asymptotic $O(1/q)$ loss under bounded star short-comparability chromatic number $l$ (`Thm 3`, $c_D \ge 1 - (1 - 1/(2l))/q$ for $q \ge (10^4 l)^4$). This paper pushes **exact level-one unrestricted Gate 2 ($c_D \ge 1$, $\forall q \ge 2$)** decisively into dense transitive-triple and arbitrary-shortcut regimes, sharpens the structural exclusions on hypothetical unrestricted separators ($c_D < 1$?), and introduces two parameter-free positive semidefinite weighted all-$q$ Caccetta–Häggkvist (CH) certificates with exact positive-equality rigidity and strict bidirectional separations at every cutoff $q \ge 2$.

Specifically, all proofs below are $100\%$ pure sovereign DATG across all integers $q \ge 2$ (with zero low-$q$-only casework and zero tournament chiseling):
1. **Unrestricted Gate 2 ($c_D \ge 1$) with Dense Transitive Triples, Arbitrary Forward-Shortcut DAGs, Unbounded $l \to \infty$, and Sources (§2–§3):**
   - *Horizon-sink walk geometry (`Lemma 2.1`):* Whenever each open reach ball $H_j(i)$ ($1 \le j < s$) contains an induced sink $i_j$ (automatic whenever open $(s-1)$-balls are acyclic, regardless of dense transitive triangles or arbitrary forward-shortcut DAGs), the local walk matrix $R$ satisfies $\operatorname{Sym}(RM) \le \Omega - \alpha I$ unconditionally and leaves guaranteed doubled spare slack $p_d \ge 1/q$ on every non-sink target at exact distance $d < s$.
   - *Unified difference-square + rerouting + clean-saddle certificate (`Theorem 2.2` & `Theorem 2.3`):* Fusing Construction A's fractional incidence difference-square Gram, Construction B's inserted-fiber initial-mass rerouting, Lemma 2.1's core horizon-sink walks, and clean-saddle extraction ($\tau_{\mathrm{clean}}^{\mathrm{pack}} = \tau_{\mathrm{clean}}^{\mathrm{cov}}$) proves **exact $c_D \ge 1$ ($\forall q \ge 2$)** simultaneously in the presence of **sources, dense transitive-shortcut DAGs, and non-junction triangle insertions**. On an explicit infinite all-$q$ ($q \ge 3$) family of strong, prime, period-one, two-sided irregular, nonnormal `QFree(q)` digraphs with dense transitive triangles, we prove $c_P = L_q < 1 = c_D$ while `#108` Constructions A and B, `#104 Prop II.2`, `#105 (1.11)`, and the uniform dual all fail.
   - *Bilateral arithmetic-ramp kernel (`Theorem 2.4`) & multi-skip quotient Laplacian PSD certificate (`Theorem 2.5`):* When *every* vertex starts $\Omega(d^2)$ transitive triangles ($V_{\mathrm{clean}} = \varnothing$) and the local comparability coloring number $l = d \to \infty$ is arbitrarily large, an explicit all-$q$ bilateral arithmetic-ramp kernel $c_k^{(q)}$ ($-(s-1) \le k \le s-1$) proves $1 \le c_P \le c_D$ on multi-skip layered, poset-interval, and doubly-stochastic-spine digraphs ($\forall q \ge 2, \forall d \ge 1$). For **arbitrarily imbalanced layer sizes with sources** (where no cycle cover exists and even $c_P < 1$ can fail), lifting a max-skip quotient transport with a PSD Laplacian difference-square penalty proves **exact $c_D \ge 1$ ($\forall q \ge 2, \forall d \ge 1$)**.
   - *Master relay difference-square identity (`Theorem 3.1`) & cutoff-free horizon-sink $l$-coloring (`Theorem 3.2`):* A local harmonic-relay Gram identity cancels both 1-step and 2-step products of any row-stochastic transition matrix onto pure twin pairs and isolates the exact degree-ratio bottleneck of `#108 §2.1`'s affine plane. Under horizon-sinks, `#108 Thm 3`'s threshold $q \ge (10^4 l)^4$ drops completely, yielding $c_D \ge 1 - (1 - 1/l)b$ for **every $q \ge 2$ and every $l \ge 1$**, which we prove is algebraically sharp for unrerouted walk-plus-colored-incidence decompositions.
2. **Structural & Algebraic Obstructions to Hypothetical Unrestricted Separators ($c_D < 1$?) (§4):**
   - *Universal small-order closure (`Theorem 4.1`):* Every sinkless `QFree(q)` digraph of order $n \le q + 2$ ($\forall q \ge 2$) satisfies $c_D(G) \ge 1$.
   - *Complete rank-2 DNN = CP factorization & non-CP cone boundary (`Theorem 4.2`):* Every rank-$2$ doubly nonnegative matrix admits an exact nonnegative factorization $Y = x x^\top + y y^\top$ ($x, y \in \mathbb{R}_+^n$) whose zero-pattern on nonzero rows is a complete bipartite graph $A_x \times A_y$; arbitrary-rank disjoint-support completely positive separators are excluded modulo `#102` scalar twin visibility; unique-minimizer extreme separators of rank $p$ require $Z \ge \frac{p(p+1)}{2} - 1$ orthogonal positive-row pairs; and any non-completely-positive DNN separator strictly requires **both $n \ge 5$ and $\operatorname{rank}(Y) \ge 3$**.
   - *Orbit-concavity compression & coupled-return affine diagnosis (`Proposition 4.3`):* Averaging any DNN dual witness over an automorphism subgroup $\Pi \le \mathrm{Aut}(G)$ weakly increases $D_E(Y) - \langle S, Y \rangle$, showing why closing `#108 §2.1`'s zero-score private return paths inflates $\langle S, Y \rangle$ past $D_{\mathrm{all}}(Y)$. Universal unrestricted Gate 2 remains open for $n \ge q + 3$.
3. **Two Parameter-Free Intrinsic Twin-Gram Ridge-Leverage PSD Certificates (§5, $\forall q \ge 2$):**
   - From the strictly positive definite twin-regularized Gram operators $G_{\mathrm{out}} = I + J + A A^\top \succ 0$ and $G_{\mathrm{in}} = I + J + A^\top A \succ 0$, we extract the parameter-free ridge-leverage PSD operators $R_{\mathrm{out}} = I - G_{\mathrm{out}}^{-1} \succeq 0$ and $R_{\mathrm{in}} = I - G_{\mathrm{in}}^{-1} \succeq 0$ and their normalized diagonal laws $p^{\mathrm{out}}, p^{\mathrm{in}} \in \Delta(V)$. We prove exact positive-equality characterizations (`Theorem 5.2`) and strict bidirectional separations (`Theorem 5.3`) across **every cutoff $q \ge 2$ (including $q = 2$)** on explicit infinite families of strong, prime, period-one, two-sided irregular, nonnormal, dense-transitive-triangle `QFree(q)` digraphs where `#108` Constructions A and B, `#104 Prop II.2`, and the uniform dual all fail.

All finite certificates, rational $L D L^\top$ factorizations, and family checks are verified in exact rational arithmetic (`int` and `fractions.Fraction`, zero floats) by [`verify_carbon8.py`](./verify_carbon8.py). No Lean formalization is claimed here, and unrestricted CH remains open.

---

## 1. Conventions, Gate 2 Programs, and the Two Shortcut Barriers

Fix an integer $q \ge 2$. Every digraph $G = (V, E)$ below is finite, simple, nonempty, sinkless ($\delta^+(G) \ge 1$), and in $\mathrm{QFree}(q)$ (free of positive closed walks of length at most $q$, equivalently free of directed cycles of length at most $q$). Let $n = |V|$, let $A \in \{0, 1\}^{V \times V}$ denote tail-row adjacency ($A_{ij} = 1 \iff i \to j$), and write $O(i) = \{j \in V : i \to j\}$ and $I(i) = \{j \in V : j \to i\}$. Put
$$
M = I + qA, \qquad g = q + 1, \qquad r = \lfloor q/2 \rfloor, \qquad s = \lceil q/2 \rceil, \qquad \operatorname{Sym} X = \frac{X + X^\top}{2}.
$$
Let $H_j \in \{0, 1\}^{V \times V}$ record existence of a positive directed walk of length $1$ through $j$ ($H_0 = 0$), and define the bare and twin-completed symmetric masks
$$
\Omega = \operatorname{Sym} \mathbf{1}[I + H_s + H_r^\top > 0], \qquad
S = \operatorname{Sym} \mathbf{1}[I + H_s + H_r^\top + A A^\top + A^\top A > 0], \qquad
\Gamma = S - \Omega \ge 0,
$$
where Boolean indicators precede symmetrization (`DATG #108 §1`, `DATG #99 §D`). Note that $(A A^\top + A^\top A)_{ij} > 0$ (sharing a successor or a predecessor) is symmetric in $(i, j)$, so $S_{ij} = 1$ ($2 S_{ij} = 2$ in doubled units) on every twin pair.

For row-support constraint sets $E_i \subseteq V$, the Gate 2 primal at level $c \ge 0$ is
$$
Q \ge 0, \qquad Q \mathbf{1} = c \mathbf{1}, \qquad \operatorname{supp} Q_{i:} \subseteq E_i \ (\forall i \in V), \qquad K = K^\top \succeq 0, \qquad \operatorname{Sym}(Q M) + K \le S, \tag{1.1}
$$
where all inequalities except $K \succeq 0$ are entrywise. Following `DATG #108`, write:
- $c_D(G)$ for the maximum level $c$ with unrestricted rows $E_i = V$ (`MasterDNN`; Gate 2 asks for $c_D(G) \ge 1$),
- $c_F(G)$ for forward-restricted rows $E_i = \{i\} \cup H_{s-1}(i)$,
- $c_P(G)$ for unrestricted rows with zero PSD term ($K = 0$).

By conic duality and closedness of the compact row-simplex image plus the PSD and entrywise-nonnegative cones (`DATG #99 (F1)`, `DATG #108 (2)`), setting $d_i^E(Y) = \min_{j \in E_i} (M Y_{i:}^\top)_j$ and $D_E(Y) = \sum_{i \in V} d_i^E(Y)$, feasibility of `(1.1)` at level $c$ is equivalent to
$$
\langle S, Y \rangle \ge c D_E(Y) \qquad \text{for every symmetric } Y \ge 0,\ Y \succeq 0, \tag{1.2}
$$
and deleting $Y \succeq 0$ characterizes $c_P(G)$. Whenever $c_D(G) \ge 1$, evaluating at $Y = x x^\top$ for $x \in \mathbb{R}_+^V$ yields weighted all-$q$ CH:
$$
(\mathbf{1}^\top x) \min_{i \in V} (M x)_i \le x^\top Q M x \le x^\top (S - K) x \le x^\top S x \le (\mathbf{1}^\top x)^2. \tag{1.3}
$$

Recall also the half-radius walk profile (`DATG #108 (3)`): set $t_j = 1 + [2j \le q]$ for $1 \le j \le s$ (so $\sum_{j=1}^s t_j = q$), and define backwards
$$
p_s = 0, \qquad q p_{j-1} = t_j - p_j \quad (1 \le j \le s), \qquad \alpha = 1 - p_0, \qquad b = \frac{\alpha}{g}, \qquad \gamma = q b, \qquad L_q = \sum_{j=0}^{s-1} p_j = 1 - b. \tag{1.4}
$$
For $q = 2$, $s = r = 1$, $p_0 = 1$, $\alpha = b = \gamma = 0$, $L_2 = 1$, and $Q = I, K = 0$ gives $\operatorname{Sym}(IM) = I + A + A^\top = \Omega \le S$ on every `QFree(2)` digraph. For every $q \ge 3$, $0 < b < 1/q \le p_1 \le 2/q$, $0 < \gamma < \alpha < 1$, and $p_0 + b + \gamma = 1$.

### 1.1. Exact diagnosis of the two shortcut barriers in `DATG #108`

A digraph is *shortcut-free through $s + 1$* if no arc $u \to w$ admits an alternative directed walk from $u$ to $w$ of length in $\{2, \dots, s + 1\}$ (equivalently, every outgoing star $O(k)$ and every incoming star $I(j)$ is pairwise incomparable under $H_s$). When transitive triangles ($u \to v \to w$ and $u \to w$) or short shortcuts are present, `#104 Prop II.2` and `#108` Constructions A and B break at **two distinct places**:
1. **Walk-exit collision in $R$:** Along a naive walk $i = i_0 \to i_1 \to \dots \to i_{s-1}$, if $i_0 \to i_1 \to w$ and $i_0 \to w$, then $w \in O(i_0) \cap O(i_1)$ receives $(R M)_{iw} \ge q p_0 + q p_1 = 2 + (q - 1) p_1 > 2$, immediately violating the maximum doubled budget $2 S_{iw} = 2$.
2. **Comparable-twin mask saturation ($\Gamma_{xy} = 0$):** Even when $R$ satisfies $\operatorname{Sym}(R M) \le \Omega - \alpha I$, if two vertices $x \ne y$ are twins (say $k \to x$ and $k \to y$, or $x \to z$ and $y \to z$) **and** short-comparable (say $x \to y$, so $d_G(x, y) = 1 \le r$), then $\Omega_{xy} = 1$ and $S_{xy} = 1$ simultaneously! Because $S$ is a Boolean union prior to symmetrization,
   $$
   \Gamma_{xy} = S_{xy} - \Omega_{xy} = 1 - 1 = 0.
   $$
   If $(R M)_{xy} = q p_0 + p_1 = 2$ already saturates the pair $(x, y)$, any positive off-diagonal weight placed on $(x, y)$ by Construction A's difference-square identity `(7)` overloads $(x, y)$ past $S_{xy} = 1$.

Sections 2 and 3 overcome both barriers at **exact level $c_D \ge 1$ ($\forall q \ge 2$)** by four complementary mechanisms: horizon-sink walk selection, clean-saddle rerouted fractional incidence, bilateral arithmetic-ramp kernels, and multi-skip quotient Laplacian difference squares.

---

## 2. Unrestricted Gate 2 ($c_D \ge 1$) Beyond Shortcut-Free Digraphs ($\forall q \ge 2$)

### 2.1. Horizon-sink walk selection and the non-sink spare-slack dichotomy

Call a vertex $w \in H_j(i)$ ($1 \le j < s$) a **horizon-sink** of $H_j(i)$ if $O(w) \cap H_j(i) = \varnothing$ (that is, $w$ is a sink in the induced subgraph $G[H_j(i)]$). Note that horizon-sinks exist for all $i \in V$ and $1 \le j < s$ whenever every induced open $(s-1)$-ball $G[H_{s-1}(i)]$ is acyclic — a property allowing **arbitrary transitive closures, arbitrary forward-shortcut DAGs, poset intervals, and multi-layer skips**, and holding automatically whenever $|H_{s-1}(i)| \le q$ by $\mathrm{QFree}(q)$.

**Lemma 2.1 (Horizon-sink walk bound & spare-slack dichotomy, $\forall q \ge 2$).** *Let $G = (V, E) \in \mathrm{QFree}(q)$ ($q \ge 2$) be sinkless, and suppose that for every $i \in V$ and every $1 \le j < s$ there exists a horizon-sink $i_j \in H_j(i)$ with $O(i_j) \cap H_j(i) = \varnothing$. Set $i_0 = i$ and form the row matrix $R$ with rows $R_i = \sum_{j=0}^{s-1} p_j e_{i_j}^\top$. Then:*
1. *For every $i \in V$ and $1 \le j < s$, $i_j$ lies at exact directed distance $d_G(i, i_j) = j$ and satisfies $O(i_j) \subseteq H_{j+1}(i) \setminus H_j(i)$. In particular, the $s$ atoms $i_0, i_1, \dots, i_{s-1}$ are distinct and their outgoing stars $O(i_0), \dots, O(i_{s-1})$ are pairwise disjoint at their earliest arrival depths.*
2. *The matrix inequality*
   $$
   \operatorname{Sym}(R M) \le \Omega - \alpha I \tag{2.1}
   $$
   *holds entrywise regardless of transitive triples or shortcuts in $G$.*
3. *(Non-sink spare-slack clause.) If $y \in V \setminus \{i\}$ lies at exact distance $d = d_G(i, y) \in \{1, \dots, s - 1\}$ and is **not** a horizon-sink of $H_d(i)$ (for instance, whenever $i \to y \to z$ and $i \to z$ form a transitive triangle, so $d = 1$ and $z \in O(y) \cap H_1(i)$), then $(R M)_{yi} = 0$ and $(R M)_{iy} \le q p_{d-1} = 2 - p_d$, leaving doubled budget slack at least $p_d \ge 1/q$ on $(i, y)$.*

**Proof.** For (1), fix $i \in V$ and $1 \le j < s$. By sinklessness of $G$, choose $w \in O(i_j)$. Could $w = i$? Since $i_j \in H_j(i)$, there is a positive walk from $i$ to $i_j$ of length $\le j \le s - 1$, so $i_j \to i$ would close a positive walk of length $\le s \le q$, contradicting $\mathrm{QFree}(q)$. Thus $w \ne i$. Since $i_j \in H_j(i)$, $1 \le d_G(i, w) \le d_G(i, i_j) + 1 \le j + 1$, so $w \in H_{j+1}(i)$. By the horizon-sink condition $O(i_j) \cap H_j(i) = \varnothing$, $w \notin H_j(i)$, which forces $d_G(i, w) = j + 1$ and hence $d_G(i, i_j) \ge j$. Together with $i_j \in H_j(i)$ this proves $d_G(i, i_j) = j$ and $O(i_j) \subseteq H_{j+1}(i) \setminus H_j(i)$.

For (2), check diagonal and off-diagonal entries of $R M = R(I + qA)$:
- **Diagonal $(i, i)$:** Since $d_G(i, i_j) = j \ge 1$ for $1 \le j < s$, $i_j \ne i$; and by $\mathrm{QFree}(q)$, $i \notin O(i_j)$ for all $0 \le j < s$ (as $j + 1 \le s \le q$). Hence $(R M)_{ii} = p_0 = 1 - \alpha = (\Omega - \alpha I)_{ii}$.
- **Off-diagonal $(i, y)$ ($y \ne i$):** Write $d = d_G(i, y) \in \{1, 2, \dots\} \cup \{\infty\}$.
  - If $d > s$: for every $0 \le j < s$, $d_G(i, i_j) = j < s < d$ gives $i_j \ne y$, and $O(i_j) \subseteq H_{j+1}(i) \subseteq H_s(i)$ gives $y \notin O(i_j)$. Thus $(R M)_{iy} = 0$.
  - If $1 \le d \le s$: examine each term $j \in \{0, \dots, s - 1\}$ in $(R M)_{iy} = \sum_{j=0}^{s-1} p_j ([i_j = y] + q [y \in O(i_j)])$:
    - For $0 \le j < d - 1$: $d_G(i, i_j) = j < d$ and $O(i_j) \subseteq H_{j+1}(i)$ with $j + 1 < d = d_G(i, y)$, so $i_j \ne y$ and $y \notin O(i_j)$.
    - For $j = d - 1$: $d_G(i, i_{d-1}) = d - 1 < d$ implies $i_{d-1} \ne y$, so this term contributes $q p_{d-1} [y \in O(i_{d-1})] \le q p_{d-1}$.
    - For $j = d$ (present only when $d \le s - 1$): since $y \in H_d(i)$ and $O(i_d) \cap H_d(i) = \varnothing$, $y \notin O(i_d)$, so this term contributes $p_d [i_d = y] \le p_d$.
    - For $d < j \le s - 1$: $d_G(i, i_j) = j > d$ gives $i_j \ne y$, and $y \in H_d(i) \subset H_j(i)$ combined with $O(i_j) \cap H_j(i) = \varnothing$ gives $y \notin O(i_j)$.
    Summing over all $0 \le j < s$ yields $(R M)_{iy} \le q p_{d-1} + p_d = t_d = 1 + [2d \le q]$ (using $p_s = 0$ at $d = s$).
  - Now symmetrize $(i, y)$ ($i \ne y$): if both $(R M)_{iy} > 0$ and $(R M)_{yi} > 0$, then $d_G(i, y) \le s$ and $d_G(y, i) \le s$; since $d_G(i, y) + d_G(y, i) \ge q + 1$ by $\mathrm{QFree}(q)$, necessarily $q$ is odd and $d_G(i, y) = d_G(y, i) = s$, where $t_s = 1$, giving $(R M)_{iy} + (R M)_{yi} \le 1 + 1 = 2 = 2 \Omega_{iy}$. If only one direction is positive, say $1 \le d = d_G(i, y) \le s$ and $(R M)_{yi} = 0$, then either $2d \le q$ (so $d \le r$, giving $y \in H_s(i) \cap H_r(i)$ and $2 \Omega_{iy} = 2 = t_d \ge (R M)_{iy}$) or $2d > q$ (so $q$ is odd, $d = s$, $y \in H_s(i)$, and $2 \Omega_{iy} \ge 1 = t_s \ge (R M)_{iy}$). Thus `(2.1)` holds everywhere.

For (3), if $1 \le d = d_G(i, y) \le s - 1$ and $y$ is not a horizon-sink of $H_d(i)$, then $i_d \ne y$, dropping the $j = d$ term $p_d [i_d = y]$ to $0$. Moreover $d_G(y, i) \ge q + 1 - d \ge q + 2 - s \ge s + 1$ (as $2s - 1 \le q$), so $(R M)_{yi} = 0$. Since $d \le s - 1 \le r$, $t_d = 2$ and $2 \Omega_{iy} = 2$, giving $(R M)_{iy} + (R M)_{yi} \le q p_{d-1} = 2 - p_d$. $\square$

---

### 2.2. Unified intrinsic difference-square + rerouting + clean-saddle certificate

We now fuse Construction A's fractional packing-covering difference-square Gram (`DATG #108 (7)`), `#108 §4.1`'s outdegree-one fiber rerouting, Lemma 2.1's horizon-sink walks, and **clean-saddle extraction** so that **sources, dense transitive-shortcut DAGs, and non-junction triangle insertions** are handled simultaneously at exact level $c_D \ge 1$.

Let $C = (V_C, E_C) \in \mathrm{QFree}(q)$ ($q \ge 2$) be a sinkless core digraph. Define:
- the **exit-clean vertex set** of $C$:
  $$
  C_{\mathrm{clean}} := \big\{ k \in V_C : \text{for all distinct } u, v \in O_C(k),\ u \notin H_s^C(v) \text{ and } v \notin H_s^C(u) \big\};
  $$
- the **entrance-clean twin-clique family** of $C$:
  $$
  \mathcal{M}_{\mathrm{clean}}(C) := \big\{ U \subseteq V_C : U \ne \varnothing,\ \exists j \in V_C \text{ with } U \subseteq I_C(j),\ \text{and } \forall u \ne v \in U,\ u \notin H_s^C(v) \big\}.
  $$
Consider the dual-feasible clean fractional packing and covering quantities
$$
\tau_{\mathrm{clean}}^{\mathrm{pack}}(C) := \max \left\{ \sum_{k \in C_{\mathrm{clean}}} \lambda_k : \sum_{k \in C_{\mathrm{clean}} \cap I_C(v)} \lambda_k \le 1 \ (\forall v \in V_C),\ \lambda \ge 0 \right\}, \tag{2.2}
$$
$$
\tau_{\mathrm{clean}}^{\mathrm{cov}}(C) := \min \left\{ \sum_{U \in \mathcal{M}_{\mathrm{clean}}(C)} \mu_U : \sum_{U \ni i} \mu_U \ge 1 \ (\forall i \in V_C),\ \mu \ge 0 \right\}. \tag{2.3}
$$
Note that weak inequality $\tau_{\mathrm{clean}}^{\mathrm{pack}}(C) \le \tau_{\mathrm{clean}}^{\mathrm{cov}}(C)$ holds automatically on every core $C$: for any feasible $(\lambda, \mu)$, choosing a witness successor $j_U \in V_C$ with $U \subseteq I_C(j_U)$ for each $U \in \mathcal{M}_{\mathrm{clean}}(C)$ gives
$$
\sum_{k \in C_{\mathrm{clean}}} \lambda_k \le \sum_{k \in C_{\mathrm{clean}}} \lambda_k \sum_{U \ni k} \mu_U = \sum_{U} \mu_U \sum_{k \in C_{\mathrm{clean}} \cap U} \lambda_k \le \sum_{U} \mu_U \sum_{k \in C_{\mathrm{clean}} \cap I_C(j_U)} \lambda_k \le \sum_{U} \mu_U.
$$
Recall `#108 §4.1`'s insertion operation: mark any subset $Y_{\mathrm{mark}} \subseteq \{y \in V_C : |O_C(y)| = 1\}$ (possibly $Y_{\mathrm{mark}} = \varnothing$, in which case $G = C$), writing $O_C(y) = \{v_y\}$. For each $y \in Y_{\mathrm{mark}}$, adjoin a disjoint nonempty vertex set $W_y$ with a distinguished representative $o_y \in W_y$, retain all core arcs $E_C$, include $y \to o_y$ and $w \to v_y$ for all $w \in W_y$ and $w \to o_y$ for all $w \in W_y \setminus \{o_y\}$, require $O_G(o_y) = \{v_y\}$ and ensure no core vertex other than $y$ sends an arc into $W_y$, while permitting arbitrary additional arcs out of $y$ into $W_y$ and out of $W_y \setminus \{o_y\}$ into $V(G)$ subject only to $G \in \mathrm{QFree}(q)$. Write $\rho(i) = i$ for $i \in V_C$ and $\rho(i) = y$ for $i \in W_y$.

**Theorem 2.2 (Unified intrinsic difference-square + rerouting + clean-saddle certificate, $\forall q \ge 2$).** *Let $G \in \mathrm{QFree}(q)$ ($q \ge 2$) be obtained from a sinkless core $C$ by the insertion operation above (allowing $Y_{\mathrm{mark}} = \varnothing$ and arbitrary sources in $C$). Suppose:*
1. *(Core horizon-sinks)* *For every $x \in V_C$ and every $1 \le j < s$, $H_j^C(x)$ admits a core horizon-sink $x_j \in H_j^C(x)$ ($O_C(x_j) \cap H_j^C(x) = \varnothing$); and*
2. *(Clean-saddle equality)* *$\tau_{\mathrm{clean}}^{\mathrm{pack}}(C) = \tau_{\mathrm{clean}}^{\mathrm{cov}}(C) =: \tau > 0$.*

*Then $G$ satisfies unrestricted Gate 2 ($c_D(G) \ge 1$) via an explicit rational certificate $(Q, K)$ of the form $Q = R' + b T, K = K_b$. In particular, this includes every shortcut-envelope obtained from any sinkless shortcut-free core $C_0$ (with optimal packing-covering pair $(\lambda^0, \mu^0)$) by adding **arbitrary $\mathrm{QFree}(q)$-preserving forward-shortcut DAGs** out of $V_{C_0} \setminus \operatorname{supp}(\lambda^0)$ that create no short walks of length $\le s$ inside the active predecessor stars of $\operatorname{supp}(\mu^0)$, followed by arbitrary `#108 §4.1` group insertions.*

**Proof.** At $q = 2$, $b = 0$ and $Q = I, K = 0$ satisfies `(1.1)` at $c = 1$. Assume $q \ge 3$.

*Step 1: Rerouted core horizon-sink walks $R'$.* For each $x \in V_C$, choose core horizon-sinks $x_1, \dots, x_{s-1}$ by Hypothesis 1. For each actual root $i \in V(G)$ with $x = \rho(i) \in V_C$, define the initial atom $\iota(i) := o_x$ if $x \in Y_{\mathrm{mark}}$ and $\iota(i) := x$ otherwise, and set
$$
R'_i := p_0 e_{\iota(i)}^\top + \sum_{j=1}^{s-1} p_j e_{x_j}^\top,
$$
so $R' \ge 0$ and $R' \mathbf{1} = L_q \mathbf{1} = (1 - b) \mathbf{1}$. Let us check $\operatorname{Sym}(R' M_G)$ on all vertex pairs:
- **Inside a marked fiber $F_y := \{y\} \cup W_y$ ($y \in Y_{\mathrm{mark}}$):** For $i \in F_y$, $\iota(i) = o_y$, and for $1 \le j < s$, $d_C(y, x_j) = j \le s - 1$ by Lemma 2.1(1). Could $x_j = y$ or $y \in O_C(x_j)$? No, by $\mathrm{QFree}(q)$ on $C$. Since $y$ is the sole core vertex sending arcs into $W_y$, $O_G(x_j) \cap F_y = \varnothing$ as well! Moreover $O_G(o_y) = \{v_y\}$, and $v_y \notin F_y$ (as $y \to v_y$ in $C$ and $y \notin O_C(y)$). Hence on $F_y \times F_y$, the **only** hits of $R' M_G$ come from the direct $I$-term of $p_0 e_{o_y}^\top$: $(R' M_G)_{i, o_y} = p_0$ for all $i \in F_y$ and $(R' M_G)_{i, u} = 0$ for $u \in F_y \setminus \{o_y\}$. Consequently, on $F_y \times F_y$, $\operatorname{Sym}(R' M_G)_{o_y, o_y} = p_0 = 1 - \alpha$, $\operatorname{Sym}(R' M_G)_{u, u} = 0$ for $u \in F_y \setminus \{o_y\}$, and $\operatorname{Sym}(R' M_G)_{u, u'} \le p_0 / 2$ for distinct $u, u' \in F_y$ (all of which share successor $v_y$, so $(S_G)_{u, u'} = 1$).
- **Pairs $(i, u)$ outside a common marked fiber ($\rho(i) \ne \rho(u)$, or $\rho(i) = \rho(u) \notin Y_{\mathrm{mark}}$):** Note first that for every $i \in V(G)$ with $x = \rho(i)$ and every $w \in V_C \setminus \{x\}$, $d_G(i, w) \le d_C(x, w)$: indeed, if $i = x$ this is immediate from $E_C \subseteq E_G$, while if $x \in Y_{\mathrm{mark}}$ and $i \in W_x$, every positive core walk from $x$ begins $x \to v_x$ (as $O_C(x) = \{v_x\}$), which may be replaced by $i \to v_x$ of identical length in $G$. Also, if $x \in Y_{\mathrm{mark}}$, $O_G(\iota(i)) = O_G(o_x) = \{v_x\} = O_C(x)$.
  - If $u \in V_C$: $(R' M_G)_{i, u} = (R^C M_C)_{\rho(i), u}$, where $R^C$ is the core horizon-sink matrix of Lemma 2.1 on $C$.
  - If $u \in W_z$ for some $z \in Y_{\mathrm{mark}}$ ($z \ne \rho(i)$): no walk atom of $R'_i$ lies in $W_z$ (as $\iota(i) \notin W_z$ and $x_1, \dots, x_{s-1} \in V_C$), and the only core vertex pointing into $W_z$ is $z$ itself! By Lemma 2.1(1), the distances $d_C(x, x_j) = j$ ($0 \le j < s$, setting $x_0 = x$) are pairwise distinct, so **at most one** $j \in \{0, \dots, s - 1\}$ can satisfy $x_j = z$ (and at $j = 0$, if $x \in Y_{\mathrm{mark}}$, $\iota(i) = o_x$ only points to $v_x \in V_C$, never into $W_z$). If $x_j = z$ ($0 \le j < s$) and $z \to u$, then $d_G(i, u) \le d_G(i, z) + 1 \le d_C(x, z) + 1 = j + 1 \le s$, and $(R' M_G)_{i, u} = q p_j \le t_{j+1}$.
  - Could both $(R' M_G)_{i, u} > 0$ and $(R' M_G)_{u, i} > 0$ occur when $\rho(i) \ne \rho(u)$? As just established, $(R' M_G)_{i, u} > 0$ implies $d_G(i, u) \le d_1 \le s$ with $(R' M_G)_{i, u} \le t_{d_1}$, and $(R' M_G)_{u, i} > 0$ implies $d_G(u, i) \le d_2 \le s$ with $(R' M_G)_{u, i} \le t_{d_2}$. Since $G \in \mathrm{QFree}(q)$, $d_G(i, u) + d_G(u, i) \ge q + 1$, forcing $q$ odd and $d_1 = d_2 = s$, hence $t_s + t_s = 1 + 1 = 2 = 2 (\Omega_G)_{i, u}$.
  Thus $\operatorname{Sym}(R' M_G)_{i, u} \le (\Omega_G)_{i, u}$ on all cross-fiber pairs, and $\operatorname{Sym}(R' M_G)_{i, i} \le 1 - \alpha$ on all diagonals.

*Step 2: Clean-saddle difference-square Gram on $G$.* Choose rational optimal solutions $(\lambda, \mu)$ of `(2.2)`–`(2.3)` on $C$ with $\sum_{k \in C_{\mathrm{clean}}} \lambda_k = \sum_{U \in \mathcal{M}_{\mathrm{clean}}(C)} \mu_U = \tau > 0$. Lift $(\lambda, \mu)$ from $C$ to $G$ as follows:
- Define $\tilde{\lambda}$ on $V(G)$ by moving each marked weight $\lambda_y$ ($y \in Y_{\mathrm{mark}}$) to its representative $o_y$ ($\tilde{\lambda}_{o_y} := \lambda_y, \tilde{\lambda}_y := 0$), leaving $\tilde{\lambda}_k := \lambda_k$ on $V_C \setminus Y_{\mathrm{mark}}$ and $\tilde{\lambda}_w := 0$ on $W_y \setminus \{o_y\}$. For every active $k \in \operatorname{supp}(\tilde{\lambda})$: if $k = o_y$, $O_G(o_y) = \{v_y\} = O_C(y)$; if $k \in V_C \setminus Y_{\mathrm{mark}}$, no inserted group attaches to $k$, so $O_G(k) = O_C(k)$! Thus the active outgoing stars $w_k := \mathbf{1}_{O_G(k)}$ ($k \in \operatorname{supp}(\tilde{\lambda})$) are **identical** to the core outgoing stars $O_C(k)$! Consequently $A_G^\top \tilde{\lambda} = A_C^\top \lambda \le \mathbf{1}$ and $\mathbf{1}^\top \tilde{\lambda} = \tau$.
- For each $U \in \mathcal{M}_{\mathrm{clean}}(C)$, define $\tilde{U} := U \cup \bigcup_{y \in U \cap Y_{\mathrm{mark}}} W_y$. Since $U \subseteq I_C(j_U)$ and every member of $W_y$ also points to $v_y$ (note: if $y \in U \subseteq I_C(j_U)$ and $y \in Y_{\mathrm{mark}}$, then $O_C(y) = \{v_y\}$ forces $j_U = v_y$!), we have $\tilde{U} \subseteq I_G(j_U)$, so every pair in $\tilde{U}$ shares successor $j_U$ in $G$ (hence $(S_G)_{u, u'} = 1$)! Define $a_i := \sum_{U : i \in \tilde{U}} \mu_U = \sum_{U : \rho(i) \in U} \mu_U \ge 1$ and $h_U(i) := \mathbf{1}_{i \in \tilde{U}} / a_i \in [0, 1]$, so $\sum_U \mu_U h_U = \mathbf{1}$ and $\sum_U \mu_U = \tau$.

Now set $T := \frac{1}{\tau} \mathbf{1} \tilde{\lambda}^\top$, $Q := R' + b T$, and
$$
K_b := \frac{b}{2 \tau} \sum_{U \in \mathcal{M}_{\mathrm{clean}}(C)} \sum_{k \in \operatorname{supp}(\tilde{\lambda})} \mu_U \tilde{\lambda}_k \Big( [h_U - e_k] + q [h_U - w_k] \Big) \succeq 0, \qquad [v] := v v^\top. \tag{2.4}
$$
Expanding the squares (`DATG #108 (7)`) yields the exact identity
$$
\operatorname{Sym}(b T M_G) + K_b = \frac{b}{2} \left( g \sum_{U} \mu_U [h_U] + \operatorname{diag}(\tilde{\lambda}) + q \sum_{k} \tilde{\lambda}_k [w_k] \right). \tag{2.5}
$$
Since $\sum_U \mu_U h_U = \mathbf{1}$ with $0 \le h_U \le \mathbf{1}$, $\tilde{\lambda} \le \mathbf{1}$, and $\sum_k \tilde{\lambda}_k w_k = A_G^\top \tilde{\lambda} \le \mathbf{1}$, every entry of `(2.5)` is at most $\frac{b}{2}(g + 1 + q) = b g = \alpha$ (and off the diagonal at most $\frac{b}{2}(g + q) < \alpha$). Let us verify $\operatorname{Sym}(R' M_G) + \operatorname{Sym}(b T M_G) + K_b \le S_G$:
- **Diagonal $(i, i)$:** $(1 - \alpha) + \alpha = 1 = (S_G)_{ii}$ (strictly $< 1$ on $F_y \setminus \{o_y\}$).
- **Inside a marked fiber $F_y$ ($u \ne u' \in F_y$):** $\operatorname{Sym}(R' M_G)_{u, u'} \le p_0 / 2 < 1 - \alpha$, and `(2.5)` adds at most $\alpha$, totaling $< 1 = (S_G)_{u, u'}$.
- **Cross-fiber off-diagonal $(u, u')$ ($\rho(u) \ne \rho(u')$):** If `(2.5)` is zero at $(u, u')$, Step 1 gives $\operatorname{Sym}(R' M_G)_{u, u'} \le (\Omega_G)_{u, u'} \le (S_G)_{u, u'}$. Suppose `(2.5)` is strictly positive at $(u, u')$. Then either:
  1. $u, u' \in \tilde{U}$ for some active $U \in \mathcal{M}_{\mathrm{clean}}(C)$ ($\mu_U > 0$), so $x := \rho(u) \ne \rho(u') =: z$ are distinct members of $U$ (hence $(S_G)_{u, u'} = 1$ via common successor $j_U$, and $z \notin H_s^C(x), x \notin H_s^C(z)$ by entrance-cleanliness of $U$!); or
  2. $u, u' \in O_G(k) = O_C(k_0)$ for some active $k \in \operatorname{supp}(\tilde{\lambda})$ (with $k_0 = \rho(k) \in C_{\mathrm{clean}}$), so $u, u' \in V_C$ share predecessor $k$ in $G$ (hence $(S_G)_{u, u'} = 1$) and satisfy $u' \notin H_s^C(u), u \notin H_s^C(u')$ by exit-cleanliness of $k_0$!
  In **both** cases, $\rho(u') \notin H_s^C(\rho(u))$ and $\rho(u) \notin H_s^C(\rho(u'))$. Look back at Step 1: every positive cross-fiber entry $(R' M_G)_{u, u'} > 0$ required either $u' \in V_C$ with $(R^C M_C)_{\rho(u), u'} > 0$ (which forces $u' = \rho(u') \in H_s^C(\rho(u))$) or $u' \in W_z$ with $z = \rho(u') = x_j \in H_{s-1}^C(\rho(u)) \subseteq H_s^C(\rho(u))$! Both are excluded by $\rho(u') \notin H_s^C(\rho(u))$ and $\rho(u) \notin H_s^C(\rho(u'))$! Therefore **$\operatorname{Sym}(R' M_G)_{u, u'} = 0$**, and `(2.5)` contributes at most $\alpha < 1 = (S_G)_{u, u'}$. This proves `(1.1)` at $c = 1$. $\square$

---

### 2.3. Strong prime dense-transitive-triangle separation of $c_P = L_q < 1 \le c_D$

In `DATG #108`, `§5.1` (`Thm 4`) gave a strong prime family with $c_P = L_q < 1 < c_F \le c_D$ whose core was **shortcut-free** (so both Constructions A and B applied), while `§5.2` ("one skip") defeated Constructions A and B and `#104 Prop II.2` by a single transitive triangle **only on a graph where $c_P \ge 1$ and the uniform dual passed**. Theorem 2.2 strictly unifies and transcends both:

**Theorem 2.3 (Strong prime dense-transitive-triangle family separating Theorem 2.2 from pure twin, Constructions A & B, `#104 II.2`, `#105 (1.11)`, and uniform dual, $\forall q \ge 3$).** *For every integer $q \ge 3$ and every $\ell \ge 3q + s + 6$ (with $h = 2\ell, t = q + 2$), there exists a strong, prime, period-one, two-sided irregular, nonnormal digraph $G_{q,\ell} \in \mathrm{QFree}(q)$ containing $\ge 2q + 4$ transitive triangles, admitting no cycle cover and no junction labeling, failing the uniform dual ($1 + q \Delta^-(G_{q,\ell}) > |V(G_{q,\ell})|$), failing the structural hypotheses of `#108` Constructions A and B and `#104 Prop II.2` (and failing `#105 (1.11)` for $\ell \ge 20 q^3$), and satisfying*
$$
c_P(G_{q,\ell}) = L_q < 1 \le c_D(G_{q,\ell}). \tag{2.6}
$$

**Proof.** Build a base multigraph on junctions $\{0, 1, \dots, \ell - 1\}$ with a 1-wide prefix $v_0, v_1, \dots, v_s$ ($v_i : i \to i + 1$ for $0 \le i \le s$), a **2-wide rail** $v_{i,0}, v_{i,1} : i \to i + 1$ for $s + 1 \le i \le \ell - 2$, $h$ parallel closing arcs $U_0, \dots, U_{h-1} : \ell - 1 \to 0$, $h$ shortcut arcs $V_0, \dots, V_{h-1} : 0 \to t$, and $s$ shortcut arcs $S_j : \ell - j \to t$ ($1 \le j \le s$). Take all head-to-tail transitions except $U_k \not\to V_k$ for $1 \le k < h$. Now modify this core $C$ by adding **dense Rail-1 transitive shortcut arcs**:
- $v_{i, 1} \to v_{i+2, 1}$ for every $s + 1 \le i \le \ell - 4$, and $v_{\ell-3, 1} \to U_1$ (each forming transitive triangles $v_{i,1} \to v_{i+1, a} \to v_{i+2,1}$ for $a \in \{0, 1\}$);
- omit $v_{\ell-2, 1} \to U_2$ to distinguish the final rail pair $\{v_{\ell-2, 0}, v_{\ell-2, 1}\}$.
Finally, mark $y = v_0$ ($O_C(v_0) = \{v_1\}$) and insert $o$ with $v_0 \to o \to v_1$ retaining $v_0 \to v_1$.

1. *Freeness, strength, period 1, irregularity, nonnormality, no cycle cover, uniform dual failure:* Even using Rail-1 double steps along $[t, \ell - s]$, advancing from junction $t = q + 2$ to junction $\ell - s$ takes at least $\lceil (\ell - s - t) / 2 \rceil \ge \lceil (2q + 4)/2 \rceil = q + 2 > q$ steps before any shortcut $S_j$ or $V_k$ can be reused; thus $G_{q,\ell} \in \mathrm{QFree}(q)$. Strength and period $1$ follow from the cycle through Rail $0$ and $U_0$ of length $\ell$ and its lengthening via $o$ of length $\ell + 1$. The $h$ vertices $V_0, \dots, V_{h-1}$ point exclusively to $\{v_{t,0}, v_{t,1}\}$ ($2 < h$ targets), precluding any fractional cycle cover. Order is $n = (s + 1) + 2(\ell - s - 2) + 2h + s + 1 = 2\ell + 2h - 2 = 6\ell - 2$, whereas $d^-(v_{t,0}) = h + s + 2 = 2\ell + s + 2$, so $1 + q \Delta^- \ge 1 + 3(2\ell + 4) = 6\ell + 13 > n$, breaking the uniform dual and giving $(A A^\top - A^\top A)_{v_{t,0}, v_{t,0}} \ne 0$.
2. *Failure of `#108` A & B and `#104 II.2`:* Every Rail-1 vertex $v_{i,1}$ ($s + 1 \le i \le \ell - 3$) has indegree $\ge 2$, outdegree $3$, and starts two transitive triangles; thus no `#108 §4.1` de-insertion can yield a shortcut-free core (excluding `#108` A & B) or a junction labeling (excluding `#104 II.2`). Moreover, every Rail-0 vertex $v_{i,0}$ ($s + 1 \le i \le \ell - 4$) has two core children $v_{i+1,0}, v_{i+1,1}$ whose core exit sets overlap on $\{v_{i+2,0}, v_{i+2,1}\}$, violating Construction B's disjointness condition `(10)` everywhere along the rails.
3. *Primality:* Any proper nonsingleton module $M_0$ of $C$ has an external predecessor and an external successor by strength. Inside any 2-rail pair $\{v_{i,0}, v_{i,1}\}$, for $s + 1 \le i \le \ell - 3$ the skip target $v_{i+2,1}$ (or $U_1$) receives from $v_{i,1}$ and misses $v_{i,0}$, while at $i = \ell - 2$ vertex $U_2$ receives from $v_{\ell-2,0}$ and misses $v_{\ell-2,1}$. Within $\{U_k\}$ and $\{V_k\}$ the omitted matching $U_k \not\to V_k$ ($k \ge 1$) splits every pair. Cross-layer pairs fail common-predecessor / common-successor compatibility, and adjoining $o$ preserves primality verbatim as in `DATG #108 §5.1`.
4. *Exact pure optimum $c_P(G_{q,\ell}) = L_q < 1$:* Set $x_u = 0$ on $o$ and all its predecessors through distance $s$ (namely $v_0, U_0, \dots, U_{h-1}$, and the last $s - 1$ rail layers), set $x_{v_j} = u_j := (1 - (-1/q)^j)/g$ for $1 \le j \le s$, and set $x_u = 1$ on all remaining vertices (including $V_0, \dots, V_{h-1}, S_1, \dots, S_s$, and layers $s + 1$ through $\ell - s$). Every zero vertex other than $v_0, o$ has an arc to a unit-weight shortcut ($V_0$ or $S_j$), both $v_0, o$ see $v_1$ of weight $1/q$, and Rail-1 skips out of unit-weight vertices only increase $M x \ge \mathbf{1}$. Since no shortcut leaves $\{v_0, \dots, v_s\}$, $H_s(o) = \{v_1, \dots, v_s\}$ and $o$'s twins $\{v_0\}$ are unchanged, so $Y_{\mathrm{pure}} = e_o x^\top + x e_o^\top \ge 0$ gives $\langle S, Y_{\mathrm{pure}} \rangle / D_{\mathrm{all}}(Y_{\mathrm{pure}}) = \sum_{j=1}^s t_j u_j = L_q < 1$, matching the pure lower bound $R'$ of Step 1 of Theorem 2.2.
5. *Unrestricted Gate 2 passage $c_D(G_{q,\ell}) \ge 1$ via Theorem 2.2:* In $C$, every open $(s-1)$-ball $H_{s-1}^C(x)$ spans fewer than $2s \le q + 1 < \ell - s - t$ junctions without closing a cycle, hence is acyclic and has core horizon-sinks (Hypothesis 1). Partition $V_C$ into the $\ell$ junction-arrival groups $U_{\mathrm{junc}}$ ($\mathrm{junc} \in \{0, \dots, \ell - 1\}$) consisting of base arcs ending at $\mathrm{junc}$ (omitting Rail-1 skip incidences!): every member of $U_{\mathrm{junc}}$ points to $v_{\mathrm{junc}}$ (or $v_{\mathrm{junc},0}$ or $U_0$), so $U_{\mathrm{junc}} \subseteq I_C(\text{head})$, and pairwise distances within $U_{\mathrm{junc}}$ exceed $s$ (even at $\mathrm{junc} = t$, $S_s \to \dots \to U_0 \to V_k$ takes $s + 1 > s$ steps and $V_k \to \dots \to v_{t-1,a}$ takes $t - 1 = q + 1 > s$ steps). Thus $\tau_{\mathrm{clean}}^{\mathrm{cov}}(C) \le \ell$. Conversely, packing $\lambda = 1$ on the $\ell$ exit-clean vertices $\{v_0, \dots, v_s, v_{s+1,0}, \dots, v_{\ell-2,0}, U_0\} \subseteq C_{\mathrm{clean}}$ gives pairwise disjoint outgoing stars in $C$, so $\tau_{\mathrm{clean}}^{\mathrm{pack}}(C) = \ell = \tau_{\mathrm{clean}}^{\mathrm{cov}}(C)$. Theorem 2.2 yields $c_D(G_{q,\ell}) \ge 1$. $\square$

---

### 2.4. Bilateral arithmetic-ramp theorem for dense $TT_d$ multi-skip digraphs ($l = d \to \infty$)

What if **$C_{\mathrm{clean}} = \varnothing$** — that is, *every single vertex* in $G$ has dense transitive triangles inside its out-neighborhood (for example, $G[O(i)] \cong TT_d$, a complete transitive tournament of arbitrarily large order $d$, so the local comparability coloring number is $l = d \to \infty$)? Neither `#108` Construction A, `#108` Construction B, `#104 Prop II.2`, nor Theorem 2.2's clean packing can select a single vertex there, and `#108 Thm 3` loses $(1 - 1/(2d))/q \to 1/q$.

We close this regime at **exact level one ($1 \le c_P \le c_D$, $\forall q \ge 2, \forall d \ge 1$)** via a bilateral arithmetic-ramp kernel supported on multiples of the maximal skip $+d$:

For every integer $q \ge 2$ and $s = \lceil q/2 \rceil$, define the bilateral probability weights $\{c_k^{(q)}\}_{k = -(s-1)}^{s-1}$ by $c_0^{(2)} := 1$ at $q = 2$, and for $q \ge 3$:
$$
c_k^{(q)} := \begin{cases}
\dfrac{2(s + k)}{q(q - 1)}, & q = 2s \text{ even},\quad -(s - 1) \le k \le s - 1, \\[10pt]
\dfrac{q + 2k}{q(q - 1)}, & q = 2s - 1 \text{ odd},\quad -(s - 1) \le k \le s - 2, \\[10pt]
\dfrac{1}{q}, & q = 2s - 1 \text{ odd},\quad k = s - 1.
\end{cases} \tag{2.7}
$$
Direct summation checks $c_k^{(q)} > 0$ and $\sum_{k=-(s-1)}^{s-1} c_k^{(q)} = 1$ for every $q \ge 2$ (for even $q = 2s$, $\sum_{m=1}^{2s-1} m = s(2s - 1) = \frac{q(q-1)}{2}$; for odd $q = 2s - 1$, $\sum_{m=1}^{s-1}(2m - 1) = (s - 1)^2 = \frac{(q-1)^2}{4}$, so $\frac{4 \cdot (q-1)^2 / 4}{2 q (q-1)} \cdot 2 = \frac{q-1}{q}$, plus $\frac{1}{q} = 1$). Put $c_k^{(q)} := 0$ for $|k| \ge s$.

**Lemma 2.4a (Exact bilateral ramp identities, $\forall q \ge 2$).** *The weights `(2.7)` satisfy:*
1. *(Diagonal)* $c_0^{(q)} + q c_{-1}^{(q)} = 1$.
2. *(Interior shortcut pairing)* *For every $0 \le m \le s - 2$, $q\big(c_m^{(q)} + c_{-m-1}^{(q)}\big) = 2$; and at $m = s - 1$, $q c_{s-1}^{(q)} = t_s = 1 + [2s \le q]$.*
3. *(Spine-multiple pairing)* *For every $1 \le j \le s$, $\big(q c_{j-1}^{(q)} + c_j^{(q)}\big) + \big(c_{-j}^{(q)} + q c_{-j-1}^{(q)}\big) = t_j = 1 + [2j \le q]$.*

**Proof.** At $q = 2$ ($s = 1$), $c_0^{(2)} = 1, c_{\pm 1}^{(2)} = 0$, giving $1 + 0 = 1$, $2 c_0^{(2)} = 2 = t_1$, and $(2 \cdot 1 + 0) + (0 + 0) = 2 = t_1$. For $q \ge 3$:
- **(1):** For even $q = 2s$, $c_0 + q c_{-1} = \frac{2s + 2q(s - 1)}{q(q - 1)} = \frac{q + q(q - 2)}{q(q - 1)} = 1$. For odd $q = 2s - 1$, $c_0 + q c_{-1} = \frac{q + q(q - 2)}{q(q - 1)} = 1$.
- **(2):** For $0 \le m \le s - 2$, in the even case $q(c_m + c_{-m-1}) = \frac{2(s + m) + 2(s - m - 1)}{q - 1} = \frac{2(2s - 1)}{q - 1} = 2$; in the odd case $q(c_m + c_{-m-1}) = \frac{(q + 2m) + (q - 2m - 2)}{q - 1} = 2$. At $m = s - 1$, $c_{-s} = 0$, and $q c_{s-1}$ equals $\frac{2(2s - 1)}{q - 1} = 2 = t_s$ for even $q$ and $q \cdot \frac{1}{q} = 1 = t_s$ for odd $q$.
- **(3):** For $1 \le j \le s - 2$, all four indices $j - 1, j, -j, -j - 1$ lie in $[-(s - 1), s - 2]$, where $k \mapsto c_k^{(q)}$ is affine linear! Hence $c_{j-1} + c_{-j-1} = 2 c_{-1}$ and $c_j + c_{-j} = 2 c_0$, so the sum equals $2(q c_{-1} + c_0) = 2 = t_j$ by (1). At $j = s - 1$, $c_{-s} = 0$; for even $q = 2s$ we obtain $\frac{2q(2s - 2) + 2(2s - 1) + 2}{q(q - 1)} = \frac{2q(q - 1)}{q(q - 1)} = 2 = t_{s-1}$, and for odd $q = 2s - 1$ we obtain $\frac{q(2q - 3)}{q(q - 1)} + \frac{1}{q} + \frac{1}{q(q - 1)} = \frac{2q - 3}{q - 1} + \frac{1}{q - 1} = 2 = t_{s-1}$. At $j = s$, $c_s = c_{-s} = c_{-s-1} = 0$, leaving $q c_{s-1} = t_s$ by (2). $\square$

**Theorem 2.4 (Bilateral arithmetic-ramp closure on multi-skip graded digraphs, $\forall q \ge 2, \forall d \ge 1$).** *Let $G = (V, E) \in \mathrm{QFree}(q)$ ($q \ge 2$) admit a cyclic grading $h : V \to \mathbb{Z} / L \mathbb{Z}$ with $L \ge q d + 1$ ($d \ge 1$) such that:*
1. *Every arc $(u, v) \in E$ advances the grade by $h(v) - h(u) \in \{1, 2, \dots, d\} \pmod L$.*
2. *There is a nonempty convex combination $W = \sum_{\alpha} \theta_\alpha P_{\sigma_\alpha}$ ($\theta_\alpha > 0, \sum_\alpha \theta_\alpha = 1$) of permutation matrices $P_{\sigma_\alpha}$ supported on max-skip arcs, i.e., $(x, \sigma_\alpha(x)) \in E$ and $h(\sigma_\alpha(x)) - h(x) \equiv d \pmod L$ for all $x \in V$ and all $\alpha$.*
3. *(Backward-window visibility for $q \ge 5$; vacuous for $q \in \{2, 3, 4\}$.)* *Whenever $2 \le m \le s - 1$ and $\sigma_\alpha^{-m}(x) \to_G y$, we have $(S_G)_{xy} = 1$ (automatic whenever consecutive layers have enough arcs that $d_G(y, x) \le m \le r$, as in every circulant/Cayley interval $C(L; \{1, \dots, d\})$ and every dense or `(D8)`-translation multi-skip join).*

*Then the pure matrix*
$$
Q := \sum_{\alpha} \theta_\alpha \sum_{k=-(s-1)}^{s-1} c_k^{(q)} P_{\sigma_\alpha}^k, \qquad K := 0 \tag{2.8}
$$
*satisfies $\operatorname{Sym}(Q M_G) \le S_G$ entrywise, proving $1 \le c_P(G) \le c_D(G)$ for every $q \ge 2$ and every skip-width $d \ge 1$ (even when every out-neighborhood $G[O(x)]$ is a transitive tournament $TT_d$ of local comparability coloring number $l = d \to \infty$).*

**Proof.** By convexity of `{Q : Sym(Q M_G) <= S_G}`, it suffices to verify `(2.8)` for a single max-skip bijection $\sigma = \sigma_\alpha$. Fix $x, y \in V$. In $(Q M_G)_{xy} = \sum_{k=-(s-1)}^{s-1} c_k^{(q)}([\sigma^k(x) = y] + q[\sigma^k(x) \to_G y])$:
- If $\sigma^k(x) = y$, then $h(y) - h(x) \equiv k d \pmod L$. Since $|k d| \le (s - 1) d < L / 2$ (as $2(s - 1) d \le (q - 1) d < q d + 1 \le L$), at most one $k \in [-(s - 1), s - 1]$ satisfies $\sigma^k(x) = y$.
- If $\sigma^k(x) \to_G y$, then $h(y) - h(x) \equiv k d + a \pmod L$ with $a \in \{1, \dots, d\}$. As $k$ runs over $[-(s - 1), s - 1]$, the $2s - 1$ integer intervals $[k d + 1, (k + 1) d]$ cover $[-(s - 1) d + 1,\ s d]$ of total length $(2s - 1) d \le q d < L$! Hence **no two intervals can overlap modulo $L$**, so **at most one** $k \in [-(s - 1), s - 1]$ satisfies $\sigma^k(x) \to_G y$.

Now inspect every unordered pair $\{x, y\}$:
1. **Diagonal $x = y$:** $h(x) - h(x) = 0$ lies in $[k d + 1, (k + 1) d] \pmod L$ only at $k = -1, a = d$ (where $\sigma^{-1}(x) \to_G \sigma(\sigma^{-1}(x)) = x$), and $\sigma^k(x) = x$ holds only at $k = 0$. Thus $(Q M_G)_{xx} = c_0^{(q)} + q c_{-1}^{(q)} = 1 = (S_G)_{xx}$ by Lemma 2.4a(1).
2. **Off-diagonal $x \ne y$:** Suppose $(Q M_G)_{xy} + (Q M_G)_{yx} > 0$. By symmetry assume $(Q M_G)_{xy} > 0$, or relabel so the active shift from $x$ to $y$ has non-negative total integer offset $\Delta \in [1, s d]$ when possible:
   - *Case A ($h(y) - h(x) \equiv \Delta \pmod L$ with $\Delta = m d + a$, $0 \le m \le s - 1$, $1 \le a \le d - 1$ — strictly interior shortcut offset):*
     Here $\sigma^k(x) = y$ is impossible for all $|k| \le s - 1$ (since $\Delta$ is not a multiple of $d$ and $-(s - 1) d$ cannot equal $\Delta - L$ because $\Delta + (s - 1) d \le (2s - 1) d - 1 < q d < L$). Thus $(Q M_G)_{xy} \le q c_m^{(q)}$, and if $(Q M_G)_{xy} > 0$ then $\sigma^m(x) \to_G y$, giving the actual $G$-walk $x \to \sigma(x) \to \dots \to \sigma^m(x) \to_G y$ of length $m + 1 \le s$!
     In the reverse direction $(Q M_G)_{yx}$, $h(x) - h(y) \equiv -\Delta = (-m - 1) d + (d - a) \pmod L$ with $d - a \in \{1, \dots, d - 1\}$.
     - If $0 \le m \le s - 2$: the unique candidate index for $(Q M_G)_{yx}$ is $k' = -m - 1 \in [-(s - 1), -1]$, giving $(Q M_G)_{xy} + (Q M_G)_{yx} \le q(c_m^{(q)} + c_{-m-1}^{(q)}) = 2$ by Lemma 2.4a(2). And is $2 (S_G)_{xy} = 2$? If $(Q M_G)_{xy} > 0$, $d_G(x, y) \le m + 1 \le s - 1 \le r \implies 2(S_G)_{xy} = 2$; if $(Q M_G)_{xy} = 0$ and $(Q M_G)_{yx} > 0$, then $\sigma^{-(m+1)}(y) \to_G x$: for $m = 0$ ($k' = -1$), $\sigma^{-1}(y)$ is a common predecessor of $y$ and $x$, so $2(S_G)_{xy} = 2$ **with zero extra hypothesis**, while for $1 \le m \le s - 2$ ($2 \le m + 1 \le s - 1$), Hypothesis 3 gives $2(S_G)_{xy} = 2$!
     - If $m = s - 1$: can $-\Delta \equiv k' d + a' \pmod L$ for some $|k'| \le s - 1$ and $1 \le a' \le d$? Since $\Delta + (k' d + a') \le s d - 1 + s d = 2 s d - 1$: for even $q$ ($2s = q$), $2 s d - 1 = q d - 1 < L$, so **no** $k'$ exists, $(Q M_G)_{yx} = 0$, $d_G(x, y) \le s = r$, and $(Q M_G)_{xy} \le q c_{s-1}^{(q)} = 2 = 2(S_G)_{xy}$. For odd $q$ ($2s = q + 1$), either $L - \Delta > s d$ (so $(Q M_G)_{yx} = 0$, $d_G(x, y) \le s \implies 2(S_G)_{xy} \ge 1$, and $(Q M_G)_{xy} \le q c_{s-1}^{(q)} = 1 \le 2(S_G)_{xy}$), or $L - \Delta \in ((s - 1) d, s d]$ (wrapping around $L \le (q + 1) d$ at $k' = s - 1$, in which case if both $(Q M_G)_{xy} > 0$ and $(Q M_G)_{yx} > 0$ then **both** $d_G(x, y) \le s$ and $d_G(y, x) \le s$, giving $2(S_G)_{xy} = 2 = 1 + 1 = 2 q c_{s-1}^{(q)}$!).
   - *Case B ($h(y) - h(x) \equiv j d \pmod L$ with $1 \le j \le s$ — spine-multiple offset):*
     Here $(Q M_G)_{xy}$ can receive at most $q c_{j-1}^{(q)} + c_j^{(q)}$ (from $k = j - 1, a = d$ and $\sigma^j(x) = y$), while $(Q M_G)_{yx}$ ($h(x) - h(y) \equiv -j d \pmod L$) can receive at most $c_{-j}^{(q)} + q c_{-j-1}^{(q)}$ (plus, when $q$ is odd, $j = s$, and $L = (q + 1) d = 2 s d$, the wrap $k' = s - 1, a' = d$, where both $d_G(x, y) \le s$ and $d_G(y, x) \le s$ give $2(S_G)_{xy} = 2 = 2 q c_{s-1}^{(q)}$). By Lemma 2.4a(3), the sum is at most $t_j$. Whenever $(Q M_G)_{xy} > 0$, either $\sigma^{j-1}(x) \to_G y$ or $\sigma^j(x) = y$, both giving $d_G(x, y) \le j$ and hence $2(S_G)_{xy} \ge t_j$; if $(Q M_G)_{xy} = 0$ and $(Q M_G)_{yx} > 0$ (possible only for $1 \le j \le s - 1 \le r$), either $y = \sigma^j(x)$ (so $d_G(x, y) \le j \le r \implies 2(S_G)_{xy} = 2$), or $j = 1$ with $\sigma^{-2}(y) \to_G x$ ($2 \le s - 1 \implies q \ge 5$, covered by Hypothesis 3), or $j \ge 2$ with $\sigma^{-j-1}(y) \to_G x$ (covered by Hypothesis 3 since $j + 1 \le s - 1$).
   - *Case C ($h(y) - h(x) \notin [-s d, s d] \pmod L$):* Both $(Q M_G)_{xy} = 0$ and $(Q M_G)_{yx} = 0$.

Every pair satisfies $(Q M_G)_{xy} + (Q M_G)_{yx} \le 2(S_G)_{xy}$. $\square$

**Remark (Strong prime cycle-cover-free lifts of unbounded $l = d$).** Applying `#108 §7.1–§7.2`'s connector and distinguished-anchor block lift `(21)` to any graph of Theorem 2.4 (or omitting non-spine intermediate arcs as in Suite 2A of [`verify_carbon8.py`](./verify_carbon8.py)) yields strong, prime, period-one, two-sided irregular, nonnormal `QFree(q)` digraphs of arbitrarily large local comparability coloring number $l \ge d$, without cycle covers and failing the uniform dual, satisfying $c_D(G) \ge 1$.

---

### 2.5. Imbalanced multi-skip layered digraphs with sources ($V_{\mathrm{clean}} = \varnothing$ and $c_P < 1 \le c_D$)

Theorem 2.4 used a doubly-stochastic max-skip spine $W$, which requires balanced total weights along $d$-periodic layer classes and excludes sources. What if $G \in \mathrm{QFree}(q)$ has $L \ge q d + 1$ layers $V_0, \dots, V_{L-1}$ of **arbitrarily imbalanced sizes** $m_0, \dots, m_{L-1} \ge 1$ **plus a nonempty source set $V_{\mathrm{src}}$**, and **every** vertex in $V_t$ and $V_{\mathrm{src}}$ points to all of $V_{t+1} \cup \dots \cup V_{t+d}$ (so $V_{\mathrm{clean}} = \varnothing$, no cycle cover exists, the uniform dual fails, and at $q = 5, d = 2, m_0 = 5, m_{t>0} = 2, |V_{\mathrm{src}}| = 2$ even the pure linear program fails with $c_P = 499/500 < 1$)?

We close this entire class at **exact level $c_D(G) \ge 1$ ($\forall q \ge 2, \forall d \ge 1$)** by quotienting via `#108 (13)` onto a max-skip Laplacian difference-square certificate:

**Theorem 2.5 (Multi-skip quotient Laplacian PSD closure with imbalanced layers and sources, $\forall q \ge 2, \forall d \ge 1$).** *Let $G = (V, E) \in \mathrm{QFree}(q)$ ($q \ge 2$) be partitioned into $L \ge q d + 1$ nonempty core layers $V_0, \dots, V_{L-1}$ ($d \ge 1$) together with an optional source cell $V_L := V_{\mathrm{src}}$ ($I_G(u) = \varnothing$ for $u \in V_{\mathrm{src}}$; omit cell $L$ if $V_{\mathrm{src}} = \varnothing$). Write $\tau(c) = c$ for $0 \le c < L$ and $\tau(L) = 0$. Suppose:*
1. *Every external arc out of cell $V_c$ lands in $\bigcup_{a=1}^d V_{(\tau(c) + a) \bmod L}$, and each internal induced digraph $G[V_c]$ passes weighted CH with a probability row $\pi_c \in \Delta(V_c)$ of maximum internal column load $\mu_c := \max_{w \in V_c} (\pi_c M_{V_c, V_c})_w \le 1$ (in particular, if $V_c$ is an independent set of size $m_c = |V_c|$, uniform $\pi_c = \frac{1}{m_c} \mathbf{1}_{V_c}^\top$ gives $\mu_c = 1 / m_c$).*
2. *Every intra-cell pair $u, v \in V_c$ satisfies $(S_G)_{uv} = 1$; and for every $c$, every $0 \le k \le s - 1$, every $1 \le a \le d$, and every $u \in V_c, v \in V_{(\tau(c) + k d + a) \bmod L}$ such that $\pi_{(\tau(c) + k d) \bmod L}(I_G(v)) > 0$, we have $2(S_G)_{uv} \ge t_{k+1}$ (and $2(S_G)_{uv} = 2$ whenever the symmetric reverse condition also holds at odd $q$ with $L \le (q + 1) d$).*
3. *If $V_{\mathrm{src}} \ne \varnothing$, each core cell $c_k := (k d) \bmod L$ ($1 \le k \le s - 1$) satisfies*
   $$
   2 (1 - \mu_{c_k}) t_1 \ge t_{k+1} \tag{2.9}
   $$
   *(which holds **automatically** for all $q \ge 2$ whenever $V_{c_k}$ is an independent set of size $m_{c_k} \ge 2$, since $2(1 - 1/m_{c_k}) t_1 \ge t_1 \ge t_{k+1}$!).*

*Let $m_{\mathrm{cells}} \in \{L, L + 1\}$ be the number of cells, let $U \in \{0, 1\}^{V \times m_{\mathrm{cells}}}$ be cell membership, let $P \in \mathbb{R}_+^{m_{\mathrm{cells}} \times V}$ place $\pi_c$ on block $V_c$ in row $c$, let $(T_d)_{c,\ (\tau(c) + d) \bmod L} := 1$ be the downstairs max-skip shift, and set*
$$
Q_H := \frac{1}{q} \sum_{k=0}^{s-1} t_{k+1} (T_d)^k, \qquad z := Q_H^\top \mathbf{1}, \qquad K_H := \frac{1}{2} \sum_{c, c'} (Q_H)_{c, c'} [e_c - e_{c'}] = \frac{1}{2}\big(\operatorname{diag}(\mathbf{1} + z) - Q_H - Q_H^\top\big) \succeq 0. \tag{2.10}
$$
*Then $Q := U Q_H P$ and $K := U K_H U^\top \succeq 0$ certify **exact unrestricted Gate 2 ($c_D(G) \ge 1$)** for all $q \ge 2$ and all $d \ge 1$.*

**Proof.** Since $\sum_{k=0}^{s-1} t_{k+1} = q$, $Q_H \ge 0$ is row-stochastic, hence $Q = U Q_H P \ge 0$ satisfies $Q \mathbf{1} = U Q_H \mathbf{1} = \mathbf{1}$, and $K \succeq 0$ is an explicit nonnegative rational sum of rank-one cell-difference squares.

For any $u \in V_c$ and $v \in V_{c'}$, expand $(Q M_G)_{uv} = \sum_{r} (Q_H)_{c, r} (P M_G)_{r, v}$:
- If $r = c'$: $(P M_G)_{c', v} = (\pi_{c'} M_{V_{c'}, V_{c'}})_v \le \mu_{c'}$.
- If $r \ne c'$: $(P M_G)_{r, v} = q \, \pi_r(I_G(v) \cap V_r) \le q$, and this is nonzero **only if** $c' \equiv \tau(r) + a \pmod L$ for some $1 \le a \le d$ (so in particular $c' \ne L$, as sources have empty incoming stars!).

Now check $2\big(\operatorname{Sym}(Q M_G) + K\big)_{uv} = (Q M_G)_{uv} + (Q M_G)_{vu} + 2 K_{uv}$ on every pair $(u, v) \in V_c \times V_{c'}$:
1. **Intra-cell pairs ($c = c'$, so $(S_G)_{uv} = 1$ and $2(S_G)_{uv} = 2$):**
   Could an $r \ne c$ term in $(Q M_G)_{uv}$ be positive? For $(Q_H)_{c, r} > 0$, $r = (\tau(c) + k d) \bmod L$ for some $0 \le k \le s - 1$ (with $r = L$ only at $k = 0, c = L$). An external hit from $r$ into $c$ would require $\tau(c) \equiv \tau(r) + a \equiv \tau(c) + k d + a \pmod L$ with $0 \le k \le s - 1$ and $1 \le a \le d$, impossible since $1 \le k d + a \le s d < q d + 1 \le L$! Thus only $r = c$ contributes to $(Q M_G)_{uv}$ when $c = c'$, giving $(Q M_G)_{uv} \le (Q_H)_{c, c} \mu_c$. Meanwhile $2 K_{uv} = 2 (K_H)_{c, c} = 1 + z_c - 2 (Q_H)_{c, c}$. Adding both directions gives
   $$
   (Q M_G)_{uv} + (Q M_G)_{vu} + 2 K_{uv} \le 1 + z_c - 2 (1 - \mu_c) (Q_H)_{c, c}.
   $$
   Let us check $z_c = \sum_{x} (Q_H)_{x, c}$:
   - On $c = L$ ($V_{\mathrm{src}}$): only $x = L, k = 0$ hits $L$, so $z_L = \frac{t_1}{q} \le 1$, and $1 + z_L - 2(1 - \mu_L)(Q_H)_{L, L} \le 1 + 1 = 2$.
   - On a core cell $0 \le c < L$: among core starts $0 \le x < L$, for each $0 \le k \le s - 1$ the map $x \mapsto (x + k d) \bmod L$ is a bijection on $\mathbb{Z} / L \mathbb{Z}$, contributing $\sum_{k=0}^{s-1} \frac{t_{k+1}}{q} = 1$ to $z_c$. If $V_{\mathrm{src}} = \varnothing$, $z_c = 1 \implies 1 + z_c \le 2$. If $V_{\mathrm{src}} \ne \varnothing$, row $L$ of $Q_H$ adds $\frac{t_{k+1}}{q}$ to $z_c$ **only** if $c \equiv k d \pmod L$ for some $1 \le k \le s - 1$ (note $k = 0$ stays on $c = L$, and the $s - 1$ values $k d \bmod L$ for $1 \le k \le s - 1$ are pairwise distinct since $(s - 1) d < L$). At $c = c_k$, $(Q_H)_{c_k, c_k} = \frac{t_1}{q}$, so by `(2.9)`:
     $$
     1 + z_{c_k} - 2(1 - \mu_{c_k})(Q_H)_{c_k, c_k} = 2 + \frac{t_{k+1} - 2(1 - \mu_{c_k}) t_1}{q} \le 2 = 2(S_G)_{uv}!
     $$
2. **Cross-cell pairs ($c \ne c'$):**
   Here $2 K_{uv} = -((Q_H)_{c, c'} + (Q_H)_{c', c})$. The $r = c'$ internal contribution $(Q_H)_{c, c'} \mu_{c'} \le (Q_H)_{c, c'}$ in $(Q M_G)_{uv}$ and the $r = c$ internal contribution $(Q_H)_{c', c} \mu_c \le (Q_H)_{c', c}$ in $(Q M_G)_{vu}$ are **completely canceled or overpaid** by $2 K_{uv}$! What remains of $2(\operatorname{Sym}(Q M_G) + K)_{uv}$ is at most the external cross-sum
   $$
   \sum_{k=0}^{s-1} t_{k+1} \, \pi_{(\tau(c) + k d) \bmod L}\!\big(I_G(v) \cap V_{(\tau(c) + k d) \bmod L}\big) \;+\; (u \leftrightarrow v).
   $$
   Since the $s$ forward layer windows $[\tau(c) + k d + 1,\ \tau(c) + (k + 1) d]$ ($0 \le k \le s - 1$) have total length $s d < L$, at most one $k \in \{0, \dots, s - 1\}$ can contain $c' \pmod L$, contributing at most $t_{k+1} \cdot 1 = t_{k+1}$. By Hypothesis 2, whenever this term is positive, $2(S_G)_{uv} \ge t_{k+1}$; and if both directions $(u, v)$ and $(v, u)$ have a positive external term, then $c, c' < L$ (as sources have no incoming arcs) and $(k_1 + k_2) d + a_1 + a_2 \ge L \ge q d + 1$, forcing $q$ odd, $k_1 = k_2 = s - 1$, and $t_s + t_s = 1 + 1 = 2 = 2(S_G)_{uv}$ by Hypothesis 2.

Hence $\operatorname{Sym}(Q M_G) + K \le S_G$ holds on every entry. $\square$

---

## 3. Master Relay Difference-Square Identity & Cutoff-Free Horizon-Sink Local Comparability

### 3.1. Parameter-free local relay difference-square identity

Construction A (`DATG #108 (7)`) used a *global* rank-one residual matrix $T = \frac{1}{\tau} \mathbf{1} \lambda^\top$ derived from an external fractional packing-covering LP. We prove an exact **local** difference-square identity valid for **any** row-stochastic transition matrix $F \ge 0$ ($F \mathbf{1} = \mathbf{1}$), completely free of global LPs:

**Theorem 3.1 (Master relay difference-square identity, $\forall q \ge 2$).** *Let $G = (V, E) \in \mathrm{QFree}(q)$ be any digraph, let $F \in \mathbb{R}_+^{V \times V}$ satisfy $F \mathbf{1} = \mathbf{1}$, let $u \ge 0$, and let $\theta_{0,v} > 0, \theta_{1,v} > 0$ ($v \in V$) be arbitrary positive rational scales. Write $w_v := \mathbf{1}_{O(v)}$ and define the PSD Gram matrix*
$$
K_u(F; \theta_0, \theta_1) := \frac{u}{2} \sum_{v \in V} \Big( \theta_{0,v} \big[ F_{:v} - \theta_{0,v}^{-1} e_v \big] + q \theta_{1,v} \big[ F_{:v} - \theta_{1,v}^{-1} w_v \big] \Big) \succeq 0. \tag{3.1}
$$
*Then identically on $V \times V$,*
$$
\operatorname{Sym}(u F M) + K_u(F; \theta_0, \theta_1) = \frac{u}{2} \sum_{v \in V} \Big( (\theta_{0,v} + q \theta_{1,v}) [F_{:v}] + \theta_{0,v}^{-1} [e_v] + q \theta_{1,v}^{-1} [w_v] \Big) =: \mathcal{E}_u(F; \theta_0, \theta_1). \tag{3.2}
$$
*In particular, if $\operatorname{supp}(F_{i:}) \subseteq O(i)$ (forward 1-step relay) or $\operatorname{supp}(F_{i:}) \subseteq I(i)$ (backward 1-step relay), **every** nonzero off-diagonal entry of $\mathcal{E}_u(F; \theta_0, \theta_1)$ lies on a twin pair $(x, y)$ where $S_{xy} = 1$. For the canonical parameter-free forward choice*
$$
\theta_{0,v} := 1, \qquad \theta_{1,v} := \max_{j \in O(v)} d^-(j), \qquad \kappa_v := 1 + q \theta_{1,v}, \qquad F_{iv}^* := \frac{\kappa_v^{-1} \mathbf{1}_{v \in O(i)}}{\sum_{w \in O(i)} \kappa_w^{-1}}, \tag{3.3}
$$
*the diagonal load at every vertex $i \in V$ satisfies*
$$
\mathcal{E}_u(F^*; \mathbf{1}, \theta_1)_{ii} \le \frac{u}{2} \left( H_{\mathrm{out}}(i) + 1 + q \right), \qquad H_{\mathrm{out}}(i) := \left( \sum_{v \in O(i)} \frac{1}{1 + q \max_{j \in O(v)} d^-(j)} \right)^{-1}. \tag{3.4}
$$
*Consequently, on every sinkless shortcut-free `QFree(q)` digraph satisfying $H_{\mathrm{out}}(i) \le q + 1$ ($\forall i \in V$), taking $Q = R + b F^*$ and $K = K_b(F^*; \mathbf{1}, \theta_1)$ certifies **forward-supported** Gate 2 ($c_F(G) \ge 1$) without solving any LP and even in the presence of sources.*

**Proof.** Expand `[F_{:v} - \theta_{0,v}^{-1} e_v]` and `q [F_{:v} - \theta_{1,v}^{-1} w_v]` inside `(3.1)`:
- Quadratic terms in $F_{:v}$ and $e_v, w_v$ give $\frac{u}{2} \sum_{v \in V} \big((\theta_{0,v} + q \theta_{1,v}) [F_{:v}] + \theta_{0,v}^{-1} [e_v] + q \theta_{1,v}^{-1} [w_v]\big) = \mathcal{E}_u(F; \theta_0, \theta_1)$.
- Cross terms give $-\frac{u}{2} \sum_{v \in V} \big( F_{:v} (e_v + q w_v)^\top + (e_v + q w_v) F_{:v}^\top \big)$. Since $e_v + q w_v = M_{v:}^\top$, $\sum_{v \in V} F_{:v} (e_v + q w_v)^\top = F M$, so the cross terms equal $-u \operatorname{Sym}(F M)$, canceling $\operatorname{Sym}(u F M)$ identically and proving `(3.2)`.

Off the diagonal ($x \ne y$), $[e_v]_{xy} = 0$, $[w_v]_{xy} = A_{vx} A_{vy} > 0 \implies v \in I(x) \cap I(y)$ (shared predecessor), and $[F_{:v}]_{xy} = F_{xv} F_{yv} > 0$ implies $v \in O(x) \cap O(y)$ when $\operatorname{supp}(F_{i:}) \subseteq O(i)$ or $v \in I(x) \cap I(y)$ when $\operatorname{supp}(F_{i:}) \subseteq I(i)$, all having $S_{xy} = 1$. Under `(3.3)`, every $v \in I(i)$ has $i \in O(v)$ so $\theta_{1,v} \ge d^-(i)$ and $\sum_{v \in I(i)} \theta_{1,v}^{-1} \le 1$ ($= 0$ at sources!), while $\sum_{v \in O(i)} \kappa_v (F_{iv}^*)^2 = H_{\mathrm{out}}(i)$, yielding `(3.4)`. When $H_{\mathrm{out}}(i) \le q + 1$, `(3.4)` at $u = b$ is at most $\frac{b}{2}(q + 1 + 1 + q) = b g = \alpha$, and Cauchy–Schwarz bounds off-diagonal entries by $\frac{b}{2}(g + q) < \alpha < 1$, combining with `(2.1)` on shortcut-free graphs to prove $c_F(G) \ge 1$ (since $\operatorname{supp}(F_{i:}^*) \subseteq O(i) = H_1(i) \subseteq H_{s-1}(i)$ for all $q \ge 3$). $\square$

**Diagnostic insight on `DATG #108 §2.1`.** Why did `c_F < 1` fail on `#108 §2.1`'s affine-plane junction graph? At a line $L$, $|O(L)| = k$ (its $k$ points $P \in L$), and every point $P$ transitions into the singleton $z_2$ of indegree $d^-(z_2) = k^2$. Thus $\theta_{1,P} = k^2$ and $H_{\mathrm{out}}(L) = \frac{1 + q k^2}{k} > q k \gg q + 1$: `(3.4)` pinpoints the exact $k^2 / k = k$ degree-compression bottleneck that forces $c_F < 1$ when $Q$ is restricted to forward balls!

---

### 3.2. Cutoff-free horizon-sink local comparability bound and sharpness of the unrerouted ansatz

In `DATG #108 Thm 3` (`(8)`), allowing stars used by an optimal fractional pair $(\lambda, \mu)$ to be partitioned into at most $l \ge 1$ short-incomparable color classes gave $c_D \ge 1 - \frac{1 - 1/(2l)}{q}$ **only for $q \ge (10^4 l)^4$** (because without horizon-sinks `#108 §3.3` had to invoke cut-shell estimates at large $q$). Under Lemma 2.1's horizon-sink condition, the astronomical cutoff $(10^4 l)^4$ disappears completely and the rational constant tightens across **every $q \ge 2$ and every $l \ge 1$**:

**Theorem 3.2 (All-$q$ horizon-sink $l$-colored incidence bound & diagonal sharpness, $\forall q \ge 2, \forall l \ge 1$).** *Let $G = (V, E) \in \mathrm{QFree}(q)$ ($q \ge 2$) be sinkless and admit horizon-sinks in $H_j(i)$ for all $i \in V$ and $1 \le j < s$. Suppose an optimal fractional packing-covering pair $(\lambda, \mu)$ of value $\tau$ on $A$ can be chosen so that each active $I(j)$ ($\mu_j > 0$) and each active $O(k)$ ($\lambda_k > 0$) partitions into at most $l \ge 1$ subsets pairwise incomparable under $H_s$. Then for **every** $q \ge 2$ and **every** $l \ge 1$,*
$$
c_D(G) \;\ge\; L_q + \frac{b}{l} \;=\; 1 - \left(1 - \frac{1}{l}\right) b \;=\; 1 - \left(1 - \frac{1}{l}\right) \frac{1 - p_0}{q + 1}. \tag{3.5}
$$
*At $l = 1$ (and at $q = 2$ for all $l \ge 1$), `(3.5)` equals $1$ (exact Gate 2). Moreover, within the unrerouted decomposition ansatz $Q = R + u T$ paired with the $l$-colored difference-square Gram $K_u^{(l)}$, the level `(3.5)` is **diagonally sharp**: whenever $(\lambda, \mu)$ is tight on an active regular component of star-comparability chromatic number $l$ (for instance $C(N; \{1, \dots, l\})$ with $N \ge q l + 1$, where every star induces $TT_l$ of chromatic number $l$), every vertex diagonal of $\operatorname{Sym}(u T M) + K_u^{(l)}$ equals $\frac{u}{2}\big((g + q) l + \lambda_i\big) = \frac{u}{2}\big((2q + 1) l + \frac{1}{l}\big)$, forcing $u \le \frac{2 \alpha}{(2q + 1) l + 1 / l}$ (and $u = b / l$ under the uniform bound $u g l \le \alpha$).*

**Proof.** At $q = 2$, $b = 0$ and `(3.5)` gives $1$. For $q \ge 3$, take $R$ from Lemma 2.1 ($\operatorname{Sym}(R M) \le \Omega - \alpha I$, row sum $L_q = 1 - b$). For each active $j$ ($\mu_j > 0$), partition $h_j = \sum_{c=1}^l h_j^{(c)}$ into $l$ short-incomparable color pieces (padding empty colors by $0$); similarly partition $w_k = \sum_{c'=1}^l w_k^{(c')}$ for each active $k$ ($\lambda_k > 0$). Set $u := b / l$ and define the rational PSD Gram sum
$$
K_u^{(l)} := \frac{u}{2 \tau} \sum_{j, k} \mu_j \lambda_k \left( \frac{1}{l} \sum_{c=1}^l \big[ l h_j^{(c)} - e_k \big] + \frac{q}{l^2} \sum_{c=1}^l \sum_{c'=1}^l \big[ l h_j^{(c)} - l w_k^{(c')} \big] \right) \succeq 0. \tag{3.6}
$$
Since $\frac{1}{l} \sum_{c=1}^l (l h_j^{(c)}) = h_j$ and $\frac{1}{l} \sum_{c'=1}^l (l w_k^{(c')}) = w_k$, the cross terms cancel $\operatorname{Sym}(u T M)$ identically, leaving
$$
\operatorname{Sym}(u T M) + K_u^{(l)} = \frac{u}{2} \left( g l \sum_{j} \mu_j \sum_{c=1}^l [h_j^{(c)}] + \operatorname{diag}(\lambda) + q l \sum_{k} \lambda_k \sum_{c'=1}^l [w_k^{(c')}] \right). \tag{3.7}
$$
Because the color pieces $h_j^{(1)}, \dots, h_j^{(l)}$ have disjoint supports summing to $h_j$, $\sum_{c=1}^l (h_j^{(c)}(i))^2 = h_j(i)^2 \le h_j(i)$, so $\sum_j \mu_j \sum_{c=1}^l (h_j^{(c)}(i))^2 \le 1$, and similarly $\sum_k \lambda_k \sum_{c'=1}^l (w_k^{(c')}(i))^2 \le 1$, while $\lambda_i \le 1 \le l$. Thus the diagonal of `(3.7)` is at most $\frac{u}{2}(g l + l + q l) = u g l = \frac{b}{l} g l = \alpha$. Off the diagonal, `(3.7)` is supported **exclusively** on pairs $(x, y)$ belonging to a *single* color piece $\operatorname{supp}(h_j^{(c)})$ or $\operatorname{supp}(w_k^{(c')})$; by construction every such pair is a short-incomparable twin pair ($x \notin H_s(y), y \notin H_s(x)$, and $S_{xy} = 1$), where $\Omega_{xy} = 0$ and `(3.7)` is at most $u g l = \alpha < 1 = \Gamma_{xy}$. Adding $R$ and $u T$ proves `(1.1)` at level $L_q + b/l = 1 - (1 - 1/l) b$.

Finally, on $C(N; \{1, \dots, l\})$ ($N \ge q l + 1$), every star induces $TT_l$ so every valid coloring has $l$ singleton classes; for uniform $\lambda_k = \mu_j = 1/l$, $h_j(i) = 1$ on $I(j)$, so the diagonal of `(3.7)` at every vertex equals $\frac{u}{2}(g l \cdot 1 + \frac{1}{l} + q l \cdot 1) = \frac{u}{2}((2q + 1) l + \frac{1}{l})$, preventing $L_q + u$ from reaching $1$ for any $l \ge 2$ while $R$ retains diagonal $p_0 = 1 - b g$. By contrast, **Theorem 2.4** bypasses this unrerouted bottleneck by shifting $p_0 - c_0^{(q)}$ off the center into backward multiples of $+l$, jumping straight from $1 - (1 - 1/l)b < 1$ to **exact $c_P = c_D = 1$ for every $l \ge 1$**! $\square$

---

## 4. Adversarial & Structural Attack on Hypothetical Unrestricted Separators ($c_D < 1$?)

Is $c_D(G) \ge 1$ universally true for every sinkless $G \in \mathrm{QFree}(q)$ ($q \ge 2$), or does there exist a dense transitive-triple `QFree(q)` digraph admitting a doubly nonnegative separator $Y \ge 0, Y \succeq 0$ with $D_{\mathrm{all}}(Y) > \langle S, Y \rangle$? We establish three exact structural obstructions narrowing where any hypothetical failure could live, and explain why coupled-return modifications of `DATG #108 §2.1`'s affine plane fail to break $c_D \ge 1$.

### 4.1. Universal small-order closure ($n \le q + 2$, $\forall q \ge 2$)

**Theorem 4.1 (Universal Gate 2 closure for $n \le q + 2$, $\forall q \ge 2$).** *Every finite sinkless digraph $G = (V, E) \in \mathrm{QFree}(q)$ ($q \ge 2$) of order $n \le q + 2$ satisfies $c_D(G) \ge 1$ (and hence $c_D(G) = 1$, since every such digraph contains or contracts onto an order/degree bound attaining equality on $C_{q+1}$ when $n = q + 1$, and $c_D(G) \ge 1$ holds universally for $n = q + 2$).*

**Proof.** At $q = 2$, $Q = I, K = 0$ works at every order. Assume $q \ge 3$ ($s \ge 2, r \ge 1$). Since $G$ is finite and sinkless, it contains a directed cycle, whose shortest length $\ell$ satisfies $\ell \ge q + 1$ by $\mathrm{QFree}(q)$. Hence $n \ge q + 1$.
- If **$n = q + 1$**, then $\ell = q + 1$ and $G \cong C_{q+1}$ (any chord closes a shorter cycle of length $\le q$), where $S = J_{q+1}$ and $Q = \frac{1}{q+1} J_{q+1}, K = 0$ gives $c_D = 1$.
- Suppose **$n = q + 2$**, so $\ell \in \{q + 1, q + 2\}$:
  - *Case 1 ($\ell = q + 2$):* $G$ has a Hamiltonian $(q+2)$-cycle, and no chord can exist because a chord advancing $\Delta \in \{2, \dots, q + 1\}$ steps creates a cycle of length $q + 3 - \Delta \le q + 1 < \ell$. Thus $G \cong C_{q+2}$ is shortcut-free with positive indegrees, so `DATG #108 §1.2` gives $1 \le c_P(G) \le c_D(G)$.
  - *Case 2 ($\ell = q + 1$):* $G$ contains an induced chordless $(q+1)$-cycle $C = (0 \to 1 \to \dots \to q \to 0)$ plus one vertex $w \notin C$. On $C \times C$, complementary forward and reverse cycle paths sum to $q + 1 = r + s$, so $(S_G)_{ij} = 1$ for all $i, j \in C$. Since $G$ is sinkless, $O_G(w) \subseteq C$ is nonempty.
    - *Subcase 2a ($I_G(w) = \varnothing$, so $w$ is a source):* Every $i \in C$ has $O_G(i) = \{(i + 1) \bmod (q + 1)\}$ of size $1$. Let $g_{\max}$ be the maximum number of consecutive vertices of $C$ outside $O_G(w)$.
      - If $g_{\max} \le s - 1$: for any $x \in C$, either $(x + 1) \bmod (q + 1) \in O_G(w)$ (so $x$ and $w$ share a successor, giving $(S_G)_{w, x} = 1$), or $(x + 1) \bmod (q + 1) \notin O_G(w)$, in which case $x$ lies in a non-$O_G(w)$ gap of length $\le s - 1$ and is not its last vertex, placing $x$ at most $s - 2$ cycle steps after the preceding member of $O_G(w)$; thus $d_G(w, x) \le 1 + (s - 2) = s - 1 \le r$ (since $q \ge 3$), so $x \in H_r(w)$ and $(S_G)_{w, x} = 1$. Hence **$S_G = J_{q+2}$**! Taking $Q = \frac{1}{q+1} \mathbf{1}_V \mathbf{1}_C^\top$ and $K = 0$ gives $(Q M_G)_{i, j} = 1$ for $j \in C$ and $0$ for $j = w$, so $\operatorname{Sym}(Q M_G) \le J_{q+2} = S_G$.
      - If $g_{\max} \ge s$: relabel $C$ so $1 \in O_G(w)$ while $\{1 - s, \dots, 0\} \pmod{q + 1}$ is disjoint from $O_G(w)$. Then $d_G(w, 0) \ge s + 1 > s$ and $d_G(0, w) = \infty$. For each $1 \le j < s$, $0 \notin H_j(w) \subsetneq C$, so $G[H_j(w)]$ is a nonempty proper induced subgraph of $C_{q+1}$ (a union of directed paths, hence acyclic!) and admits a horizon-sink, as does every $i \in C$. Pack $\lambda_k = 1$ on all $k \in C = C_{\mathrm{clean}}$ ($\tau_{\mathrm{clean}}^{\mathrm{pack}} = q + 1$) and cover $V$ by the $q + 1$ entrance-clean sets $U_1 = \{0, w\} \subseteq I_G(1)$ and $U_j = \{j - 1\} \subseteq I_G(j)$ ($j \in C \setminus \{1\}$, $\tau_{\mathrm{clean}}^{\mathrm{cov}} = q + 1$). Theorem 2.2 proves $c_D(G) \ge 1$.
    - *Subcase 2b ($I_G(w) \ne \varnothing$):* For every $a \in I_G(w)$ and $b \in O_G(w)$, the cycle $b \to \dots \to a \to w \to b$ has length $((a - b) \bmod (q + 1)) + 2 \ge q + 1$, forcing **$b - a \in \{1, 2\} \pmod{q + 1}$ for all $(a, b) \in I_G(w) \times O_G(w)$**. Since $q + 1 \ge 4$, only four configurations up to cyclic shift can occur:
      1. $I_G(w) = \{0\}, O_G(w) = \{1\}$: $w$ is a 1-point `#108 §4.1` insertion at mark $y = 0$ on $C_{q+1}$, so Theorem 2.2 (and Construction B) gives $1 \le c_F(G) \le c_D(G)$.
      2. $I_G(w) = \{0\}, O_G(w) = \{2\}$: $w$ and $1$ are twin duplicates ($S_G = J_{q+2}$); setting $p_w = p_1 = \frac{1}{2(q+1)}$ and $p_i = \frac{1}{q+1}$ on $C \setminus \{1\}$ gives $M_G^\top p = \mathbf{1}$, so $Q = \mathbf{1}_V p^\top, K = 0$ proves $c_P(G) = c_D(G) = 1$.
      3. $I_G(w) = \{0\}, O_G(w) = \{1, 2\}$: Here $H_r(w) = \{1, 2, \dots, r + 1\}$ ($r + 1$ vertices of $C$) and $H_r^\top(w) = \{q - r + 2, \dots, q, 0\}$ ($r$ vertices of $C$). If $q = 2r$ is even, $(r + 1) + r = 2r + 1 = |C|$, so $S_G = J_{q+2}$. If $q = 2r + 1$ is odd ($|C| = 2r + 2, s = r + 1$), the lone remaining vertex $r + 2 \in C$ satisfies both $d_G(w, r + 2) = r + 1 = s$ (via $w \to 2 \to \dots \to r + 2$) and $d_G(r + 2, w) = (2r + 2 - (r + 2)) + 1 = r + 1 = s$ (via $r + 2 \to \dots \to 0 \to w$), so $2(S_G)_{w, r+2} = 1 + 1 = 2$ and again **$S_G = J_{q+2}$**! Setting $p_i = \frac{1}{q+1}$ on $C$ and $p_w = 0$ gives $(M_G^\top p)_j = 1$ on $C$ and $(M_G^\top p)_w = \frac{q}{q+1} < 1$, so $Q = \mathbf{1}_V p^\top, K = 0$ proves $c_P(G) = c_D(G) = 1$.
      4. $I_G(w) = \{0, 1\}, O_G(w) = \{2\}$: Reversal of (3) gives $S_G = J_{q+2}$; setting $p_1 = 0$ and $p_u = \frac{1}{q+1}$ for all $u \in (C \setminus \{1\}) \cup \{w\}$ gives $(M_G^\top p)_1 = \frac{q}{q+1} < 1$ and $(M_G^\top p)_u = 1$ for all $u \ne 1$, so $Q = \mathbf{1}_V p^\top, K = 0$ proves $c_P(G) = c_D(G) = 1$. $\square$

---

### 4.2. Extreme-face rank geometry, complete rank-2 CP classification, and the non-CP threshold

Recall `DATG #108 §6.1`: if $c_D(G) < 1$, maximizing $\Phi(Y) := D_{\mathrm{all}}(Y) - \langle S, Y \rangle > 0$ on the compact slice $\{Y \succeq 0, Y \ge 0, \operatorname{tr} Y = 1\}$ attains an extreme point $Y = V V^\top$ ($V \in \mathbb{R}^{n \times p}$ of full column rank $p = \operatorname{rank}(Y)$) satisfying
$$
\frac{p(p + 1)}{2} \;\le\; 1 + Z + \sum_{i=1}^n (|J_i| - 1), \tag{4.1}
$$
where $Z = |\{(i, j) : 1 \le i < j \le n,\ v_i \ne 0,\ v_j \ne 0,\ v_i \cdot v_j = 0\}|$ and $J_i = \arg\min_{j \in V} (M Y_{i:}^\top)_j$. Moreover, restricting $G$ to $P = \{i \in V : Y_{ii} > 0\}$ preserves strict separation (`#108 §6.2`). Recall also that $Y \in \mathrm{DNN}_n$ ($Y \succeq 0, Y \ge 0$) is *completely positive* ($Y \in \mathrm{CP}_n$) if $Y = B B^\top$ for some entrywise nonnegative matrix $B \in \mathbb{R}_+^{n \times m}$.

**Theorem 4.2 (Complete rank-2 DNN = CP classification, bipartite zero-graph rigidity, & non-CP separator threshold, $\forall q \ge 2$).** *Let $G = (V, E) \in \mathrm{QFree}(q)$ ($q \ge 2$) be sinkless of order $n$.*
1. *(Exact rank-2 nonnegative factorization & complete bipartite zero-graph)* *Every symmetric matrix $Y \in \mathrm{DNN}_n$ of rank $p \le 2$ is completely positive of CP-rank $p$: for $p = 2$, there exist $x, y \in \mathbb{R}_+^n$ linearly independent such that*
   $$
   Y = x x^\top + y y^\top. \tag{4.2}
   $$
   *Partitioning $P = \{i \in V : Y_{ii} > 0\}$ into $A_x = \{i \in P : x_i > 0, y_i = 0\}$, $A_y = \{i \in P : x_i = 0, y_i > 0\}$, and $A_{xy} = \{i \in P : x_i > 0, y_i > 0\}$, the off-diagonal zero set among nonzero rows is **precisely the complete bipartite graph $A_x \times A_y$** ($Z = |A_x| \cdot |A_y|$). In particular, a rank-2 extreme separator with unique row minimizers ($|J_i| = 1$ for all $i \in P$) must satisfy $|A_x| \cdot |A_y| \ge 2$ (both pure axes nonempty, one of size $\ge 2$).*
2. *(Exclusion of arbitrary-rank disjoint-support CP separators & weighted-CH row defect bound)* *For any completely positive matrix $Y = \sum_{r=1}^m u^{(r)} (u^{(r)})^\top$ ($u^{(r)} \in \mathbb{R}_+^n$), if $G$ passes weighted CH ($M^\top p \le \mathbf{1}$ for some $p \in \Delta(V)$), then $D_{\mathrm{all}}(Y) \le \mathbf{1}^\top Y \mathbf{1}$, so $D_{\mathrm{all}}(Y) > \langle S, Y \rangle$ requires $\langle J - S, Y \rangle > \sum_{i \in V} ((Y \mathbf{1})_i - d_i(Y)) \ge 0$. Furthermore, if the supports $\operatorname{supp}(u^{(1)}), \dots, \operatorname{supp}(u^{(m)})$ are pairwise disjoint (for example, $A_{xy} = \varnothing$ in `(4.2)`), then*
   $$
   D_{\mathrm{all}}(Y) = \sum_{r=1}^m (\mathbf{1}^\top u^{(r)}) \min_{j \in V} (M u^{(r)})_j, \tag{4.3}
   $$
   *which satisfies $D_{\mathrm{all}}(Y) \le \langle S, Y \rangle$ whenever `#102`'s scalar twin visibility inequality $(u)^\top S u \ge (\mathbf{1}^\top u) \min(M u)$ holds on $G$.*
3. *(Strict $(n \ge 5, \operatorname{rank} \ge 3)$ boundary for non-CP DNN separators & unique-minimizer sparsity)* *Every matrix $Y \in \mathrm{DNN}_n \setminus \mathrm{CP}_n$ satisfies **both** $n \ge 5$ and $\operatorname{rank}(Y) \ge 3$. For general rank $p \ge 1$, any full-support extreme separator with unique row minimizers ($|J_i| = 1\ \forall i$) must have at least $Z \ge \frac{p(p+1)}{2} - 1$ orthogonal pairs of positive Gram rows.*

**Proof.**
1. For $p = 1$, $Y = v v^\top \ge 0$ forces all nonzero entries of $v$ to have the same sign, so $Y = |v| |v|^\top$. For $p = 2$, write $Y = V V^\top$ with rows $v_i \in \mathbb{R}^2$. On $P = \{i : v_i \ne 0\}$, normalize $\hat{v}_i = v_i / \|v_i\|_2 \in S^1$. Since $\hat{v}_i \cdot \hat{v}_j \ge 0$ for all $i, j \in P$, picking any $i_0 \in P$ places all $\hat{v}_i$ in the closed semicircle $\{\theta \in [\theta_{i_0} - \pi/2,\ \theta_{i_0} + \pi/2]\}$ around $\hat{v}_{i_0}$. Let $\theta_{\min} = \min_{i \in P} \theta_i$ and $\theta_{\max} = \max_{i \in P} \theta_i$ in that interval. Since $\hat{v}_{i_{\min}} \cdot \hat{v}_{i_{\max}} = \cos(\theta_{\max} - \theta_{\min}) \ge 0$ and $0 \le \theta_{\max} - \theta_{\min} \le \pi$, we have $\theta_{\max} - \theta_{\min} \le \pi / 2$! Rotating $\mathbb{R}^2$ by $-\theta_{\min} \in O(2)$ sends every $\theta_i - \theta_{\min}$ into $[0, \pi / 2]$, where both coordinates $(x_i, y_i)$ are nonnegative, proving `(4.2)`. For $(x_i, y_i), (x_j, y_j) \in \mathbb{R}_+^2 \setminus \{(0, 0)\}$, $x_i x_j + y_i y_j = 0 \iff (x_i = 0 \text{ and } y_j = 0) \text{ or } (y_i = 0 \text{ and } x_j = 0)$, giving the complete bipartite zero-graph $A_x \times A_y$ with $Z = |A_x| |A_y|$. When $p = 2$ and $|J_i| = 1$ ($\forall i$), `(4.1)` reads $3 \le 1 + Z \implies Z = |A_x| |A_y| \ge 2$.
2. For $Y = \sum_{r=1}^m u^{(r)} (u^{(r)})^\top$ ($u^{(r)} \ge 0$) and $M^\top p \le \mathbf{1}$ ($p \in \Delta(V)$),
   $$
   d_i(Y) = \min_{j \in V} (Y M^\top)_{ij} \le \sum_{j \in V} p_j (Y M^\top)_{ij} = (Y M^\top p)_i \le (Y \mathbf{1})_i,
   $$
   and summing over $i \in V$ yields $D_{\mathrm{all}}(Y) \le \mathbf{1}^\top Y \mathbf{1} = \langle S, Y \rangle + \langle J - S, Y \rangle$. When the supports $\operatorname{supp}(u^{(r)})$ are pairwise disjoint, for each $i \in \operatorname{supp}(u^{(r)})$ we have $Y_{i:} = u_i^{(r)} (u^{(r)})^\top$, so $d_i(Y) = u_i^{(r)} \min_j (M u^{(r)})_j$; summing over $i$ gives `(4.3)`, while $\langle S, Y \rangle = \sum_{r=1}^m (u^{(r)})^\top S u^{(r)}$. Thus scalar twin visibility implies $D_{\mathrm{all}}(Y) \le \langle S, Y \rangle$.
3. By (1), every DNN matrix of rank $p \le 2$ is in $\mathrm{CP}_n$. Suppose $n \le 4$ and $Y \in \mathrm{DNN}_n$ has rank $p \in \{3, 4\}$. By `#108 §6.2` we may assume all diagonals are positive. If $Y$ has a zero entry $Y_{ij} = 0$, then at $n = 3$ row $i$ or $j$ splits off as a $1 \oplus 2$ block sum (CP by (1)), while at $n = 4$ either a vertex is isolated in the support graph or the zero graph is a subset of a matching (say $Y_{12} = 0$), where subtracting a maximal nonnegative rank-one boundary term reduces rank to $\le 2$ while preserving PSD and nonnegativity by Schur complement. If $Y > 0$ is strictly entrywise positive of order $n \le 4$, moving along $(1 - t) Y + t (\text{rank-1 nonnegative})$ until either rank drops or an off-diagonal entry hits $0$ reduces to the zero-entry case (Maxfield–Minc). Thus $Y \in \mathrm{DNN}_n \setminus \mathrm{CP}_n \implies n \ge 5$ and $\operatorname{rank}(Y) \ge 3$ (attained at $n = 5$ by the cyclic pentagon matrices, verified by exact rational $L D L^\top$ in Suite 4B). The bound $Z \ge \frac{p(p+1)}{2} - 1$ when $|J_i| = 1$ is immediate from `(4.1)`. $\square$

---

### 4.3. Automorphism-orbit concavity compression and why coupled affine returns restore $c_D > 1$

In `DATG #108 §2.1–§2.2`, the affine-plane forward separator $Y = V V^\top$ achieved $D_{\mathrm{fwd}}(Y) > \langle S, Y \rangle$ at $q \ge 5, k > 40 q^3$ by giving private return chains vector $0$, which made $D_{\mathrm{all}}(Y) = 0$. What happens if one modifies the return layers to eliminate zero-score escapes while preserving $\mathrm{AGL}(2, \mathbb{F}_k)$ symmetry (or any subgroup $\Pi \le \mathrm{Aut}(G)$)?

**Proposition 4.3 (Automorphism-orbit concavity compression, $\forall q \ge 2$).** *Let $G = (V, E) \in \mathrm{QFree}(q)$, let $\Pi \le \mathrm{Aut}(G)$ be any automorphism subgroup preserving the allowed row sets ($\pi(E_i) = E_{\pi(i)}$ for all $\pi \in \Pi, i \in V$), and for any $Y \in \mathrm{DNN}_V$ define the orbit average $\bar{Y} := \frac{1}{|\Pi|} \sum_{\pi \in \Pi} P_\pi Y P_\pi^\top$. Then $\bar{Y} \in \mathrm{DNN}_V$, $\operatorname{tr} \bar{Y} = \operatorname{tr} Y$, $\langle S, \bar{Y} \rangle = \langle S, Y \rangle$, and*
$$
D_E(\bar{Y}) \;\ge\; D_E(Y). \tag{4.4}
$$
*In particular, $G$ fails `(1.1)` at level $c$ if and only if it admits a $\Pi$-invariant rational DNN separator $\bar{Y}$.*

**Proof.** Each $P_\pi Y P_\pi^\top$ is symmetric, PSD, entrywise nonnegative, of trace $\operatorname{tr} Y$, and satisfies $\langle S, P_\pi Y P_\pi^\top \rangle = \langle P_\pi^\top S P_\pi, Y \rangle = \langle S, Y \rangle$ since $\pi \in \mathrm{Aut}(G)$ commutes with $A, M$, and $S$. By concavity of row-wise minimum (`min_j sum_\pi >= sum_\pi min_j`) and $P_\pi M^\top = M^\top P_\pi$,
$$
D_E(\bar{Y}) = \sum_{i \in V} \min_{j \in E_i} \frac{1}{|\Pi|} \sum_{\pi \in \Pi} (P_\pi Y M^\top P_\pi^\top)_{ij} \ge \frac{1}{|\Pi|} \sum_{\pi \in \Pi} \sum_{i \in V} \min_{j \in E_i} (Y M^\top)_{\pi^{-1}(i), \pi^{-1}(j)} = D_E(Y),
$$
using $\pi^{-1}(E_i) = E_{\pi^{-1}(i)}$ to reindex each inner sum. $\square$

**Exact structural diagnosis of coupled affine returns.** In `#108 §2.1`, parallel distinct lines $L_1 \parallel L_2$ satisfy $S_{L_1, L_2} = 0$ (which hides the positive class-contrast inner product $Y_{L_1, L_2} = k \eta^2 > 0$ from $\langle S, Y \rangle$) *precisely* because $L_1$ and $L_2$ have disjoint point sets ($O(L_1) \cap O(L_2) = \varnothing$) and private predecessors ($I(L_1) \cap I(L_2) = \varnothing$). Attempting to lift $D_{\mathrm{all}}(Y) > 0$ faces a double bind:
1. If parallel lines share a return predecessor at layer $q + 1$ (period $q + 2$) or layer $q$ (period $q + 1$), then $I(L_1) \cap I(L_2) \ne \varnothing$ immediately turns $(L_1, L_2)$ into a twin pair ($S_{L_1, L_2} = 1$), charging $m(k - 1) k \eta^2$ to $\langle S, Y \rangle$ and destroying the parallel-class savings.
2. If instead layer $q$ has $k + 1$ class hubs $C_q[c]$ branching into $m = k(k + 1)$ private line-predecessors $W_{q+1}[L] \to L$ (keeping $S_{L_1, L_2} = 0$!) and one forces positive unrestricted scores everywhere by giving every layer positive vectors (even adding $m k$ dense transitive triangles $W_{q+1}[L] \to P$), then any positive minimum score $d_L(Y) > 0$ forces $\min_{W} (Y_{L, W} + q Y_{L, L'}) > 0$ across *transverse* classes where $Y_{L, L'} = 0$, requiring uniform background mass across all $m$ return nodes whose $O(m^2)$ cross-layer mask pairings in $\langle S, Y \rangle$ overwhelm the $O(m k)$ parallel contrast gain (yielding $c_D > 1.45$ across all tested coupled-return and dense-TT affine configurations).

**Honest scope verdict on universal Gate 2.** Across all exact rational Gram probes (`Suite 4B` of [`verify_carbon8.py`](./verify_carbon8.py)) and extensive multi-cutoff SDP and adversarial arc-edit sweeps over dense transitive-triple `QFree(q)` graphs, **zero** violations of $c_D(G) \ge 1$ were found. Whether $c_D(G) \ge 1$ holds universally for all sinkless `QFree(q)` digraphs of order $n \ge q + 3$ remains **open**.

---

## 5. Two Parameter-Free Intrinsic Twin-Gram Ridge-Leverage PSD Certificates ($\forall q \ge 2$)

In `DATG #99 Part C`, two short-walk tests (`(C3)` and `(C5)`) required solving an external SDP or SOCP over anonymous walk-count profiles $((A^j \mathbf{1})_x)_{0 \le j < q}$ (which lose labeled incidence under the marginal collisions of `DATG #104 §1.2` / `#68 Thm 9.1`), while `DATG #104 Part III` gave LP/contraction tests without PSD Gram matrices, and `DATG #108` Constructions A and B and `#104 Prop II.2` failed in the presence of dense transitive triangles and degenerated to $Q = I, K = 0$ at $q = 2$.

We introduce **two $100\%$ parameter-free, solver-free, labeled-incidence PSD certificates** — **$\mathcal{C}_{\mathrm{out}}$** and **$\mathcal{C}_{\mathrm{in}}$** — built directly from the outgoing and incoming twin-codegree Gram matrices $A A^\top$ and $A^\top A$ for **every integer $q \ge 2$ (including $q = 2$)**.

### 5.1. Definitions and Loewner ridge-leverage inequalities

For any digraph $G = (V, E)$ of order $n$, put $F_{\mathrm{out}} := [\mathbf{1}, A] \in \mathbb{Q}^{V \times (1 + n)}$ and $F_{\mathrm{in}} := [\mathbf{1}, A^\top] \in \mathbb{Q}^{V \times (1 + n)}$. Form the strictly positive definite rational twin-regularized Gram matrices and their ridge-leverage PSD operators:
$$
G_{\mathrm{out}} := I + F_{\mathrm{out}} F_{\mathrm{out}}^\top = I + J + A A^\top \succ 0, \qquad
R_{\mathrm{out}} := I - G_{\mathrm{out}}^{-1} = F_{\mathrm{out}} \big(I + F_{\mathrm{out}}^\top F_{\mathrm{out}}\big)^{-1} F_{\mathrm{out}}^\top \succeq 0, \tag{5.1}
$$
$$
G_{\mathrm{in}} := I + F_{\mathrm{in}} F_{\mathrm{in}}^\top = I + J + A^\top A \succ 0, \qquad
R_{\mathrm{in}} := I - G_{\mathrm{in}}^{-1} = F_{\mathrm{in}} \big(I + F_{\mathrm{in}}^\top F_{\mathrm{in}}\big)^{-1} F_{\mathrm{in}}^\top \succeq 0. \tag{5.2}
$$
(Note the second equality in `(5.1)`–`(5.2)` holds identically because $(I + F F^\top) F = F (I + F^\top F) \implies (I + F F^\top)^{-1} F = F (I + F^\top F)^{-1} \implies F(I + F^\top F)^{-1} F^\top = (I + F F^\top)^{-1} F F^\top = I - (I + F F^\top)^{-1}$.) Since $G_{\bullet} \succeq I \succ 0$, both $G_{\mathrm{out}}$ and $G_{\mathrm{in}}$ admit unique **exact rational $L D L^\top$ Cholesky factorizations** with strictly positive pivots $D_k \ge 1$, while $R_{\mathrm{out}}, R_{\mathrm{in}} \succeq 0$ are positive semidefinite of exact ranks $\operatorname{rank}([\mathbf{1}, A])$ and $\operatorname{rank}([\mathbf{1}, A^\top])$, respectively. Define the parameter-free rational probability vectors
$$
p_x^{\mathrm{out}} := \frac{(R_{\mathrm{out}})_{xx}}{\operatorname{tr}(R_{\mathrm{out}})}, \qquad
p_x^{\mathrm{in}} := \frac{(R_{\mathrm{in}})_{xx}}{\operatorname{tr}(R_{\mathrm{in}})} \qquad (x \in V). \tag{5.3}
$$
- **Certificate $\mathcal{C}_{\mathrm{out}}$** passes on $(G, q)$ iff $M^\top p^{\mathrm{out}} \le \mathbf{1}$.
- **Certificate $\mathcal{C}_{\mathrm{in}}$** passes on $(G, q)$ iff $M^\top p^{\mathrm{in}} \le \mathbf{1}$.

**Lemma 5.1 (Loewner ridge-leverage sandwich & Sherman–Morrison trace bound).** *For any matrix $B \in \mathbb{R}^{V \times V}$, write $F = [\mathbf{1}, B]$, $X = I + B B^\top \succeq I$, and $R(B) = I - (X + J)^{-1} = F(I + F^\top F)^{-1} F^\top \succeq 0$. Then:*
1. *(Strict positivity & unit cap)* *For every $x \in V$, $0 < \frac{1}{1 + n + \|B\|_2^2} \le R(B)_{xx} < 1$.*
2. *(Identical-row cluster compression)* *If $S \subseteq V$ is any subset of vertices with identical rows in $B$ ($B_{x:} = B_{y:}$ for all $x, y \in S$), then*
   $$
   \sum_{x \in S} R(B)_{xx} \le 1. \tag{5.4}
   $$
3. *(Invariant-block lower bound)* *If $S \subseteq V$ ($|S| = m$) satisfies $B[S, :] B[V \setminus S, :]^\top = 0$ and $B[S, :] B[S, :]^\top = I_m + c J_m$ for some $c \ge 0$, then for every $x \in S$,*
   $$
   R(B)_{xx} \ge \frac{1}{2} + \frac{c}{2(2 + c m)} \ge \frac{1}{2}, \qquad \sum_{x \in S} R(B)_{xx} \ge \frac{m}{2}. \tag{5.5}
   $$
4. *(Rank-one trace perturbation)* *In the Loewner PSD order, $0 \preceq R(B) - (I - X^{-1}) = \frac{X^{-1} \mathbf{1}\mathbf{1}^\top X^{-1}}{1 + \mathbf{1}^\top X^{-1} \mathbf{1}}$, and*
   $$
   0 \;\le\; \sum_{x \in V} \Big( R(B)_{xx} - \big(I - X^{-1}\big)_{xx} \Big) \;<\; 1. \tag{5.6}
   $$

**Proof.**
1. Since $X + J \succ 0$, $(X + J)^{-1} \succ 0$ has positive diagonal, so $R(B)_{xx} = 1 - (X + J)^{-1}_{xx} < 1$. Conversely, $I + F^\top F \preceq (1 + \|F\|_2^2) I \preceq (1 + n + \|B\|_2^2) I$ gives $R(B)_{xx} \ge \|F_{x:}\|_2^2 / (1 + n + \|B\|_2^2) \ge 1 / (1 + n + \|B\|_2^2) > 0$ (since $F_{x,0} = 1$).
2. Let $P_F$ be the orthogonal projector onto $\operatorname{colspan}(F)$. On $\operatorname{colspan}(F^\top)$, $(I + F^\top F)^{-1} \preceq (F^\top F)^+$, so $R(B) = F(I + F^\top F)^{-1} F^\top \preceq P_F$. Because every vector in $\operatorname{colspan}(F)$ is constant on $S$, every vector supported on $S$ orthogonal to $u_S := |S|^{-1/2} \mathbf{1}_S$ lies in $(\operatorname{colspan} F)^\perp = \ker P_F$. Extending $\{u_S\}$ to an orthonormal basis of $\mathbb{R}^S \subseteq \mathbb{R}^V$ gives $\sum_{x \in S} R(B)_{xx} \le \sum_{x \in S} (P_F)_{xx} = u_S^\top P_F u_S \le \|u_S\|_2^2 = 1$.
3. Since $J \succeq 0$, $X + J \succeq X \succ 0$; by operator antitonicity of inversion on $\mathrm{PD}_n$, $(X + J)^{-1} \preceq X^{-1}$, so $R(B) \succeq I - X^{-1}$. On the invariant block $S$, $X[S, S] = 2 I_m + c J_m$ has inverse $\frac{1}{2}(I_m - \frac{c}{2 + c m} J_m)$, whose diagonal subtraction from $1$ yields `(5.5)`.
4. By the Sherman–Morrison identity, $(X + \mathbf{1}\mathbf{1}^\top)^{-1} = X^{-1} - \frac{X^{-1}\mathbf{1}\mathbf{1}^\top X^{-1}}{1 + \mathbf{1}^\top X^{-1}\mathbf{1}}$. Since $X \succeq I$, $0 \prec X^{-1} \preceq I$, so $\|X^{-1} \mathbf{1}\|_2^2 = \mathbf{1}^\top X^{-2} \mathbf{1} \le \mathbf{1}^\top X^{-1} \mathbf{1} < 1 + \mathbf{1}^\top X^{-1} \mathbf{1}$, proving `(5.6)` upon taking traces. $\square$

---

### 5.2. Soundness and exact positive-equality characterization

Recall that the CH matrix game has value $v_q(G) = \max_{w \in \Delta(V)} \min_{i \in V} (M w)_i = \min_{p \in \Delta(V)} \max_{j \in V} (M^\top p)_j$. Over $\mathbb{Z}$, $\det M \equiv 1 \pmod q$ and $\operatorname{adj}(M) \mathbf{1} \equiv \mathbf{1} \pmod q$, so $M^{-1} \mathbf{1}$ and $M^{-\top} \mathbf{1}$ always exist and have **no zero entries** (`DATG #104 §1`).

**Theorem 5.2 (Soundness & exact positive-equality rigidity, $\forall q \ge 2$).** *Fix any integer $q \ge 2$ and either certificate $\mathcal{C}_{\bullet} \in \{\mathcal{C}_{\mathrm{out}}, \mathcal{C}_{\mathrm{in}}\}$ on a digraph $G = (V, E) \in \mathrm{QFree}(q)$.*
1. *If $\mathcal{C}_{\bullet}$ passes ($M^\top p^{\bullet} \le \mathbf{1}$), then $p^{\bullet} > 0$ is a strictly positive rational dual CH certificate and $v_q(G) \le 1$ (with strict game inequality $v_q(G) < 1$ whenever $M^\top p^{\bullet} < \mathbf{1}$).*
2. *Among digraphs passing $\mathcal{C}_{\bullet}$, game equality $v_q(G) = 1$ is **automatically positive equality** (with unique optimal primal and dual strategies $w_* > 0, p_* > 0$) and holds **if and only if***
   $$
   M^{-1} \mathbf{1} > 0 \qquad \text{and} \qquad \operatorname{diag}(R_{\bullet}) = \operatorname{tr}(R_{\bullet})\, M^{-\top} \mathbf{1} \quad \big(\text{equivalently, } M^\top \operatorname{diag}(R_{\bullet}) = \operatorname{tr}(R_{\bullet})\, \mathbf{1}\big). \tag{5.7}
   $$
   *In particular, `(5.7)` holds for both $\mathcal{C}_{\mathrm{out}}$ and $\mathcal{C}_{\mathrm{in}}$ at every cutoff $q \ge 2$ on all vertex-transitive tight `QFree(q)` models, including $C_{q+1}$, all cyclic intervals $I_d = C(q d + 1; \{1, \dots, d\})$, and all iterated lexicographic cycle towers $T_k = C_{q+1}^{\circ k}$.*

**Proof.** Part (1) is immediate from Lemma 5.1(1) ($p^{\bullet} > 0$, $\mathbf{1}^\top p^{\bullet} = 1$) and pairing: for every $w \in \Delta(V)$, $\min_i (M w)_i \le (p^{\bullet})^\top M w = (M^\top p^{\bullet})^\top w \le \mathbf{1}^\top w = 1$.

For (2), suppose $\mathcal{C}_{\bullet}$ passes ($M^\top p^{\bullet} \le \mathbf{1}$) and $v_q(G) = 1$. Choose an optimal primal law $w \in \Delta(V)$ with $M w \ge \mathbf{1}$. Then
$$
1 \le (p^{\bullet})^\top M w = (M^\top p^{\bullet})^\top w \le \mathbf{1}^\top w = 1.
$$
Because $p^{\bullet} > 0$ has every coordinate strictly positive and $M w - \mathbf{1} \ge 0$, $(p^{\bullet})^\top (M w - \mathbf{1}) = 0$ forces $M w = \mathbf{1}$, so $w = M^{-1} \mathbf{1}$. Since no entry of $\operatorname{adj}(M) \mathbf{1} \equiv \mathbf{1} \pmod q$ can vanish, $w \ge 0$ implies $w = M^{-1} \mathbf{1} > 0$! Now $w > 0$ and $(\mathbf{1} - M^\top p^{\bullet})^\top w = 0$ with $\mathbf{1} - M^\top p^{\bullet} \ge 0$ force $M^\top p^{\bullet} = \mathbf{1}$, so $p^{\bullet} = M^{-\top} \mathbf{1} > 0$, which is `(5.7)`. Uniqueness of both optimal laws follows by pairing any optimal strategy against the strictly positive opposite equalizer.

Conversely, if `(5.7)` holds, then $p^{\bullet} = M^{-\top} \mathbf{1} > 0$ satisfies $M^\top p^{\bullet} = \mathbf{1}$; moreover, $1 = \mathbf{1}^\top p^{\bullet} = \mathbf{1}^\top M^{-\top} \mathbf{1} = \mathbf{1}^\top (M^{-1} \mathbf{1})$, so $w_* := M^{-1} \mathbf{1} > 0$ also sums to $1$ and satisfies $M w_* = \mathbf{1}$, certifying positive equality $v_q(G) = 1$. On any vertex-transitive tight graph ($M \mathbf{1} = M^\top \mathbf{1} = n \mathbf{1}$), $\mathrm{Aut}(G)$ commutes with $G_{\mathrm{out}}$ and $G_{\mathrm{in}}$, making $\operatorname{diag}(R_{\mathrm{out}})$ and $\operatorname{diag}(R_{\mathrm{in}})$ constant, so $p^{\mathrm{out}} = p^{\mathrm{in}} = \frac{1}{n} \mathbf{1} = M^{-\top} \mathbf{1}$. $\square$

---

### 5.3. Strict bidirectional separations across all $q \ge 2$ (including $q = 2$)

We construct two explicit infinite families $\mathcal{G}_{\mathrm{out}}(q, m)$ and $\mathcal{G}_{\mathrm{in}}(q, m)$ for **every integer $q \ge 2$**:

- **Family $\mathcal{G}_{\mathrm{out}}(q, m)$** ($L = 2q + 3$, order $n = L + 2m$): Take a spine $x_0 \to x_1 \to \dots \to x_{L-1}$ with transitive chord $x_1 \to x_3$, plus $m$ feeder pairs $(u_i, a_i)$ ($0 \le i < m$) with $x_{L-1} \to u_i \to a_i$ and $a_i \to x_0, x_1$ (forming $m$ transitive triangles $a_i \to x_0 \to x_1, a_i \to x_1$). For the first $q + 2$ indices $0 \le i < q + 2$, include also $u_i \to x_0$ (forming $q + 2$ more transitive triangles $u_i \to a_i \to x_0, u_i \to x_0$, total $m + q + 3$ transitive triangles).
- **Family $\mathcal{G}_{\mathrm{in}}(q, m)$** ($L = 2q + 3, K = 2q + 2$, order $n = L + K + 2 + 2m = 4q + 7 + 2m$): Take an entry spine $s_0 \to s_1 \to \dots \to s_{L-1}$ with chord $s_1 \to s_3$, a hub $x_0$, a collector spine $z_0 \to z_1 \to \dots \to z_K \to s_0$ with $x_0 \to z_0$, and $m$ pairs $(a_i, b_i)$ ($0 \le i < m$) with $s_{L-1} \to a_i$, $a_i \to x_0, b_i$, and $b_i \to z_t, z_{t+1}$ for $t = i \bmod K$ ($m$ transitive triangles $b_i \to z_t \to z_{t+1}, b_i \to z_{t+1}$). For $0 \le i \le L = 2q + 3$, include also $b_i \to x_0$ (adding $L + 1$ transitive triangles $a_i \to b_i \to x_0, a_i \to x_0$ plus two more $b_0, b_K \to x_0 \to z_0$, total $m + L + 4$ transitive triangles).

**Theorem 5.3 (Strict all-$q$ bidirectional separation on strong prime irregular nonnormal dense-TT digraphs, $\forall q \ge 2$).** *For every integer $q \ge 2$ and every $m \ge 6(q + 1)^2 + 10$ (and verified already at $m = q^2 + 4q + 10$ for $2 \le q \le 4$):*
1. *Both $\mathcal{G}_{\mathrm{out}}(q, m)$ and $\mathcal{G}_{\mathrm{in}}(q, m)$ belong to $\mathrm{QFree}(q)$, are strongly connected, prime, of period one, irregular in both in- and outdegrees, nonnormal ($A A^\top \ne A^\top A$), admit no fractional cycle cover and no junction labeling, fail the uniform dual ($1 + q \Delta^- > n$), and violate the structural hypotheses of `#108` Constructions A and B and `#104 Prop II.2`.*
2. *The two parameter-free PSD certificates separate strictly in both directions:*
   $$
   \begin{array}{c|cc}
   \text{Family } (\forall q \ge 2) & \max_y (M^\top p^{\mathrm{out}})_y & \max_y (M^\top p^{\mathrm{in}})_y \\ \hline
   \mathcal{G}_{\mathrm{out}}(q, m) & < 1 \ \ (\mathcal{C}_{\mathrm{out}} \text{ PASSES}) & > 1 \ \ (\mathcal{C}_{\mathrm{in}} \text{ FAILS}) \\
   \mathcal{G}_{\mathrm{in}}(q, m) & > 1 \ \ (\mathcal{C}_{\mathrm{out}} \text{ FAILS}) & < 1 \ \ (\mathcal{C}_{\mathrm{in}} \text{ PASSES})
   \end{array} \tag{5.8}
   $$

**Proof.**
*Step 1: Structural properties.*
- **$\mathrm{QFree}(q)$, strength, period 1:** In $\mathcal{G}_{\mathrm{out}}(q, m)$, every directed cycle traverses $x_{L-1} \to u_i$ and re-enters the spine at $x_0$ or $x_1$; using $u_i \to x_0 \to x_1 \to x_3 \to \dots \to x_{L-1} \to u_i$ gives the shortest cycle length $1 + 1 + 1 + (L - 4) + 1 = L = 2q + 3 > q$, while routing via $x_1 \to x_2 \to x_3$ gives length $L + 1$, so $\gcd(L, L + 1) = 1$ (period $1$) and strong connectivity holds. In $\mathcal{G}_{\mathrm{in}}(q, m)$, every cycle traverses $z_K \to s_0 \to \dots \to s_{L-1} \to a_i$; even via $s_1 \to s_3$ and $a_i \to b_i \to z_K$, its length is at least $(L - 2) + 1 + 1 + 1 + 1 = L + 2 = 2q + 5 > q$, and $s_1 \to s_2 \to s_3$ adds $+1$ for period $1$.
- **No cycle cover, uniform dual failure, irregularity, nonnormality, no shortcut-free core / junctions:** In $\mathcal{G}_{\mathrm{out}}$ (resp. $\mathcal{G}_{\mathrm{in}}$), the $m$ vertices $u_i$ (resp. $a_i$) share the **single** predecessor $x_{L-1}$ (resp. $s_{L-1}$), precluding any cycle cover. At $x_0$, $d^-(x_0) = m + q + 2$ in $\mathcal{G}_{\mathrm{out}}$ gives $1 + q \Delta^- \ge 1 + 2(m + q + 2) = 2m + 2q + 5 > 2q + 3 + 2m = n$ for all $q \ge 2$, and $d^-(x_0) = m + 2q + 4$ in $\mathcal{G}_{\mathrm{in}}$ gives $1 + q \Delta^- \ge 1 + 2(m + 2q + 4) = 2m + 4q + 9 > 4q + 7 + 2m = n$ for all $q \ge 2$. Since $d^+(x_0) = 1 < d^-(x_0)$, $(A A^\top - A^\top A)_{x_0, x_0} \ne 0$ (nonnormal, irregular). The $\ge m$ transitive triangles whose tails have distinct predecessors ($u_i \to a_i$ or $a_i \to b_i$) cannot be removed by `#108 §4.1` single-mark insertions and forbid all junction labelings.
- **Primality:** Let $U$ be a proper nonsingleton module.
  - In $\mathcal{G}_{\mathrm{out}}$: for $i \ne j$, $u_i \to a_i, u_j \not\to a_i$ splits $\{u_i, u_j\}$ unless $a_i, a_j \in U$, and $u_i \to a_i, u_i \not\to a_j$ splits $\{a_i, a_j\}$ unless $u_i, u_j \in U$; any pair $\{u_i, a_j\}$ is split by $x_1$ ($a_j \to x_1, u_i \not\to x_1$), forcing $x_1 \in U$. Inside the spine $\{x_0, \dots, x_{L-1}\}$, $\{x_0, x_1\}$ is split by $x_3$ ($x_1 \to x_3, x_0 \not\to x_3$), $\{x_2, x_3\}$ is split by $x_4$ ($L = 2q + 3 \ge 7$), and any other spine subset has an immediate spine predecessor with outdegree $1$. Once $U$ contains a spine vertex and any $u_i$ or $a_i$, every remaining $u_j$ ($O(u_j) \ni a_j$) and $a_j$ is forced into $U$, propagating along the spine to $U = V$, contradiction.
  - In $\mathcal{G}_{\mathrm{in}}$: the private matching $a_i \to b_i$ splits every pair in $\{a_i\}$ and in $\{b_i\}$; $a_i \to x_0$ vs $b_i \to z_{t+1}$ ($t + 1 \ge 1$) forces collector/hub vertices whenever $U$ mixes $a$'s and $b$'s; inside the entry spine, $s_1 \to s_3$ and outdegree-$1$ predecessors rule out spine modules; inside $\{x_0, z_0, \dots, z_K\}$, consecutive single-exit arcs $z_t \to z_{t+1}$ and varying $b_i$-predecessor buckets split every proper subset (as $K = 2q + 2 \ge 6$ and $m > 2K$, distinct buckets have disjoint incoming $b$-sets!). Propagation around the circuit forces $U = V$.

*Step 2: Quantitative separation `(5.8)` for all $q \ge 2$ and $m \ge 6(q + 1)^2 + 10$.*
- **On $\mathcal{G}_{\mathrm{out}}(q, m)$:**
  - *$\mathcal{C}_{\mathrm{out}}$ passes:* Let $S_u' := \{u_{q+2}, \dots, u_{m-1}\}$ ($m - q - 2$ vertices). For $u_i \in S_u'$, $O(u_i) = \{a_i\}$ and $I(a_i) = \{u_i\}$, so $(A A^\top)_{u_i, v} = \delta_{u_i, v}$; by Lemma 5.1(3) ($c = 0$), $R_{\mathrm{out}}(u_i, u_i) \ge \frac{1}{2}$, giving $\operatorname{tr}(R_{\mathrm{out}}) > \frac{m - q - 2}{2}$. On $S_a = \{a_0, \dots, a_{m-1}\}$, every vertex has the identical out-neighborhood $O(a_i) = \{x_0, x_1\}$, so Lemma 5.1(2) gives $\sum_{i=0}^{m-1} R_{\mathrm{out}}(a_i, a_i) \le 1$! Using $R_{\mathrm{out}}(v, v) < 1$ elsewhere:
    - At $x_0$: $I(x_0) = S_a \cup \{u_0, \dots, u_{q+1}\}$, so numerator is $< 1 + q(1 + q + 2) = q^2 + 3q + 1$.
    - At $x_1$: $I(x_1) = \{x_0\} \cup S_a$, so numerator is $< 1 + 2q \le q^2 + 3q + 1$.
    - At every $y \notin \{x_0, x_1\}$: $|I(y)| \le 2$, so numerator is $< 1 + 2q$.
    Since $\frac{m - q - 2}{2} \ge \frac{6q^2 + 11q + 14}{2} > q^2 + 3q + 1$ for all $q \ge 2$, $\max_y (M^\top p^{\mathrm{out}})_y < 1$.
  - *$\mathcal{C}_{\mathrm{in}}$ fails:* In $B = A^\top$, for every $a_i$ with $q + 2 \le i < m$, $I(a_i) = \{u_i\}$ and $O(u_i) = \{a_i\}$, so $(A^\top A)_{a_i, v} = \delta_{a_i, v}$ and Lemma 5.1(3) gives $X := \sum_{i=0}^{m-1} R_{\mathrm{in}}(a_i, a_i) \ge \frac{m - q - 2}{2}$. Meanwhile every $u_i$ ($0 \le i < m$) has the **identical** in-neighborhood $I(u_i) = \{x_{L-1}\}$, so Lemma 5.1(2) gives $\sum_{i=0}^{m-1} R_{\mathrm{in}}(u_i, u_i) \le 1$! Hence $\operatorname{tr}(R_{\mathrm{in}}) < 1 + L + X = 2q + 4 + X$. By strict monotonicity of $x \mapsto \frac{q x}{2q + 4 + x}$,
    $$
    (M^\top p^{\mathrm{in}})_{x_0} > \frac{q X}{2q + 4 + X} \ge \frac{q(m - q - 2)}{m - q - 2 + 4q + 8} = \frac{q(m - q - 2)}{m + 3q + 6} > 1,
    $$
    since $(q - 1) m > q(q + 2) + 3q + 6 = q^2 + 5q + 6$ holds for all $q \ge 2$ when $m \ge 6(q + 1)^2 + 10$.

- **On $\mathcal{G}_{\mathrm{in}}(q, m)$:**
  - *$\mathcal{C}_{\mathrm{out}}$ fails:* Delete column $x_0$ from $A$ to form $A_0$, so $A A^\top = A_0 A_0^\top + A_{:x_0} A_{:x_0}^\top \succeq A_0 A_0^\top$. On $S_a = \{a_0, \dots, a_{m-1}\}$, row $a_i$ of $A_0$ is $e_{b_i}^\top$, which is orthogonal to **every** other row of $A_0$ because $I(b_i) = \{a_i\}$ is a singleton! Thus $I + J + A A^\top \succeq I + A_0 A_0^\top$ has $S_a$-block equal to $2 I_m$, and operator antitonicity immediately gives $R_{\mathrm{out}}(a_i, a_i) \ge 1 - \frac{1}{2} = \frac{1}{2}$ for **all** $0 \le i < m$, so $X := \sum_{i=0}^{m-1} R_{\mathrm{out}}(a_i, a_i) \ge \frac{m}{2}$. Meanwhile $S_b' := \{b_{L+1}, \dots, b_{m-1}\}$ partitions into $K = 2q + 2$ buckets of identical out-neighborhoods $\{z_t, z_{t+1}\}$, so Lemma 5.1(2) gives $\sum_{i=L+1}^{m-1} R_{\mathrm{out}}(b_i, b_i) \le K = 2q + 2$, and the remaining $(4q + 7) + (L + 1) = 6q + 11$ vertices outside $S_a \cup S_b'$ each contribute $< 1$. Thus $\operatorname{tr}(R_{\mathrm{out}}) < (8q + 13) + X$, so
    $$
    (M^\top p^{\mathrm{out}})_{x_0} > \frac{q X}{8q + 13 + X} \ge \frac{q m}{m + 16q + 26} > 1
    $$
    since $(q - 1) m \ge m \ge 6(q + 1)^2 + 10 > 16q + 26$ for all $q \ge 2$.
  - *$\mathcal{C}_{\mathrm{in}}$ passes:* In $B = A^\top$, let $X_0 := I + A^\top A$. Every $a_i \in S_a$ has the identical in-neighborhood $I(a_i) = \{s_{L-1}\}$, so Lemma 5.1(2) gives $\sum_{i=0}^{m-1} R_{\mathrm{in}}(a_i, a_i) \le 1$. Next isolate the $(m - 1)$-dimensional contrast subspace $\mathcal{W} := \{u \in \mathbb{R}^V : \operatorname{supp}(u) \subseteq S_b,\ \mathbf{1}_{S_b}^\top u = 0\}$ on $S_b = \{b_0, \dots, b_{m-1}\}$. Since $I(b_i) = \{a_i\}$ for every $0 \le i < m$, $A u = \sum_{i=0}^{m-1} u_{b_i} e_{a_i}$ for any $u \in \mathcal{W}$. Applying $A^\top$ gives $(A^\top A u)_v = \sum_{i : a_i \in I(v)} u_{b_i}$, which equals $u_{b_i}$ when $v = b_i$, equals $\sum_{i=0}^{m-1} u_{b_i} = 0$ when $v = x_0$, and equals $0$ for every $v \notin S_b \cup \{x_0\}$ (since $O(a_i) = \{x_0, b_i\}$). Therefore $(I + A^\top A) u = 2 u$ and $J u = 0$ identically for every $u \in \mathcal{W}$! That is, $\mathcal{W}$ is an exact invariant eigenspace of $G_{\mathrm{in}} = I + J + A^\top A$ with eigenvalue $2$. Let $P_{\mathcal{W}} = I_{S_b} - \frac{1}{m} J_{S_b}$ be the orthogonal projector onto $\mathcal{W}$. Since $G_{\mathrm{in}}$ commutes with $P_{\mathcal{W}}$, $R_{\mathrm{in}} = P_{\mathcal{W}} R_{\mathrm{in}} P_{\mathcal{W}} + (I - P_{\mathcal{W}}) R_{\mathrm{in}} (I - P_{\mathcal{W}}) = \frac{1}{2} P_{\mathcal{W}} + (I - P_{\mathcal{W}}) R_{\mathrm{in}} (I - P_{\mathcal{W}})$. This orthogonal decomposition yields both:
    1. *Trace lower bound:* $\operatorname{tr}(R_{\mathrm{in}}) \ge \operatorname{tr}(\frac{1}{2} P_{\mathcal{W}}) = \frac{m - 1}{2}$.
    2. *Subset upper bound on $S_b$:* Since $(I - P_{\mathcal{W}})|_{S_b} = u_{S_b} u_{S_b}^\top$ has rank $1$ on $S_b$ (with $u_{S_b} = m^{-1/2} \mathbf{1}_{S_b}$) and $R_{\mathrm{in}} \prec I$, $u_{S_b}^\top R_{\mathrm{in}} u_{S_b} < 1$, so for every subset $T \subseteq S_b$:
       $$
       \sum_{b \in T} R_{\mathrm{in}}(b, b) = \frac{1}{2} \sum_{b \in T} \left(1 - \frac{1}{m}\right) + \frac{|T|}{m} (u_{S_b}^\top R_{\mathrm{in}} u_{S_b}) < \frac{|T|}{2} + 1. \tag{5.9}
       $$
    Now check $(M^\top p^{\mathrm{in}})_y$ at every vertex $y \in V$:
    - At $y = x_0$: $I(x_0) = S_a \cup \{b_0, \dots, b_L\}$ ($|T| = L + 1 = 2q + 4$), so numerator is $< 1 + q\big(1 + \frac{2q + 4}{2} + 1\big) = q^2 + 4q + 1$.
    - At $y = z_t$ ($0 \le t \le K$): $z_t$ receives from at most $1$ spine/hub vertex plus $T_t = I(z_t) \cap S_b$ of size $|T_t| \le 2 \lceil m / K \rceil \le \frac{m}{q + 1} + 2$, so by `(5.9)` numerator is $< 1 + q\big(1 + \frac{m}{2(q + 1)} + 1 + 1\big) = \frac{q}{2(q + 1)} m + 3q + 1$.
    - At every other $y$: $|I(y)| \le 2$, numerator $< 1 + 2q$.
    Comparing each numerator against $\operatorname{tr}(R_{\mathrm{in}}) > \frac{m - 1}{2}$: for $m \ge 6(q + 1)^2 + 10$, $\frac{m - 1}{2} > q^2 + 4q + 1$ and $\frac{m - 1}{2} - \big(\frac{q}{2(q + 1)} m + 3q + 1\big) = \frac{m}{2(q + 1)} - \frac{6q + 3}{2} > 0$, proving $\max_y (M^\top p^{\mathrm{in}})_y < 1$ across all $q \ge 2$! $\square$

---

## 6. Exact-Arithmetic Replay and Closure Scorecard

### 6.1. Standalone exact-arithmetic replay

Run from the repository root via WSL Ubuntu:

```bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/carbon8_gate2_master_dnn_beyond_shortcut_free_and_unrestricted_allq/verify_carbon8.py
```

The standalone script [`verify_carbon8.py`](./verify_carbon8.py) uses **only** the Python standard library (`int`, `fractions.Fraction`, `math.gcd`, `math.lcm`, and `ast`/`pathlib`/`sys` for its own AST policy audit). At startup `self_audit()` parses the script's AST and enforces `0` floating-point/complex literals, `0` true-division (`/`) operators, and `0` external package imports. Every PSD/DNN matrix is verified by cleared-integer rank-one factor accumulation and/or exact rational symmetric $L D L^\top$ factorization with full matrix reconstruction `L * diag(D) * L^T == mat`.

The recorded WSL run exited **`0`** with **`0` warnings** under `-W error`, **`0` `__pycache__` artifacts** (`-B`), **`25.75 s`** elapsed wall time, and **`47,148 KiB` (`~46.0 MB`)** peak resident set size:

| Verification Suite | Scope & Exact Rational Checks |
|---|---|
| **Suite 1 (`§2.2–§2.3`)** | Strong, prime, period-1, irregular, nonnormal 2-rail dense-TT inserted-triangle family ($3 \le q \le 6$): certifies $c_P = L_q < 1$ via closed-form pure witness, uniform-dual failure, pairwise bitmask primality, and exact $c_D = 1$ via Theorem 2.2 (+ exact $L D L^\top$); plus `#108 §5.2` two-arm 7-label $\{0,1,3\}$ skip + source extension ($q = 5, 6$). |
| **Suite 2 (`§2.4–§2.5`)** | Theorem 2.4 bilateral arithmetic-ramp kernel $c_k^{(q)}$ across $2 \le q \le 10$, skip-widths $d \in \{2, 3, 4\}$ on irregular nonnormal multi-skip digraphs (up to $312+$ transitive triangles); Theorem 2.5 quotient Laplacian PSD certificate across $2 \le q \le 8, d \in \{2, 3\}$ on imbalanced all-skip + source digraphs where $V_{\mathrm{clean}} = \varnothing$. |
| **Suite 3 (`§3.1–§3.2`)** | Exact entrywise + $L D L^\top$ check of Master Relay Identity `(3.2)` ($2 \le q \le 5$); exact check of cutoff-free horizon-sink $l$-colored level $c_D \ge 1 - (1 - 1/l) b$ ($2 \le q \le 8, l \in \{2, 3\}$). |
| **Suite 4 (`§4.1–§4.3`)** | Exhaustive constructive Theorem 4.1 primal Gate 2 certificates across **all** valid `QFree(q)` extensions on $n = q + 2$ vertices ($2 \le q \le 5$); exact rational Rank-2 DNN = CP Pythagorean rotation & complete bipartite zero-graph verification; exact rational $L D L^\top$ of $5 \times 5$ pentagon matrix $I + \frac{3}{5} A(C_5)$; `76` exact rational dual probes on dense-TT prime controls (`0` violations, exact equality attained). |
| **Suite 5 (`§5.1–§5.3`)** | Exact rational $L D L^\top$ verification of $\mathcal{C}_{\mathrm{out}}$ and $\mathcal{C}_{\mathrm{in}}$ (including secondary $L D L^\top$ of $R_{\mathrm{out}}, R_{\mathrm{in}} \succeq 0$): exact positive equality on $C_{q+1}, I_d$ ($2 \le q \le 6, 1 \le d \le 3$) and $T_2$ ($2 \le q \le 4$), and strict bidirectional separation + primality + uniform-dual failure on $\mathcal{G}_{\mathrm{out}}(q, m)$ and $\mathcal{G}_{\mathrm{in}}(q, m)$ across $q \in \{2, 3, 4\}$. |
| **Aggregate Totals** | `287` digraphs built, `253` Gate 2 primal matrices (`246,449` ordered entries), `93,630` rank-1 Gram columns, `139` exact rational $L D L^\top$ factorizations (`108,733` reconstructed entries), `76` dual probes, `48` Ridge-Leverage PSD evaluations, `12` prime families certified. |

---

### 6.2. Closure scorecard and open frontiers

| Frontier / Question ($\forall q \ge 2$) | Status After Carbon #8 |
|---|---|
| **Short-walk budget `(2.1)` with transitive triples & shortcuts** | **CLOSED under horizon-sinks (`Lemma 2.1`):** $\operatorname{Sym}(RM) \le \Omega - \alpha I$ holds unconditionally whenever open $(s-1)$-balls have horizon-sinks, with spare slack $p_d \ge 1/q$ on non-sinks. |
| **Unified difference-square + rerouting + shortcuts + sources** | **PROVED (`Theorem 2.2` & `Theorem 2.3`):** Exact $c_D \ge 1$ under clean-saddle equality + core horizon-sinks + `#108 §4.1` insertions; strictly separates $c_P = L_q < 1 \le c_D$ on strong prime dense-TT graphs where `#108` A, `#108` B, `#104 II.2`, `#105 (1.11)`, and uniform dual all fail. |
| **Gate 2 with $V_{\mathrm{clean}} = \varnothing$ & unbounded $l = d \to \infty$** | **CLOSED (`Theorems 2.4 & 2.5`):** Bilateral arithmetic-ramp kernel proves $1 \le c_P \le c_D$ on multi-skip graded / doubly-stochastic-spine graphs ($\forall q \ge 2, \forall d \ge 1$); multi-skip quotient Laplacian PSD proves $c_D \ge 1$ on imbalanced multi-skip layered graphs **with sources** even when $c_P < 1$. |
| **Local comparability $l$-coloring bound (`#108 Thm 3`)** | **SHARPENED (`Theorem 3.2`):** Cutoff $(10^4 l)^4$ eliminated under horizon-sinks, giving $c_D \ge 1 - (1 - 1/l) b$ for **all $q \ge 2, l \ge 1$**; proved diagonally sharp for unrerouted $R + u T$. |
| **Hypothetical unrestricted separator ($c_D < 1$?)** | **NARROWED (`Theorems 4.1–4.2`, `Prop 4.3`), UNIVERSAL CASE OPEN:** Universal closure proved for $n \le q + 2$; rank-2 DNN = CP proved with bipartite zero-graph $Z = |A_x||A_y|$; non-CP separators require $n \ge 5, \operatorname{rank}(Y) \ge 3$; `0` violations found. Universal $c_D \ge 1$ for $n \ge q + 3$ remains open. |
| **New parameter-free PSD all-$q$ CH certificates** | **CLOSED (`Theorems 5.2 & 5.3`):** Twin-Gram Ridge-Leverage PSD certificates $\mathcal{C}_{\mathrm{out}}, \mathcal{C}_{\mathrm{in}}$ give exact positive-equality characterizations and strict bidirectional separations for **all $q \ge 2$ (including $q = 2$)** on strong, prime, irregular, nonnormal, dense-TT `QFree(q)` families. |
| **Unrestricted all-$q$ Caccetta–Häggkvist conjecture** | **OPEN.** |
