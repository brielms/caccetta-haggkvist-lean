# Pure-Closure Strike #1 (Gate 1): Higher-Rank Matroid/Harder–Narasimhan Obstructions to the Eulerian Sylvester Kernel

**Verdict: `[OPEN]` for all-$n$ Weighted-Eulerian `CH(4)` ($\nu(G) = 0$ at all ranks $r \ge 3$).**

This strike attacks the generic Sylvester Jacobian $\Phi(P, Q) = PY + XQ : \mathbb{F}^A \times \mathbb{F}^A \to \mathbb{F}^{H_2}$ on Eulerian `QFree(4)` (and `QFree(2)`) digraphs across all four proposed closure fronts:
1. **Asymmetric one-sided specialization** ($X$ generic, $Y = I + \epsilon R$),
2. **Higher-rank projective/matroid transcendence counting** ($r \ge 3$),
3. **Direct induction on $\kappa(B) = 0$** on arbitrary oriented `QFree(q)` graphs, and
4. **Explicit `QFree(4)` structural collapse** of the incidence graph.

All numerical claims, minimal witnesses, exact rational matroid identities, filtered block-inversion checks, and $\kappa(B)$ sweeps are independently verified by [verify_gate1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate1_sylvester_ch4/verify_gate1.py) (100% Python stdlib, `python -B -W error`, exit code `0`, `0` warnings).

---

## Executive Summary of Results

| Result | Status | Scope & Sharpness |
|---|---|---|
| **Theorem 1** (Universal Basis-Flag Lower Bound & Basis-Replacement Lemma) | **`[PROVED]`** | All ranks $r \ge 1$, all overlaps $I \cap S$, all vertex multiplicities on Eulerian `QFree(2)` |
| **Theorem 2** (All-Rank Direction-Closed Kernel Exclusion) | **`[PROVED]`** | All ranks $r \ge 1$ whenever $\mathcal{U} \subseteq \mathcal{C}$, $\mathcal{V} \subseteq \mathcal{D}$, and one side has $\mathcal{D}_{\mathrm{bad}} = \emptyset$ or $\mathcal{C}_{\mathrm{bad}} = \emptyset$ (e.g. $I \cap S = \emptyset$ or $J \cap R = \emptyset$) |
| **Theorem 3** (Unconditional Rank-3 Direction-Closed Exclusion) | **`[PROVED]`** | Rank $r = 3$, $\mathcal{U} \subseteq \mathcal{C}$ & $\mathcal{V} \subseteq \mathcal{D}$, **arbitrary overlaps** $I \cap S, J \cap R$ on Eulerian `QFree(2)` (and sharper on `QFree(3)`/`QFree(4)`) |
| **Theorem 4** (Harder–Narasimhan Matroid Cut Theorem) | **`[PROVED]`** | All ranks $r \ge 1$, $I \cap S = \emptyset$: exact rational matroid-base-polytope cut telescoping yielding simultaneous hyperplane deficit $+$ layer-filtered internal leftover |
| **Theorem 5** (Filtered Direction-Inversion Lemma) | **`[PROVED]`** | All ranks $r \ge 1$: exact $K$-derivation bound on $\operatorname{trdeg}_{K_0} K_0(U_W)$ matching Theorem 4's leftover term via top-to-bottom row-basis selection and Schur-complement block inversion |
| **Theorem 6** (Disjoint-Support Kernel Closure) | **`[PROVED]`** | $I \cap S = J \cap R = \emptyset$, **no direction-closedness needed**: unconditionally kills **all $r = 3$** kernels, plus all $r \ge 4$ kernels with $\min(\dim \operatorname{Fl}(H_\bullet), \dim \operatorname{Fl}(H'_\bullet)) \le r$ or $B \subseteq \mathcal{C}$ or $B' \subseteq \mathcal{D}$ (and $r = 4$ with $e_1, e_2 \in \mathcal{C}$ or $f_1, f_2 \in \mathcal{D}$) |
| **Theorem 7** (Arc-Minimal $\kappa(B) > 0$ Cut-Separation) | **`[PROVED]`** | Arbitrary oriented `QFree(q)`: every arc-minimal violation has zero arcs $(P^+ \cup E) \to (P^- \cup E)$ and must contain a balanced active vertex $v \in P^0 \cap (T \cup S)$ |
| **Obstruction 1** (Asymmetric Order-1 Failure) | **`[OBSTRUCTION]`** | Explicit Eulerian `QFree(2)` ($n = 8, m = 15$, `dims=[1,1,0]`) and `QFree(4)` ($n = 12, m = 19$, `dims=[2,1,0]`) witnesses where $X$ generic, $Y = I + \epsilon R$ fails at order 1 (killed at order 2; $\nu(G) = 0$) |
| **Obstruction 2** (Single-Flag & Unfiltered Inversion Failure) | **`[OBSTRUCTION]`** | $N$ independent flags refutes single-flag counting ($(2r-4)N < (2r-3)N$); collinear points in $\mathcal{U} \setminus \mathcal{C}$ refute unfiltered inversion |
| **Obstruction 3** (Pure `QFree(4)` Bipartite Non-Collapse) | **`[OBSTRUCTION]`** | $C_5[V_1, \dots, V_5]$ is `QFree(4)` and admits arbitrary bipartite $I \subset V_2 \to S \subset V_3$; `QFree(4)` does constrain overlap $I \cap S$ sharply |
| **Residual Gaps A & B** | **`[OPEN]`** | **Gap A**: Flag-dimension deficit $\binom{r}{2} - r$ at $r \ge 4$ when both HN flags have $\dim \operatorname{Fl} > r$ and $B \not\subseteq \mathcal{C}, B' \not\subseteq \mathcal{D}$. **Gap B**: Overlap $O = I \cap S \ne \emptyset$ inside Theorem 4 when $\mathcal{U} \not\subseteq \mathcal{C}$ (closing Gap B at $r=3$ alone closes rank-3 unconditionally!) |

---

## Setup & Notation

Following [the prior Sylvester report](../astra_ch_closure_sylvester/report.md) (`§1`), let $G = (V, A)$ be a finite Eulerian `QFree(2)` (or `QFree(4)`) oriented graph with $n = |V|$, $m = |A|$, out-/in-neighborhoods $O_v, I_v$, and $N = 2(n + m)$ independent indeterminates occupying the diagonal and arc positions of $X$ and $Y$. Over $L = \overline{\mathbb{Q}(X, Y)}$, suppose $Z = U V^\top \ne 0$ is a putative kernel matrix of rank $r \ge 3$ ($U, V \in L^{n \times r}$ of column rank $r$) such that $C = XU$ and $D = Y^\top V$ satisfy $\operatorname{supp}(C V^\top), \operatorname{supp}(U D^\top) \subseteq A$. Write:
- Row supports $I = \operatorname{rowsupp}(U)$, $J = \operatorname{rowsupp}(V)$, $R = \operatorname{rowsupp}(C)$, $S = \operatorname{rowsupp}(D)$, and overlaps $O = I \cap S$, $O' = J \cap R$.
- Projective direction sets $\mathcal{U}, \mathcal{C} \subset \mathbb{P}^{r-1}$ (for nonzero rows of $U, C$) and $\mathcal{V}, \mathcal{D} \subset (\mathbb{P}^{r-1})^*$ (for nonzero rows of $V, D$). Each $h \in (\mathbb{P}^{r-1})^*$ is identified with its annihilating hyperplane $h^\perp \subset \mathbb{F}^r$ (writing $p \in h$ for $p \cdot h = 0$, $H_j := D_j^\perp$ for $j \in S$).
- Class partitions $I_p = \{i \in I : [U_i] = p\}$ ($p \in \mathcal{U}$), $S_h = \{j \in S : [D_j] = h\}$ ($h \in \mathcal{D}$), $S_p = \{j \in S : p \in H_j\}$, and for any subspace $E \subseteq \mathbb{F}^r$, $I_E = \bigcup_{p \in \mathcal{U} \cap E} I_p$.
- Local closure $\operatorname{cl}(X_v) := \operatorname{span}_L(U_{\{v\} \cup O_v}) \subseteq \mathbb{F}^r$, $r_v := \dim \operatorname{cl}(X_v)$, $L_X := \sum_{v \in V} r_v$, $\Delta_X := L_X - |I| - |S|$; dually $\operatorname{cl}(Y_v) := \operatorname{span}_L(V_{\{v\} \cup I_v})$, $r'_v := \dim \operatorname{cl}(Y_v)$, $L_Y := \sum_{v \in V} r'_v$, $\Delta_Y := L_Y - |J| - |R|$.
- Linear matroid $\mathcal{M}(\mathcal{U})$ of rank $r$ on ground set $\mathcal{U}$ (flats = intersections of $\mathcal{U}$ with subspaces of $\mathbb{F}^r$, identified with their linear spans).

By `§1.1` eq. `(2)` of the prior report, for any basis and scale normalization of $(U, C, V, D)$ generating $F = \mathbb{Q}(U, C, V, D) \subseteq L$:
$$\operatorname{trdeg}_{\mathbb{Q}} F \ge L_X + L_Y = |I| + |J| + |R| + |S| + \Delta_X + \Delta_Y. \tag{E2}$$
Note also the faithful symmetry action of $\operatorname{GL}_r(L) \times \mathbb{G}_m(L)$ on factorizations of $\ker \Phi$:
$$(U, C, V, D) \longmapsto (U G,\; C G,\; c\, V G^{-\top},\; c\, D G^{-\top}), \qquad (G, c) \in \operatorname{GL}_r(L) \times L^\times,$$
which preserves $C = XU$, $D = Y^\top V$, all zero pairings $U_i \cdot D_j = 0$, $C_i \cdot V_j = 0$, and the support of $Z = c U V^\top$. Normalizing $r$ linearly independent rows of $U$ to the standard basis $e_1, \dots, e_r$ (using $G \in \operatorname{GL}_r$) fixes $r$ row amplitudes of $U$, and choosing $c \in L^\times$ fixes one nonzero entry of $D$ to $1$ (fixing $1$ row amplitude of $D$), removing $r + 1$ amplitude parameters cleanly.

---

## 1. `[OBSTRUCTION]` Attack 1: Asymmetric Specialization ($X$ Generic, $Y = I + \epsilon R$)

Specializing $X$ to be finite generic (diagonal $I$, independent generic entries on $A$) while expanding $Y = I + \epsilon R$ ($R$ independent generic on $A$) decomposes $\Phi(P, Q) = PY + XQ = 0$ order-by-order in $\epsilon$:
$$\begin{aligned}
\text{Order } 0: &\quad P_0 + X Q_0 = 0 \quad \Longleftrightarrow \quad Q_0 \in K_X := \bigoplus_{j \in V} \ker\big(X[V \setminus I_j,\, I_j]\big), \\
\text{Order } 1: &\quad P_1 + X Q_1 = -P_0 R \quad \Longleftrightarrow \quad \forall j \in V,\; (P_0 R)_{:, j} \in \mathbb{F}^{I_j} + X \mathbb{F}^{I_j}, \\
\text{Order } k: &\quad P_k + X Q_k = -P_{k-1} R.
\end{aligned}$$
Let $\dim_k$ denote the dimension of the projection of order-$k$ solutions onto $Q_0 \in K_X$. Although order 1 eliminates $D_{21}$, Mersenne cores, transitive-tournament lifts, and most random Eulerian digraphs with $\dim_0 > 0$, **order-1 injectivity fails on both Eulerian `QFree(2)` and Eulerian `QFree(4)` digraphs.**

### `[PROVED]` Exact Order-1 Survival Mechanism
If a vertex $v \in I_k$ satisfies $I_v \subseteq I_k$, then $q_k = e_v \in \ker(X[V \setminus I_k, I_k])$ yields an order-0 kernel generator $Q_0 = e_v e_k^\top$ with $P_0 = -X_{:, v} e_k^\top$, whose column $k$ is supported on $\{v\} \cup I_v \subseteq I_k$. Whenever every $j \in O_k$ satisfies $\{v\} \cup I_v \subseteq \operatorname{span}(\mathbb{F}^{I_j} + X \mathbb{F}^{I_j})$ (for instance, when $I_v \subseteq I_j$ and $k \in I_j$ supplies $v$ via $X_{:, k}$, or when another in-neighbor of $j$ supplies $I_v$ modulo $\mathbb{F}^{I_j}$), the order-1 obstruction $(P_0 R)_{:, j}$ vanishes modulo $\mathbb{F}^{I_j} + X \mathbb{F}^{I_j}$ identically for generic $X, R$, forcing $\dim_1 \ge 1$.

### Minimal Verified Witnesses (`Check 1` in `verify_gate1.py`)

1. **Eulerian `QFree(2)` Witness ($n = 8$, $m = 15$, girth $3$, $|H_2| = 39$):**
   $$A = \{(0,1),(0,3),(1,2),(1,6),(1,7),(2,0),(2,5),(3,4),(4,0),(4,1),(5,1),(5,4),(6,2),(6,5),(7,6)\}.$$
   Here $I_7 = \{1\} \subseteq I_6 = \{1, 7\}$ gives $\dim_0 = 1$ on column $k = 6$ ($P_0 e_6 \in \operatorname{span}(e_1, e_7)$). On $O_6 = \{2, 5\}$: $I_2 = \{1, 6\}$ gives $e_1 \in \mathbb{F}^{I_2}$ and $X_{:, 6} \equiv X_{7,6} e_7 \pmod{\mathbb{F}^{I_2}}$; $I_5 = \{2, 6\}$ gives $X_{:, 2} \equiv X_{1,2} e_1 \pmod{\mathbb{F}^{I_5}}$ and $X_{:, 6} \equiv X_{1,6} e_1 + X_{7,6} e_7 \pmod{\mathbb{F}^{I_5}}$. Thus $\mathbf{\operatorname{dims} = [1, 1, 0]}$ (verified over both $\mathbb{F}_{1000003}$ and $\mathbb{F}_{1000033}$); order 2 kills the kernel, and the full Sylvester map has $\nu(G) = 0$.

2. **Eulerian `QFree(4)` Witness ($n = 12$, $m = 19$, girth $5$, $|H_2| = 47$):**
   $$A = \{(0,11),(1,9),(2,7),(3,4),(3,10),(4,1),(4,2),(5,3),(5,4),(6,3),(6,5),(7,0),(7,11),(8,6),(9,11),(10,7),(11,5),(11,6),(11,8)\}.$$
   There are two order-0 generators ($\dim_0 = 2$):
   - Column $k = 11$: $I_0 = \{7\} \subseteq I_{11} = \{0, 7, 9\}$ (killed at order 1 on $j = 8$, where $I_8 = \{11\}$).
   - Column $k = 6$: $I_8 = \{11\} \subseteq I_6 = \{8, 11\}$ ($P_0 e_6 \in \operatorname{span}(e_8, e_{11})$). On $O_6 = \{3, 5\}$: $I_5 = \{6, 11\}$ gives $e_{11} \in \mathbb{F}^{I_5}$ and $X_{:, 6} \equiv X_{8,6} e_8 \pmod{\mathbb{F}^{I_5}}$; $I_3 = \{5, 6\}$ gives $X_{:, 5} \equiv X_{11,5} e_{11} \pmod{\mathbb{F}^{I_3}}$ and $X_{:, 6} \equiv X_{8,6} e_8 + X_{11,6} e_{11} \pmod{\mathbb{F}^{I_3}}$.
   Thus $\mathbf{\operatorname{dims} = [2, 1, 0]}$ (verified over both $\mathbb{F}_{1000003}$ and $\mathbb{F}_{1000033}$); order 2 kills the surviving direction, and $\nu(G) = 0$.

---

## 2. `[PROVED]` Higher-Rank Basis-Flag & Direction-Closed Kernel Exclusions

Before introducing the Harder–Narasimhan matroid machinery, we record a sharp, elementary lower bound on $\Delta_X$ that holds at **every rank $r \ge 1$** with **arbitrary overlaps $I \cap S$** and **arbitrary multiplicities**, and already resolves the entire direction-closed regime ($\mathcal{U} \subseteq \mathcal{C}, \mathcal{V} \subseteq \mathcal{D}$).

### `[PROVED]` Theorem 1 (Universal Basis-Flag Lower Bound & Basis-Replacement Lemma)
*Let $G$ be an Eulerian `QFree(2)` digraph with a rank-$r$ kernel $Z = U V^\top$. Fix any complete flag $0 = F_0 \subset F_1 \subset \dots \subset F_r = \mathbb{F}^r$ of flats of $\mathcal{M}(\mathcal{U})$, and partition $I = \bigsqcup_{t=1}^r A_t$ by $A_t := \{i \in I : U_i \in F_t \setminus F_{t-1}\}$. For each $t = 1, \dots, r$, pick*
$$p_t^* \in \arg\min_{p \in \mathcal{U} \cap (F_t \setminus F_{t-1})} \big|(S \setminus A_t) \setminus S_p\big|.$$
*Then $B := \{p_1^*, \dots, p_r^*\} \subseteq \mathcal{U}$ is a linear basis of $\mathbb{F}^r$, and*
$$\Delta_X \;\ge\; \sum_{j \in S \setminus I} \big(r - 1 - |B \cap H_j|\big) \;+\; \sum_{t=1}^r \sum_{j \in S \cap A_t} \Big(r - 2 - \big|(B \setminus \{p_t^*\}) \cap H_j\big|\Big). \tag{1}$$
*Moreover, every summand on the right-hand side of `(1)` is nonnegative.*

**Proof.**
1. *Rank decomposition via $A_1, \dots, A_r$:* For every vertex $v \in V$, pick for each $t \in \{1, \dots, r\}$ with $v \in \partial^- A_t$ a witness out-neighbor $u_t \in O_v \cap A_t$ (so $U_{u_t} \in F_t \setminus F_{t-1}$).
   - If $v \notin I$, the vectors $\{U_{u_t} : v \in \partial^- A_t\}$ lie in distinct flag strata $F_t \setminus F_{t-1}$, hence are linearly independent by echelon form, giving $r_v \ge |\{t : v \in \partial^- A_t\}|$.
   - If $v \in I$, say $v \in A_s$, then $v \notin \partial^- A_s$ by definition of $\partial^- A_s$. Hence $\{U_v\} \cup \{U_{u_t} : v \in \partial^- A_t\}$ again consists of vectors in distinct flag strata $F_t \setminus F_{t-1}$ and is linearly independent, giving $r_v \ge 1 + |\{t : v \in \partial^- A_t\}|$.
   Summing over all $v \in V$ yields
   $$L_X = \sum_{v \in V} r_v \ge |I| + \sum_{t=1}^r |\partial^- A_t|.$$

2. *Eulerian averaging cut on each stratum $A_t$:* Since $G$ is Eulerian and every $i \in I_p \subseteq A_t$ sends an arc to every $j \in (S \setminus A_t) \setminus S_p$ (as $U_i \cdot D_j \ne 0$ and $i \ne j$),
   $$|A_t|\,|\partial^- A_t| \ge e(\bar{A}_t, A_t) = e(A_t, \bar{A}_t) \ge e(A_t, S \setminus A_t) \ge \sum_{p \in \mathcal{U} \cap (F_t \setminus F_{t-1})} |I_p|\,\big|(S \setminus A_t) \setminus S_p\big|.$$
   Dividing by $|A_t| = \sum_{p \in \mathcal{U} \cap (F_t \setminus F_{t-1})} |I_p| > 0$, the weighted average is at least its minimum:
   $$|\partial^- A_t| \ge \big|(S \setminus A_t) \setminus S_{p_t^*}\big| = \sum_{j \in S \setminus A_t} \mathbf{1}[p_t^* \notin H_j].$$

3. *Summation and Basis-Replacement Lemma:* Summing over $t = 1, \dots, r$ and subtracting $|S|$:
   - Each $j \in S \setminus I$ belongs to $S \setminus A_t$ for all $r$ indices $t$, contributing $\sum_{t=1}^r \mathbf{1}[p_t^* \notin H_j] - 1 = r - 1 - |B \cap H_j| \ge 0$ (since $B$ is a basis and $\dim H_j = r - 1$).
   - Each $j \in S \cap A_s$ belongs to $S \setminus A_t$ for the $r - 1$ indices $t \ne s$, contributing $\sum_{t \ne s} \mathbf{1}[p_t^* \notin H_j] - 1 = r - 2 - |(B \setminus \{p_s^*\}) \cap H_j|$.
   To see nonnegativity, observe that $\tilde{B}(j) := (B \setminus \{p_s^*\}) \cup \{U_j\}$ contains one vector in each stratum $F_t \setminus F_{t-1}$, hence is a **linear basis** of $\mathbb{F}^r$. Because $U_j \cdot D_j = 0$ (zero diagonal of $UD^\top$), we have $U_j \in H_j$. A hyperplane $H_j$ can contain at most $r - 1$ elements of the basis $\tilde{B}(j)$, so $|(B \setminus \{p_s^*\}) \cap H_j| \le r - 2$. $\square$

> **Note (`Obstruction 2` — Why averaging cuts are necessary):** On $N$ independent flags $(p_i, h_i)$ in $\mathbb{P}^{r-1}$ ($p_i \in h_i$, no other incidences), the projective variety of configurations has dimension $(2r - 3)N - (r^2 - 1)$. Naive single-flag counting gives only $2(r - 2)N < (2r - 3)N$ (failing by $-N$), whereas Theorem 1 gives $\Delta_X + \Delta_Y \ge 2((r - 1)N - r) = (2r - 2)N - 2r$, beating the projective dimension by $+N + (r^2 - 2r - 1) > 0$ (`Check 3` in `verify_gate1.py`).

### `[PROVED]` Theorem 2 (All-Rank Direction-Closed Kernel Exclusion)
*Let $G$ be an Eulerian `QFree(2)` digraph. For a complete flag $F_\bullet$ and basis $B = \{p_1^*, \dots, p_r^*\}$ as in Theorem 1, define the set of bad dual directions*
$$\mathcal{D}_{\mathrm{bad}} := \big\{h \in \mathcal{D} : \forall j \in S_h,\; j \in S \cap A_t \text{ for some } t \text{ with } p_t^* \notin h\big\},$$
*and define $\mathcal{C}_{\mathrm{bad}}$ symmetrically on the dual side. If $\mathcal{U} \subseteq \mathcal{C}$, $\mathcal{V} \subseteq \mathcal{D}$, and **at least one** of $\mathcal{D}_{\mathrm{bad}} = \emptyset$ or $\mathcal{C}_{\mathrm{bad}} = \emptyset$ holds (in particular whenever $I \cap S = \emptyset$ **or** $J \cap R = \emptyset$), then **no nonzero kernel of any rank $r \ge 1$ exists**.*

**Proof.** By primal-dual symmetry, assume $\mathcal{D}_{\mathrm{bad}} = \emptyset$ for a primal complete flag $F_\bullet$ with basis $B = \{p_1^*, \dots, p_r^*\} \subseteq \mathcal{U}$, and choose any dual complete flag $F'_\bullet$ of $\mathcal{M}(\mathcal{V})$ with adapted basis $B' = \{q_1^*, \dots, q_r^*\} \subseteq \mathcal{V}$ from Theorem 1 (allowing **arbitrary** dual overlap $J \cap R$).

1. *Primal deficit:* For every $h \in \mathcal{D}$, since $h \notin \mathcal{D}_{\mathrm{bad}}$, some $j \in S_h$ either lies in $S \setminus I$ (contributing $r - 1 - |B \cap h|$ to `(1)`) or lies in $S \cap A_t$ with $p_t^* \in h$, in which case $|B \cap h| = 1 + |(B \setminus \{p_t^*\}) \cap h|$ so $j$ still contributes $r - 2 - |(B \setminus \{p_t^*\}) \cap h| = r - 1 - |B \cap h|$. Since all other summands in `(1)` are $\ge 0$,
   $$\Delta_X \ge \sum_{h \in \mathcal{D}} \big(r - 1 - |B \cap h|\big).$$

2. *Four-step field tower:* Use $\operatorname{GL}_r(L) \times \mathbb{G}_m(L)$ to normalize $B = \{e_1, \dots, e_r\} \subset \mathbb{Q}^r$ (fixing $r$ row amplitudes of $U$) and set one nonzero coordinate of $D$ to $1$ (fixing $1$ row amplitude of $D$). Build $F_1 \subseteq F_2 \subseteq F_3 \subseteq F_4 = F$:
   - **$F_1 := \mathbb{Q}(D)$:** Each $h \in \mathcal{D}$ vanishes on $B \cap h \subset \mathbb{Q}^r$, so $\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(h) \le r - 1 - |B \cap h|$. Adding $|S| - 1$ amplitudes of $D$ yields
     $$\operatorname{trdeg}_{\mathbb{Q}} F_1 \le (|S| - 1) + \sum_{h \in \mathcal{D}} (r - 1 - |B \cap h|) \le |S| - 1 + \Delta_X.$$
   - **$F_2 := F_1(V)$:** Because $\mathcal{V} \subseteq \mathcal{D}$, every direction of $V$ already lies in $F_1$. Thus $V$ adds at most $|J|$ amplitudes:
     $$\operatorname{trdeg}_{F_1} F_2 \le |J|.$$
     Crucially, **all of $V$ (including $B'$ and every $V_i$ for $i \in J \cap R$) now lies in $F_2$.**
   - **$F_3 := F_2(C)$:** Pick one representative $i_p \in R_p$ for each $p \in \mathcal{C}$.
     - If $i_p \in R \setminus J$, then $p$ vanishes on $B' \cap p \subset F_2$, so $\operatorname{trdeg}_{F_2} F_2(p) \le r - 1 - |B' \cap p|$.
     - If $i_p \in R \cap A'_t$, then $p = [C_{i_p}]$ vanishes on $(B' \setminus \{q_t^*\}) \cap p$ **and** on $V_{i_p}$ (since $C_{i_p} \cdot V_{i_p} = 0$). By the dual Basis-Replacement Lemma, $\tilde{B}'(i_p) = (B' \setminus \{q_t^*\}) \cup \{V_{i_p}\} \subset F_2$ is a linear basis of $(\mathbb{F}^r)^*$, so $p$ vanishes on $1 + |(B' \setminus \{q_t^*\}) \cap p|$ linearly independent covectors in $F_2$. Hence $\operatorname{trdeg}_{F_2} F_2(p) \le (r - 1) - (1 + |(B' \setminus \{q_t^*\}) \cap p|) = r - 2 - |(B' \setminus \{q_t^*\}) \cap p|$.
     In both cases, $\operatorname{trdeg}_{F_2} F_2(p)$ is bounded by $i_p$'s exact summand in the dual Theorem 1 bound `(1)`. Adding $|R|$ amplitudes yields
     $$\operatorname{trdeg}_{F_2} F_3 \le |R| + \Delta_Y.$$
   - **$F_4 := F_3(U)$:** Because $\mathcal{U} \subseteq \mathcal{C}$, every direction of $U$ already lies in $F_3$, and $r$ amplitudes of $U$ are normalized to $1$:
     $$\operatorname{trdeg}_{F_3} F_4 \le |I| - r.$$

Summing all four steps gives
$$\operatorname{trdeg}_{\mathbb{Q}} F \le |I| + |J| + |R| + |S| - (r + 1) + \Delta_X + \Delta_Y = L_X + L_Y - (r + 1) < L_X + L_Y,$$
contradicting `(E2)`. $\square$

### `[PROVED]` Theorem 3 (Unconditional Rank-3 Direction-Closed Exclusion, All Overlaps)
*Let $G$ be an Eulerian `QFree(2)` digraph. If a rank-3 kernel $Z = U V^\top$ satisfies $\mathcal{U} \subseteq \mathcal{C}$ and $\mathcal{V} \subseteq \mathcal{D}$, then $Z = 0$ — with **no restriction whatsoever** on the overlaps $I \cap S$ and $J \cap R$.*

**Proof.** Let $\mathcal{P}_O := \{([U_j], H_j) : j \in I \cap S\}$ and $\mathcal{Q}_O := \{q : (q, h) \in \mathcal{P}_O\} \subset \mathbb{P}^2$. Every $(q, h) \in \mathcal{P}_O$ satisfies $q \in h$. By `QFree(2)`, no two pairs $(q_1, h_1), (q_2, h_2) \in \mathcal{P}_O$ can satisfy both $q_1 \notin h_2$ and $q_2 \notin h_1$ (else $O_{q_1, h_1}$ and $O_{q_2, h_2}$ would form a digon).

- **Case A ($\dim \operatorname{span}(\mathcal{Q}_O) \le 2$, i.e. $\mathcal{Q}_O$ lies on one line $\ell$):** Suppose two distinct points $q_1, q_2 \in \ell$ appeared in $\mathcal{P}_O$ with lines $h_1 \ne \ell$ and $h_2 \ne \ell$. Since $h_1 \cap \ell = \{q_1\}$ and $h_2 \cap \ell = \{q_2\}$, we have $q_2 \notin h_1$ and $q_1 \notin h_2$, creating a digon — contradiction. Thus at most one point $q^* \in \ell$ has lines $h \ne \ell$ in $\mathcal{P}_O$. Choosing the complete flag $F_1 = \operatorname{span}(q^*)$, $F_2 = \ell$, $F_3 = \mathbb{F}^3$:
  - Every $j \in O$ at $q^*$ lies in $A_1$, and $p_1^* = q^* \in H_j$.
  - Every $j \in O$ at $q \in \ell \setminus \{q^*\}$ lies in $A_2$ with $H_j = \ell$, and $p_2^* \in \ell = H_j$.
  - $O \cap A_3 = \emptyset$.
  Hence $\mathcal{D}_{\mathrm{bad}} = \emptyset$, and Theorem 2 yields a contradiction.

- **Case B ($\dim \operatorname{span}(\mathcal{Q}_O) = 3$, i.e. $\mathcal{Q}_O$ contains three non-collinear points $q_1, q_2, q_3$):**
  If two of $h_1, h_2, h_3$ coincided, say $h_1 = h_2 = \overline{q_1 q_2}$, then $q_3 \notin h_1, h_2$ would force $q_1, q_2 \in h_3$, so $h_3 = \overline{q_1 q_2} \ni q_3$, contradicting non-collinearity. Thus $h_1, h_2, h_3$ are distinct. Pairwise `QFree(2)` forces each $h_a$ to be one of the two triangle sides through $q_a$, so up to relabeling:
  $$h_1 = \overline{q_1 q_2}, \qquad h_2 = \overline{q_2 q_3}, \qquad h_3 = \overline{q_3 q_1}.$$
  Since $q_3 \notin h_1$, $q_1 \notin h_2$, $q_2 \notin h_3$, this forces a **directed 3-cycle** $O_{q_3, h_3} \to O_{q_1, h_1} \to O_{q_2, h_2} \to O_{q_3, h_3}$ — so **Case B is already impossible on `QFree(3)` and `QFree(4)`**.
  Even on `QFree(2)`, no fourth pair $(q_4, h_4) \in \mathcal{P}_O$ can exist:
  - If $q_4 = q_1$ with $h_4 \ne h_1$, then $q_1 \notin h_2$ forces $q_2 \in h_4$, giving $h_4 = \overline{q_1 q_2} = h_1$, contradiction.
  - If $q_4 \notin \{q_1, q_2, q_3\}$, then $q_4$ lies on at most one triangle side, so it misses at least two of $h_1, h_2, h_3$ (say $h_1, h_2$), forcing $q_1, q_2 \in h_4$, hence $h_4 = \overline{q_1 q_2} = h_1 \ni q_4$, contradiction.
  Thus $\mathcal{P}_O = \{(q_1, h_1), (q_2, h_2), (q_3, h_3)\}$ (`Check 2` in `verify_gate1.py`). Choose the complete flag $F_1 = \operatorname{span}(q_1)$, $F_2 = \overline{q_1 q_2}$, $F_3 = \mathbb{F}^3$. Then $p_1^* = q_1 \in h_1$, so $\mathcal{D}_{\mathrm{bad}} \subseteq \{h_2, h_3\}$ has size $|\mathcal{D}_{\mathrm{bad}}| \le 2$. For each $h \in \mathcal{D}_{\mathrm{bad}}$, its Theorem 1 summand $3 - 2 - |(B \setminus \{p_t^*\}) \cap h| = 1 - |B \cap h|$ (since $p_t^* \notin h$) falls short of $2 - |B \cap h|$ by exactly $1$. Repeating the 4-step tower of Theorem 2 therefore yields
  $$\operatorname{trdeg}_{\mathbb{Q}} F \le L_X + L_Y - (r + 1) + |\mathcal{D}_{\mathrm{bad}}| \le L_X + L_Y - 4 + 2 = L_X + L_Y - 2 < L_X + L_Y,$$
  contradicting `(E2)`. $\square$

---

## 3. `[PROVED]` Beyond Direction-Closedness: Harder–Narasimhan Cuts & Filtered Direction-Inversion

When $\mathcal{U} \not\subseteq \mathcal{C}$ or $\mathcal{V} \not\subseteq \mathcal{D}$, naive unfiltered inversion of $C = X U$ on $W = \bigcup_{q \in \mathcal{U} \setminus (\mathcal{C} \cup B)} I_q$ fails on collinear configurations (`Obstruction 2`): if many points of $\mathcal{U} \setminus \mathcal{C}$ lie on a single line $\ell$ and have $\dim \operatorname{cl}(X_v) = 3$, unfiltered inversion subtracts $r_v - 1 = 2$ per point even though points on $\ell$ have only $1$ projective coordinate. We solve this completely in the disjoint-support regime by pairing a **Harder–Narasimhan matroid cut theorem** (Theorem 4) with a **Filtered Direction-Inversion Lemma** (Theorem 5).

### `[PROVED]` Theorem 4 (Harder–Narasimhan Matroid Cut Theorem, All Ranks $r \ge 1$)
*Assume $I \cap S = \emptyset$. Define the probability measure $\mu(p) := |I_p|/|I| > 0$ on $\mathcal{U}$. Let $0 = H_0 \subset H_1 \subset \dots \subset H_s = \mathbb{F}^r$ be the canonical **Harder–Narasimhan (maximum-slope) flag** of $(\mathcal{M}(\mathcal{U}), \mu)$, defined inductively by letting $H_k \supsetneq H_{k-1}$ be the unique maximum-dimension flat attaining*
$$\rho_k := \max_{\substack{F \text{ flat of } \mathcal{M}(\mathcal{U}) \\ H_{k-1} \subsetneq F}} \frac{\mu(F \setminus H_{k-1})}{\dim F - \dim H_{k-1}}.$$
*Partition $I = \bigsqcup_{m=1}^s I^{(m)}$ by $I^{(m)} := \{v \in I : U_v \in H_m \setminus H_{m-1}\}$. Then there exists a single linear basis $B \subseteq \mathcal{U}$ adapted to $H_\bullet$ (i.e. $H_m = \operatorname{span}(B \cap H_m)$ for all $m = 1, \dots, s$) such that*
$$\Delta_X \;\ge\; \sum_{h \in \mathcal{D}} \big(r - 1 - |B \cap h|\big) \;+\; \sum_{m=1}^s \sum_{v \in I^{(m)}} \Big(\dim\big(\operatorname{cl}(X_v) \cap H_m\big) - 1\Big). \tag{2}$$

**Proof.**
1. *Uniqueness, strict slopes, and the base-polytope point $\nu$:* For any two flats $F, G \supsetneq H_{k-1}$, submodularity of $\dim$ ($\dim(F \vee G) + \dim(F \cap G) \le \dim F + \dim G$) and supermodularity of $\mu(\cdot \setminus H_{k-1})$ imply that if both $F$ and $G$ attain $\rho_k$, so does $F \vee G$. Hence the maximum-dimension maximizer $H_k$ is unique, and strict maximality at step $k$ forces $\rho_1 > \rho_2 > \dots > \rho_s > 0$.
   Define $\nu(p) := \mu(p)/\rho_m > 0$ for $p \in H_m \setminus H_{m-1}$. By construction, $\sum_{p \in H_m \setminus H_{m-1}} \nu(p) = \dim H_m - \dim H_{m-1}$, so $\sum_{p \in H_m} \nu(p) = \dim H_m$ for all $m$ (and $\sum_{p \in \mathcal{U}} \nu(p) = r$). For any flat $F$ of $\mathcal{M}(\mathcal{U})$ and each $m \in \{1, \dots, s\}$, let $F_m := (F \cap H_m) \vee H_{m-1}$. Then
   $$\dim F_m - \dim H_{m-1} = \dim\big((F \cap H_m) + H_{m-1}\big) - \dim H_{m-1} = \dim(F \cap H_m) - \dim(F \cap H_{m-1}),$$
   so by maximality of $\rho_m$,
   $$\frac{\mu\big(F \cap (H_m \setminus H_{m-1})\big)}{\rho_m} \le \frac{\mu(F_m \setminus H_{m-1})}{\rho_m} \le \dim(F \cap H_m) - \dim(F \cap H_{m-1}).$$
   Summing from $m = m_0 + 1$ to $s$ (for any $m_0 \in \{0, 1, \dots, s\}$) telescopes to
   $$\sum_{p \in F \setminus H_{m_0}} \nu(p) \;\le\; \dim F - \dim(F \cap H_{m_0}). \tag{3}$$
   In particular ($m_0 = 0$), $\nu$ lies in the face $\{x \in \mathcal{B}(\mathcal{M}(\mathcal{U})) : \sum_{p \in H_m} x_p = \dim H_m\;\forall m\}$ of the matroid base polytope $\mathcal{B}(\mathcal{M}(\mathcal{U}))$.

2. *Weighted Eulerian cut telescoping:* For $k = 1, \dots, s$, set $W_k := \mathcal{U} \setminus H_{k-1}$, $B_k := \bigcup_{p \in W_k} I_p = I \setminus I_{H_{k-1}}$, and
   $$c_k := \mu(W_k)\left(\frac{1}{\rho_k} - \frac{1}{\rho_{k-1}}\right) > 0 \qquad (\rho_0^{-1} := 0).$$
   For each $k$, since $I \cap S = \emptyset$ and every $v \in \bar{B}_k$ has $O_v \cap B_k \subseteq B_k \cap I_{\operatorname{cl}(X_v)}$, Eulerianity gives
   $$\sum_{v \in \bar{B}_k} \frac{|B_k \cap I_{\operatorname{cl}(X_v)}|}{|B_k|} \;\ge\; \frac{e(\bar{B}_k, B_k)}{|B_k|} \;=\; \frac{e(B_k, \bar{B}_k)}{|B_k|} \;\ge\; \sum_{j \in S} \frac{|B_k \setminus I_{H_j}|}{|B_k|}.$$
   Multiply by $c_k > 0$ and sum over $k = 1, \dots, s$. By summation by parts, for any $f : \mathcal{U} \to \mathbb{R}$ and any $m_0 \in \{0, \dots, s\}$,
   $$\sum_{k = m_0 + 1}^s \frac{c_k}{\mu(W_k)} \sum_{p \in W_k} f(p) = \sum_{m = m_0 + 1}^s \left(\frac{1}{\rho_m} - \frac{1}{\rho_{m_0}}\right) \sum_{p \in H_m \setminus H_{m-1}} f(p).$$
   Applying this identity term-by-term:
   - *Exterior vertex $v \in V \setminus I$ with $F = \operatorname{cl}(X_v)$ ($m_0 = 0$):* $v \in \bar{B}_k$ for all $k = 1, \dots, s$, so its LHS coefficient is $\sum_{p \in F} \nu(p) \le \dim F = r_v$ by `(3)`.
   - *Internal vertex $v \in I^{(m_0)}$ with $F = \operatorname{cl}(X_v)$ ($m_0 \ge 1$):* $v \in \bar{B}_k$ iff $k \ge m_0 + 1$, so its LHS coefficient is
     $$\sum_{m = m_0 + 1}^s \left(\frac{1}{\rho_m} - \frac{1}{\rho_{m_0}}\right) \mu\big(F \cap (H_m \setminus H_{m-1})\big) \le \sum_{p \in F \setminus H_{m_0}} \nu(p) \le \dim F - \dim(F \cap H_{m_0})$$
     by `(3)`. Writing $r_v = 1 + (r_v - \dim(F \cap H_{m_0})) + (\dim(F \cap H_{m_0}) - 1)$, this leaves at least $\dim(\operatorname{cl}(X_v) \cap H_{m_0}) - 1 \ge 0$ unused on every $v \in I^{(m_0)}$.
   - *RHS vertex $j \in S$ ($m_0 = 0$):* Its RHS coefficient is $\sum_{p \notin H_j} \nu(p) = r - \sum_{p \in H_j} \nu(p) = 1 + \big(r - 1 - \sum_{p \in H_j} \nu(p)\big)$, with $r - 1 - \sum_{p \in H_j} \nu(p) \ge 0$ by `(3)` since $\dim H_j = r - 1$.

   Subtracting $|I| + |S|$ and dropping duplicate hyperplanes in $S$ to distinct $h \in \mathcal{D}$ gives
   $$\Delta_X - \sum_{m=1}^s \sum_{v \in I^{(m)}} \Big(\dim\big(\operatorname{cl}(X_v) \cap H_m\big) - 1\Big) \;\ge\; \sum_{h \in \mathcal{D}} \left(r - 1 - \sum_{p \in h} \nu(p)\right).$$

3. *Base-polytope extreme point:* The face $\{x \in \mathcal{B}(\mathcal{M}(\mathcal{U})) : \sum_{p \in H_m} x_p = \dim H_m\;\forall m\}$ is the direct product of the base polytopes of the matroid minor contractions $\mathcal{M}(H_m) / H_{m-1}$, whose extreme points are precisely the indicator vectors $\mathbf{1}_B$ of bases $B \subseteq \mathcal{U}$ adapted to $H_\bullet$. Expressing $\nu = \sum_B \lambda_B \mathbf{1}_B$ as a convex combination, some single adapted basis $B$ attains at least the RHS value at $\nu$, proving `(2)`. $\square$

*(Verified in exact rational arithmetic on 60/60 linear matroids across $r \in \{3, 4\}$ in `Check 3` of `verify_gate1.py`.)*

### `[PROVED]` Theorem 5 (Filtered Direction-Inversion Lemma, All Ranks $r \ge 1$)
*Let $0 = H_0 \subset H_1 \subset \dots \subset H_s = \mathbb{F}^r$ be any flag of subspaces, let $F_0 \subseteq \mathcal{U}$ be any subset of directions partitioned by $F_0^{(m)} := F_0 \cap (H_m \setminus H_{m-1})$, and set $W^{(m)} := \bigcup_{q \in F_0^{(m)}} I_q$, $W := \bigsqcup_{m=1}^s W^{(m)}$. Let $K_0 \subseteq L$ be any subfield containing $C_W$, $U_{I \setminus W}$, and a basis of every subspace $H_1, \dots, H_s$. Then*
$$\operatorname{trdeg}_{K_0} K_0(U_W) \;\le\; |W| + \sum_{m=1}^s \sum_{v \in I^{(m)}} \Big(\dim\big(\operatorname{cl}(X_v) \cap H_m\big) - 1\Big). \tag{4}$$

**Proof.**
1. *Factoring out amplitudes and top-to-bottom row-basis selection:* For each $q \in F_0$, pick one representative row $i_q \in I_q$ and set $\tilde{P}_q := U_{i_q}$. Write $U_W = \tilde{A} \tilde{P}$ where $\tilde{P} \in L^{|F_0| \times r}$ has rows $\tilde{P}_q$ ($q \in F_0$) and $\tilde{A} \in L^{|W| \times |F_0|}$ is block-diagonal with one entry $1$ per block (at $(i_q, q)$) and $|W| - |F_0|$ amplitude ratios $\{\tilde{a}_i\} \subset L^\times$. Let $K := K_0(\{\tilde{a}_i\})$, so $\operatorname{trdeg}_{K_0} K \le |W| - |F_0|$.

   Set $M := X[W, W] \tilde{A} \in L^{|W| \times |F_0|}$. For every $m \in \{1, \dots, s\}$, $\tilde{A}[W^{(< m)}, F_0^{(\ge m)}] = 0$, so the bottom-right block is $M[W^{(\ge m)}, F_0^{(\ge m)}] = X[W^{(\ge m)}, W^{(\ge m)}]\,\tilde{A}[W^{(\ge m)}, F_0^{(\ge m)}]$. Since $X[W^{(\ge m)}, W^{(\ge m)}]$ is invertible (its diagonal monomial $\prod_{i \in W^{(\ge m)}} X_{ii}$ is unique) and $\tilde{A}[W^{(\ge m)}, F_0^{(\ge m)}]$ has full column rank $|F_0^{(\ge m)}|$, the block $M[W^{(\ge m)}, F_0^{(\ge m)}]$ has full column rank $|F_0^{(\ge m)}|$.

   Working top-to-bottom from $m = s$ down to $m = 1$: given $W_0^{(> m)} \subseteq W^{(> m)}$ of size $|F_0^{(> m)}|$ with $M[W_0^{(> m)}, F_0^{(> m)}]$ invertible, those rows remain linearly independent on columns $F_0^{(\ge m)}$, so we extend $W_0^{(> m)}$ by $W_0^{(m)} \subseteq W^{(\ge m)} \setminus W_0^{(> m)}$ of size $|F_0^{(m)}|$ such that $M[W_0^{(\ge m)}, F_0^{(\ge m)}]$ is invertible. Putting $W_0 := \bigsqcup_{m=1}^s W_0^{(m)}$ and $M_0 := M[W_0, F_0]$, every bottom-right block $M_0[W_0^{(\ge m)}, F_0^{(\ge m)}]$ is invertible, and **every $i \in W_0^{(m)}$ lies in $W^{(\ge m)}$, so its true flag layer $m(i)$ satisfies $m(i) \ge m$, hence $H_m \subseteq H_{m(i)}$.**

2. *Filtered Block-Inversion Lemma:* For any subspaces $C_i \subseteq L^r$ ($i \in W_0$), consider
   $$\mathcal{S} := \Big\{Y \in L^{|F_0| \times r} : Y^{(m)} \subseteq H_m\;\forall m,\quad (M_0 Y)_i \in C_i\;\forall i \in W_0\Big\}.$$
   We prove $\dim_L \mathcal{S} \le \sum_{m=1}^s \sum_{i \in W_0^{(m)}} \dim_L(C_i \cap H_m)$ by induction on $s$:
   - *Base $s = 1$:* $H_1 = L^r$ and $M_0$ is invertible, so $Y \mapsto M_0 Y$ embeds $\mathcal{S}$ into $\prod_{i \in W_0} C_i$, of dimension $\sum_{i \in W_0} \dim C_i$.
   - *Inductive step $s \ge 2$:* Partition $M_0 = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ and $M_0^{-1} = \begin{pmatrix} P & Q \\ R & S \end{pmatrix}$ into $(W_0^{(< s)}, W_0^{(s)})$ and $(F_0^{(< s)}, F_0^{(s)})$. Both $M_0$ and $D = M_0[W_0^{(s)}, F_0^{(s)}]$ are invertible, so the Schur complement $\widetilde{M} := A - B D^{-1} C = P^{-1}$ is invertible (and for every $m < s$, $\widetilde{M}[W_0^{(m..s-1)}, F_0^{(m..s-1)}]$ is the Schur complement of $D$ inside the invertible block $M_0[W_0^{(\ge m)}, F_0^{(\ge m)}]$, hence is also invertible).

     Consider the linear projection $\pi : \mathcal{S} \to \prod_{i \in W_0^{(s)}} C_i$ given by $\pi(Y) = (M_0 Y)^{(s)}$. Clearly $\dim \operatorname{im}(\pi) \le \sum_{i \in W_0^{(s)}} \dim C_i = \sum_{i \in W_0^{(s)}} \dim(C_i \cap H_s)$. For $Y \in \ker(\pi)$, let $Z := M_0 Y$, so $Z^{(s)} = 0$ and $Y^{(< s)} = P Z^{(< s)} + Q \cdot 0 = P Z^{(< s)}$. Since $Y^{(< s)} \subseteq H_{s-1}$ and $P$ is invertible, $Z^{(< s)} = P^{-1} Y^{(< s)} = \widetilde{M} Y^{(< s)} \subseteq H_{s-1}$, meaning $Z_i \in C_i \cap H_{s-1}$ for all $i \in W_0^{(< s)}$. Moreover $Y^{(s)} = -D^{-1} C Y^{(< s)}$ is uniquely determined by $Y^{(< s)}$. Thus $Y \mapsto Y^{(< s)}$ injects $\ker(\pi)$ into the $(s-1)$-layer problem inside $H_{s-1}$ with matrix $\widetilde{M}$ and subspaces $C'_i := C_i \cap H_{s-1}$. By induction,
     $$\dim \ker(\pi) \le \sum_{m=1}^{s-1} \sum_{i \in W_0^{(m)}} \dim\big((C_i \cap H_{s-1}) \cap H_m\big) = \sum_{m=1}^{s-1} \sum_{i \in W_0^{(m)}} \dim(C_i \cap H_m),$$
     and rank-nullity finishes the lemma.

3. *Application to $K$-derivations:* Because $\operatorname{char}(L) = 0$, $\operatorname{trdeg}_K K(\tilde{P}) = \dim_L \{\partial(\tilde{P}) : \partial \in \operatorname{Der}_K(L)\}$. For any $\partial \in \operatorname{Der}_K(L)$:
   - Since bases of $H_1, \dots, H_s$ lie in $K$, $\tilde{P}^{(m)} \subseteq H_m$ implies $\partial(\tilde{P})^{(m)} \subseteq H_m$.
   - Differentiating $C_{W_0} = M_0 \tilde{P} + X[W_0, I \setminus W] U_{I \setminus W}$ (with $C_{W_0}, \tilde{A}, U_{I \setminus W} \in K$) yields
     $$M_0\,\partial(\tilde{P}) = -\partial(X[W_0, I])\,U_I,$$
     whose $i$-th row is $-\sum_{w \in \{i\} \cup O_i} \partial(X_{iw}) U_w \in \operatorname{span}_L(U_{\{i\} \cup O_i}) = \operatorname{cl}(X_i)$.
   Applying the Filtered Block-Inversion Lemma with $C_i = \operatorname{cl}(X_i)$ gives
   $$\operatorname{trdeg}_K K(\tilde{P}) \le \sum_{m=1}^s \sum_{i \in W_0^{(m)}} \dim\big(\operatorname{cl}(X_i) \cap H_m\big).$$
   Adding $\operatorname{trdeg}_{K_0} K \le |W| - |F_0| = |W| - \sum_{m=1}^s |W_0^{(m)}|$, using $H_m \subseteq H_{m(i)}$ for every $i \in W_0^{(m)}$, and noting that the vertices $W_0 \subseteq I$ are distinct with every summand $\dim(\operatorname{cl}(X_v) \cap H_{m(v)}) - 1 \ge 0$ (since $0 \ne U_v \in \operatorname{cl}(X_v) \cap H_{m(v)}$), we obtain `(4)`. $\square$

*(Verified on 200/200 deterministic trials across $r \in \{3, 4, 5\}$, tight on 27/200, in `Check 4` of `verify_gate1.py`.)*

### `[PROVED]` Theorem 6 (Disjoint-Support Kernel Closure — Unconditional at Rank 3 & All-$r$ Flag/Basis Regimes)
*Let $G$ be an Eulerian `QFree(2)` digraph, and suppose $Z = U V^\top$ is a rank-$r$ kernel with disjoint supports $I \cap S = \emptyset$ and $J \cap R = \emptyset$. Let $(H_\bullet, B)$ and $(H'_\bullet, B')$ be the primal and dual Harder–Narasimhan flags and adapted bases from Theorem 4 (with no direction-closedness assumed on $\mathcal{U}, \mathcal{C}, \mathcal{V}, \mathcal{D}$). Then $Z = 0$ whenever **any one** of the following holds:*
1. **$r = 3$** *(unconditionally for all matroids and direction sets $\mathcal{U}, \mathcal{C}, \mathcal{V}, \mathcal{D}$)*;
2. **$\min\big(\dim \operatorname{Fl}(H_\bullet),\; \dim \operatorname{Fl}(H'_\bullet)\big) \le r$** *(at any rank $r \ge 1$; in particular, at $r = 4$ whenever $s \le 2$ or $s' \le 2$, since $\dim \operatorname{Gr}(d, 4) \le 4$)*;
3. **$B \subseteq \mathcal{C}$ or $B' \subseteq \mathcal{D}$** *(at any rank $r \ge 1$)*;
4. **$r = 4$ and at least one of $e_1, e_2 \in \mathcal{C}$ or $f_1, f_2 \in \mathcal{D}$** *(where $B = \{e_1, \dots, e_4\}$, $B' = \{f_1, \dots, f_4\}$ are ordered along $H_\bullet, H'_\bullet$).*

**Proof.** By primal-dual symmetry, assume that in each case the dual HN flag $H'_\bullet$ satisfies $\operatorname{trdeg}_{F_1} F_1(H'_\bullet) \le r$ (where $F_1 = \mathbb{Q}(D)$):
- In `(1)` ($r = 3$), $\dim \operatorname{Fl}(H'_\bullet) \le \binom{3}{2} = 3 = r$.
- In `(2)`, assume w.l.o.g. $\dim \operatorname{Fl}(H'_\bullet) \le r$.
- In `(3)`, assume w.l.o.g. $B' \subseteq \mathcal{D}$; then every $H'_m = \operatorname{span}(B' \cap H'_m)$ is already defined over $F_1 = \mathbb{Q}(D)$, so $\operatorname{trdeg}_{F_1} F_1(H'_\bullet) = 0 \le r$.
- In `(4)` ($r = 4$), if $f_1 \in \mathcal{D} \subset F_1$ then $H'_1 \subset F_1$ and $\operatorname{trdeg}_{F_1} F_1(H'_\bullet) \le 2 + 1 = 3 \le 4$; if $f_2 \in \mathcal{D} \subset F_1$ then $H'_2 = H'_1 + \operatorname{span}(f_2)$ adds $0$ over $F_1(H'_1)$, so $\operatorname{trdeg}_{F_1} F_1(H'_\bullet) \le 3 + 0 + 1 = 4$.

Normalize the primal HN basis $B \subseteq \mathcal{U}$ to $\{e_1, \dots, e_r\} \subset \mathbb{Q}^r$ (so **every primal HN subspace $H_1, \dots, H_s$ is a coordinate subspace over $\mathbb{Q}$**, and $r$ row amplitudes of $U$ are fixed to $1$), and scale $(V, D)$ by $c \in L^\times$ to fix one nonzero entry of $D$ to $1$. Build the seven-step tower $F_1 \subseteq \dots \subseteq F_7 = F$:
1. **$F_1 := \mathbb{Q}(D)$:** $\operatorname{trdeg}_{\mathbb{Q}} F_1 \le (|S| - 1) + \sum_{h \in \mathcal{D}} (r - 1 - |B \cap h|)$.
2. **$F_2 := F_1(V_{J_0})$** where $J_0 := \bigcup_{h \in \mathcal{V} \cap \mathcal{D}} J_h$: all directions lie in $\mathcal{D} \subset F_1$, so $\operatorname{trdeg}_{F_1} F_2 \le |J_0|$.
3. **$F_3 := F_2(\text{RREF bases of } H'_1, \dots, H'_{s'})$:** $\operatorname{trdeg}_{F_2} F_3 \le \operatorname{trdeg}_{F_1} F_1(H'_\bullet) \le r$.
4. **$F_4 := F_3(V_{W'})$** where $W' := J \setminus J_0 = \bigcup_{h \in \mathcal{V} \setminus \mathcal{D}} J_h$ *(crucially including $B' \setminus \mathcal{D}$ inside $F'_0 := \mathcal{V} \setminus \mathcal{D}$)*: by the dual Theorem 5,
   $$\operatorname{trdeg}_{F_3} F_4 \le |W'| + \sum_{m=1}^{s'} \sum_{j \in J^{(m)}} \Big(\dim\big(\operatorname{cl}(Y_j) \cap H'_m\big) - 1\Big).$$
   Now all of $V$ — in particular **all of $B' \subseteq \mathcal{V}$** — lies in $F_4$.
5. **$F_5 := F_4(C)$:** $\operatorname{trdeg}_{F_4} F_5 \le |R| + \sum_{p \in \mathcal{C}} (r - 1 - |B' \cap p|)$.
6. **$F_6 := F_5(U_{I_0})$** where $I_0 := \bigcup_{p \in \mathcal{U} \cap (\mathcal{C} \cup B)} I_p$: all directions lie in $\mathcal{C} \cup B \subset F_5$ and $r$ amplitudes on $B$ are fixed to $1$, so $\operatorname{trdeg}_{F_5} F_6 \le |I_0| - r$.
7. **$F_7 := F_6(U_W)$** where $W := I \setminus I_0 = \bigcup_{p \in \mathcal{U} \setminus (\mathcal{C} \cup B)} I_p$: since $H_1, \dots, H_s$ are defined over $\mathbb{Q} \subset F_6$, Theorem 5 gives
   $$\operatorname{trdeg}_{F_6} F_7 \le |W| + \sum_{m=1}^s \sum_{i \in I^{(m)}} \Big(\dim\big(\operatorname{cl}(X_i) \cap H_m\big) - 1\Big).$$

Summing steps 1–7 and applying Theorem 4 on both primal and dual sides yields
$$\operatorname{trdeg}_{\mathbb{Q}} F \le (|I| - r) + |J| + |R| + (|S| - 1) + r + \Delta_X + \Delta_Y = L_X + L_Y - 1 < L_X + L_Y,$$
contradicting `(E2)`. $\square$

---

## 4. `[PROVED]` Attack 3: Exact $\kappa(B)$ Transfer & Arc-Minimal Cut-Separation

By `§2.1–2.2` of the prior report, universal Eulerian $\nu(G) = 0$ on `QFree(q)` is equivalent to $\kappa(B) = 0$ on **every** oriented `QFree(q)` graph $B$, where
$$\kappa(B) = \max_{T, S \subseteq V(B)} \Big(\dim K_{T, S}(B) - \Pi_B(T, S)\Big), \qquad \Pi_B(T, S) := \sum_{i \in T} t_i^+ + \sum_{j \in S} t_j^-,$$
with $t_v = d_v^+ - d_v^-$, $t_v^\pm = \max(\pm t_v, 0)$, and $K_{T, S}(B) = \{Z : \operatorname{supp}(Z) \subseteq T \times S,\; XZ, ZY \text{ on } A(B)\}$.

### `[PROVED]` Theorem 7 (Arc-Minimal $\kappa(B) > 0$ Cut-Separation)
*Let $B$ be an arc-minimal oriented `QFree(q)` graph with $\kappa(B) > 0$ (meaning $\kappa(B - e) = 0$ for every arc $e \in A(B)$), and let $(T, S)$ maximize $\dim K_{T, S}(B) - \Pi_B(T, S) = \kappa(B)$. Partition $V(B)$ by imbalance signs into $P^+ = \{v : t_v > 0\}$, $P^0 = \{v : t_v = 0\}$, $P^- = \{v : t_v < 0\}$, and set $E := V(B) \setminus (T \cup S)$. Then:*
1. *$B$ contains **zero arcs** from $P^+ \cup E$ to $P^- \cup E$. In particular, $E$ is an independent set, and there are zero arcs $P^+ \to P^-$, $P^+ \to E$, and $E \to P^-$.*
2. *Every arc leaving $P^+$ lands in $P^0 \cap (T \cup S)$, and every arc entering $P^-$ originates in $P^0 \cap (T \cup S)$. In particular, if $B$ is non-Eulerian, $P^0 \cap (T \cup S) \ne \emptyset$ with $e(P^+, P^0 \cap (T \cup S)) \ge \sum_{u \in P^+} t_u$ and $e(P^0 \cap (T \cup S), P^-) \ge \sum_{v \in P^-} (-t_v)$.*
3. *No graph in which every vertex is unbalanced ($P^0 = \emptyset$, e.g. any even-order tournament) can be an arc-minimal violation of $\kappa(B) > 0$.*

**Proof.** Deleting an arc $e = (u \to v) \in A(B)$ preserves `QFree(q)`. Setting $X_{uv} = Y_{uv} = 0$ is a specialization of the linear system (which cannot decrease nullity), while removing $(u, v)$ from the allowed support adds only the two equations $(ZY)_{uv} = 0$ (vacuous if $u \notin T$) and $(XZ)_{uv} = 0$ (vacuous if $v \notin S$). Hence
$$\dim K_{T, S}(B - e) \ge \dim K_{T, S}(B) - \mathbf{1}[u \in T] - \mathbf{1}[v \in S].$$
Deleting $e = (u \to v)$ changes $t_u \mapsto t_u - 1$ and $t_v \mapsto t_v + 1$, so the penalty changes by
$$\Pi_{B - e}(T, S) - \Pi_B(T, S) = \mathbf{1}[u \in S \setminus P^+] - \mathbf{1}[u \in T \cap P^+] + \mathbf{1}[v \in T \setminus P^-] - \mathbf{1}[v \in S \cap P^-].$$
Subtracting the two gives
$$\big(\dim K_{T, S}(B - e) - \Pi_{B - e}(T, S)\big) - \big(\dim K_{T, S}(B) - \Pi_B(T, S)\big) \ge -\big(\mathbf{1}[u \in T \setminus P^+] + \mathbf{1}[u \in S \setminus P^+]\big) - \big(\mathbf{1}[v \in S \setminus P^-] + \mathbf{1}[v \in T \setminus P^-]\big).$$
If $u \in P^+ \cup E$ and $v \in P^- \cup E$, then every indicator on the right-hand side vanishes, giving $\kappa(B - e) \ge \kappa(B) > 0$, contradicting arc-minimality of $B$. This proves `(1)`. For `(2)`, if $P^+ \ne \emptyset$ then $e(P^+, V \setminus P^+) - e(V \setminus P^+, P^+) = \sum_{u \in P^+} t_u > 0$, and by `(1)` every arc from $P^+$ to $V \setminus P^+ = (P^0 \cap (T \cup S)) \sqcup (E \setminus P^+) \sqcup P^-$ must land in $P^0 \cap (T \cup S)$; reversal gives the $P^-$ bound, and `(3)` follows immediately. $\square$

*(Exact $\kappa(B) = 0$ verified on 15/15 dense and tournament $n = 6$ graphs, and the arc-deletion inequality verified on 100/100 random $(B, T, S, e)$ instances in `Check 5` of `verify_gate1.py`. Note why arc-deletion induction stalls on Eulerian graphs: when $B$ is Eulerian, $V = P^0$, so deleting any arc in $T \times S$ increases $\Pi$ by $+2$, matching the $\le 2$ drop in $\dim K_{T, S}$.)*

---

## 5. `[OBSTRUCTION]` Attack 4: What `QFree(4)` Does — and Does Not — Collapse

- **Does NOT collapse bipartite incidence graphs (`Obstruction 3`):** The blown-up 5-cycle $C_5[V_1, V_2, V_3, V_4, V_5]$ is Eulerian and `QFree(4)`, yet allows any bipartite incidence graph between $I \subset V_2$ and $S \subset V_3$ (and independently between $R \subset V_1$ and $J \subset V_2$). Thus `QFree(4)` alone does not forbid arbitrary rank-$r$ projective configurations in the disjoint-support regime.
- **DOES strongly constrain overlaps $O = I \cap S$ (`[PROVED]`):**
  1. At $r = 3$, `QFree(3)` (hence `QFree(4)`) completely eliminates Case B (the 3-cycle triangle) in Theorem 3, forcing $O = O_{q^*} \sqcup O_\ell$ to lie on a single line $\ell$ with at most one point $q^* \in \ell$ carrying hyperplanes $h \ne \ell$.
  2. Moreover, on `QFree(3)`/`QFree(4)`, whenever $O_\ell \setminus I_{q^*} \ne \emptyset$, **every** $u \in O_{q^*, h}$ ($h \ne \ell$) satisfies $O_u \cap I \subseteq I_{q^*}$, hence $\operatorname{cl}(X_u) = \operatorname{span}(q^*)$ (dimension $1$). *Proof:* Take $v \in O_\ell \setminus I_{q^*}$ (so $U_v \in \ell \setminus \{q^*\}$, hence $U_v \notin h$ and $v \to u$ is forced). For any $w \in I \setminus I_\ell$, $w \to v$ is forced, so an arc $u \to w$ would create the 3-cycle $w \to v \to u \to w$, forbidden by `QFree(3)`. Combined with `QFree(2)` ($O_u \cap I \subseteq I_h$), we get $O_u \cap I \subseteq I_h \cap I_\ell = I_{q^*}$.

---

## 6. `[OPEN]` Exact Remaining Gaps to Unconditional All-Rank Closure

The machinery of Theorems 1–6 isolates **exactly two sharp remaining gaps** separating the current theory from an unconditional all-$n$ proof of $\nu(G) = 0$ (and hence Weighted-Eulerian `CH(4)` for all $n$):

### Gap A: Flag-Dimension Deficit at $r \ge 4$ (Disjoint Supports $I \cap S = J \cap R = \emptyset$)
In Theorem 6, adjoining the dual HN flag $H'_\bullet$ in step 3 costs at most $\dim \operatorname{Fl}(H'_\bullet) \le \binom{r}{2}$, while the $\operatorname{GL}_r \times \mathbb{G}_m$ amplitude normalization provides $r + 1$ units of slack. This closes $r = 3$ unconditionally ($\binom{3}{2} = 3 < 4$) and all $r \ge 4$ whenever $\min(\dim \operatorname{Fl}(H_\bullet), \dim \operatorname{Fl}(H'_\bullet)) \le r$ or $B \subseteq \mathcal{C}$ or $B' \subseteq \mathcal{D}$. When both HN flags have $\dim \operatorname{Fl} > r$ (at $r = 4$: complete flags of dimension $6 = r + 2$, missing by just $2$ units for strict inequality!) and $B \not\subseteq \mathcal{C}, B' \not\subseteq \mathcal{D}$, we must recover $\dim \operatorname{Fl}(H'_\bullet) - r \le \binom{r-1}{2}$ extra units.

- **Exact linear-algebraic leverage identified:** For each basis element $e_t \in B \setminus \mathcal{C}$ in layer $m(t)$ ($d_{m(t)} = \dim H_{m(t)} \ge t$), the rows $I_{e_t}$ are excluded from $W$ in step 7, so any row $i \in I_{e_t}$ with $E = \operatorname{cl}(X_i)$ simultaneously supplies unused leftover $\dim(E \cap H_{m(t)}) - 1$ (from Theorem 4) and imposes $r - \dim E$ linear constraints via $C_i \in E$, obeying the exact identity
  $$\big(\dim(E \cap H_{m(t)}) - 1\big) + (r - \dim E) = (r - 1) - \dim\big((E + H_{m(t)})/H_{m(t)}\big) \ge d_{m(t)} - 1,$$
  whose sum over $t = 1, \dots, r$ is $\sum_{t=1}^r (d_{m(t)} - 1) \ge \binom{r}{2} \ge \dim \operatorname{Fl}(H'_\bullet)$.
- **Exact remaining obstacle in Gap A:** Showing that these $r - \dim E$ constraints on $(C, U_W)$ are genuinely independent of the $B'$-incidence constraints in step 5 and the $W_0$ inversion system in step 7 — and handling the degenerate incidence subcase at $r = 4$ where $e_4 \in \mathcal{C}$ with $f_2, f_3, f_4 \in e_4^\perp$ (or $e_4 \notin \mathcal{C}$ with $\dim \operatorname{cl}(X_{i_4}) = 2$ and $K_{[C_{i_4}]} = \operatorname{span}(e_4, e_t)$), where the dual incidences do not reduce $\dim \operatorname{Fl}(H'_\bullet)$.

### Gap B: Nonempty Overlap $O = I \cap S \ne \emptyset$ Inside Harder–Narasimhan ($\mathcal{U} \not\subseteq \mathcal{C}$)
- **High-value intermediate target:** Closing **Gap B at $r = 3$ alone** (with zero change to Gap A) immediately yields an **unconditional exclusion of all rank-3 kernels** on Eulerian `QFree(4)` digraphs!
- **Exact remaining obstacle in Gap B:** When $O = I \cap S \ne \emptyset$, the nested cuts $B_k = I \setminus I_{H_{k-1}}$ of Theorem 4 drop forced arcs into $O \cap B_k$ (which are internal to $B_k$). Incorporating the `QFree(2)` restriction $\operatorname{cl}(X_v) \subseteq H_v$ for $v \in O$ into the exact weighted-cut LP recovers positive slack on pure-$O_\ell$ and pure-$O_{q^*}$ configurations, **but** fails on the two-heavy-line crossing configuration (`O = O_\ell \sqcup O_{q^*}` with heavy free vertices on both $\ell$ and $h_1$ meeting at $q^*$). Analysis of concrete realizable graphs in this regime shows why: a pure forced-arc cut LP drops the non-forced internal outgoing arcs $e(O_\ell, I_\ell \setminus O_\ell)$ created by vertices $v \in O_\ell$ with $\dim \operatorname{cl}(X_v) = 2$, which in a genuine Eulerian digraph must be compensated by incoming arcs into $O_\ell$. Closing Gap B therefore requires either (i) incorporating internal-arc flow conservation (circulation / potential duals) alongside the Harder–Narasimhan matroid cut weights, or (ii) using the `QFree(4)` 3-cycle and 4-cycle restrictions on $O = O_{q^*} \sqcup O_\ell$ together with Theorem 5's one-vertex-per-direction cap $|W_0^{(m)}| = |F_0^{(m)}|$ rather than the looser full-$I^{(m)}$ leftover sum.

---

## 7. Verification Summary

Running `python -B -W error verify_gate1.py` executes 6 independent deterministic stdlib checks (`EXIT=0`, `0` warnings):
1. **Check 1:** Verifies both Attack 1 witnesses ($n = 8, m = 15$, girth $3$, `dims=[1,1,0]` and $n = 12, m = 19$, girth $5$, `dims=[2,1,0]`) across two large primes ($1000003$ and $1000033$), confirms the exact neighborhood-inclusion mechanisms, and certifies full Sylvester injectivity $\nu(G) = 0$ on both.
2. **Check 2:** Verifies the Basis-Replacement Lemma $\tilde{B}(j)$ on 200/200 random trials ($r \in \{3, 4, 5\}$) and the exact $r = 3$ `QFree(2)`/`QFree(3)` overlap dichotomy on 500/500 maximal `QFree(2)` configurations (452 Case A collinear, 48 Case B exact 3-pair directed 3-cycles).
3. **Check 3:** Verifies Theorem 4 in exact `Fraction` arithmetic on 60/60 linear matroids ($r \in \{3, 4\}$) with collinearities/coplanarities and skewed weights, plus the $N$-independent-flags separation for $r = 3, 4$.
4. **Check 4:** Verifies Theorem 5's Filtered Block-Inversion Lemma on 200/200 deterministic trials ($r \in \{3, 4, 5\}$, tight on 27/200).
5. **Check 5:** Computes exact $\kappa(B) = 0$ on 15/15 dense and tournament $n = 6$ graphs and verifies Theorem 7's arc-deletion cut-separation inequality on 100/100 random $(B, T, S, e)$ instances.
6. **Check 6:** Verifies all flag-dimension arithmetic for Theorem 6 ($r = 3$ unconditional $\le 3 < 4$, $r = 4$ $s \le 2$ and $f_1, f_2 \in \mathcal{D}$ $\le 4 < 5$, and complete-flag Gap A counts).
