# Global Median-Order, Feedback-Arc (CSS), and Discrete-Inductive Analysis of Unrestricted `CH(3)`

> **Scope & Paradigm Discipline:** Every theorem, barrier, and computation in this report stays strictly inside the **Global Linear Ordering / Median-Order / Minimum Feedback Arc Set / Chudnovsky–Seymour–Sullivan (CSS) & Direct Discrete Induction** paradigm (plus a concise Angle 4 check on Hermitian adjacency $H_{\pi/3}$ and $\mathbb{F}_2/\mathbb{F}_3$ ranks). Zero reliance on $C_t$ games, Directed Coffee Drop ($R \le B$), single-root $(U_v, F_v, T_v)$ LPs, or $n \le 6$ Flag Algebras.
>
> **Reproducible Verification:** All computational claims, exact Held-Karp median orders, exact rational identities, and symmetry-broken OR-Tools CP-SAT unsatisfiability certificates are verified by [verify_median_css.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/paradigm_median_css/verify_median_css.py) (`python -B -W error`, `EXIT=0`, `0` warnings).

---

## Executive Map of Results

| # | Result / Claim | Status | Key Mathematical Content |
|---|---|---|---|
| 1 | **Theorem 1** (Backward-Arc Span & Interval-Gap Law) | `PROVED` | Every backward arc $(v_k, v_i) \in B_\pi$ in any (weighted) median order of a $C_3$-free digraph satisfies $k - i \ge 3$ and $w(i,k) \ge w(O_I(v_i)) + w(I_I(v_k)) \ge w(I_I(v_i)) + w(O_I(v_k)) + w_i + w_k$; yields exact Global Span-Sum Law. |
| 2 | **Theorem 2** (`CH(3)` for Depth-1 Backward DAGs / $B_\pi^2 = 0$) | `PROVED` | $n \ge 2 d^+(v_n) + d^+_{F_\pi}(h_0) + 1$ at $h_0 = \max_\pi O(v_n)$. Proves exact unrestricted `CH(3)` in 6 lines whenever $d^+_{B_\pi}(h_0) = 0$ (including **all** $B_\pi^2 = 0$ digraphs, $C_4$, all $C_{3d+1}^{1..d}$, and **all 7/7** Phase 4 prime saturated extremizers including `12v 0.9926`). |
| 3 | **Theorem 3** (Quantitative FAS-Jump Bound) | `PROVED` | Unconditionally for all $C_3$-free digraphs: $n + \beta(D) \ge 3\delta^+(D) + 1 + \binom{\delta^+(D)+1}{2}$ (0 slack on all $C_{3d+1}^{1..d}$). Immediately proves `CH(3)` whenever $\beta(D) = \binom{\delta^+(D)+1}{2}$ and proves $\beta(D) \ge \binom{d+1}{2} + (3d - n + 1)$ for any counterexample. |
| 4 | **Theorem 4** (Tight `|B| + |supp(F²)|` Packing Law) | `PROVED` | In every median order of every $C_3$-free digraph, $|B_\pi| + |\operatorname{supp}(F_\pi^2)| \le \binom{n-1}{2}$ and $|\operatorname{supp}(F_\pi^2) \setminus F_\pi| \le \gamma(D)$. **Exact equality (0 slack)** holds on **both** infinite extremal families $C_{3d+1}^{1..d}$ AND $C_4^{\otimes k}$ for all $k \ge 1$. |
| 5 | **Theorem 5** (5-Line Weighted CSS $\beta_x \le \gamma_x$) | `PROVED` | Exact triple identity $\sum_v x_v e_x(G_v \to I_v) = \sum_v x_v g_x(I_v, O_v) = P_{2,x}^{\text{open}}$ yields $\beta_x(D) \le \gamma_x(D)$ for all $x \in \mathbb{R}_{\ge 0}^n$ via cuts $(I_v, V \setminus I_v)$. |
| 6 | **Theorem 6** (Modular-Primeness of Minimal Weighted Counterexamples) | `PROVED` | Unrestricted `CH(3)` is equivalent to weighted `CH(3)` ($\exists v: 3(Ax)_v + x_v \le 1$), and every vertex-minimal weighted counterexample $(D, x)$ has **zero** non-trivial modules (killing $C_4^{\otimes k}$ and all blow-ups). |
| 7 | **Conjecture 1** (Cut-CSS: $\exists (A,B): e(B \to A) \le \frac{1}{2} g(A,B)$) | `CONJECTURED-PROMISING` | Implies the open CSS Conjecture ($\beta \le \frac{1}{2}\gamma$) in 3 lines. Verified `0` counterexamples exhaustively by CP-SAT for all $n \le 8$, plus `0` failures across 131 unweighted (greedy descent) and 175 weighted atlas instances. |
| 8 | **Barrier B1** (Exact $\frac{\sqrt{3}-1}{2}$ CSS Wall) | `BARRIER` | CSS ($\beta \le \frac{1}{2}\gamma$) alone implies $\delta^+/n < \frac{\sqrt{3}-1}{2} \approx 0.366025$, and $C_n^{1..d}$ ($n = 15, d = 5$; $n = 56, d = 20$ with $d/n = 0.3571 > 1/3$) shows that CSS + ALL median-order optimalities + $B^2 = 0$ + Span-Sum **cannot** beat $0.366025$ without $F^2 \cap B^T = \emptyset$. |
| 9 | **Barrier B2** ($H_m$ Counting-Relaxation Wall) | `BARRIER` | Explicit $m$-out-regular family $H_m$ ($n = 3m, d = m$, $m \ge 5$) satisfies exact median optimality, CSS, Cut-CSS ($\le \frac{1}{2m-2}$), $B^2 = 0$, Span-Sum, AND **both** global cardinality bounds $|B| + |\operatorname{supp}(F^2)| \le \binom{n-1}{2}$ and $|\operatorname{supp}(F^2) \setminus F| \le \gamma$ — proving **pointwise** $F^2 \cap B^T = \emptyset$ is indispensable. |
| 10 | **Barrier B3** (Havet–Thomassé Feed-Vertex SNC & Acyclic-$O(v_n)$ Refutations) | `BARRIER` | Explicit $C_3$-free digraphs refute tournament-style feed-vertex SNC: $E_{14}$ (4-regular Eulerian, $v_n$ has $s=3<4$ and $d+\ell+s = 11 < 12$), $M_{16}$ (**every** median order has $s(v_n) = 3 < 4 = \delta^+$), $U_{46}$ (**every** median order has $d+\ell+s = 29 < 30 = 3\delta^+$, proved by exact LP duality), $C_4^{\otimes k}$ ($\delta^+(D[O(v)]) = \frac{d-1}{4} = \Omega(n)$ at **every** vertex), and modular-prime perturbed $C_4[C_4]$ (cyclic $O(v_n)$ at optimal $v_n$). |
| 11 | **Barrier B4** (Angle 4: Hermitian $H_{\pi/3}$ & $\mathbb{F}_2/\mathbb{F}_3$ Rank) | `BARRIER` | Exact $\operatorname{tr}(H_\theta^3) = 6\cos(\theta)\#(TT) + 6\cos(3\theta)\#(C_3)$, giving $\operatorname{tr}(H_{\pi/3}^3) = 3\#(TT) - 6\#(C_3) \ge 0$ for $C_3$-free digraphs; however $C_{3d}^{1..d}$ ($d \ge 2$) also has $\operatorname{tr}(H_{\pi/3}^3) > 0$ ($+420$ on $C_{15}^{1..5}$) and converges to the exact same limiting spectrum as $C_{3d+1}^{1..d}$. No $\mathbb{F}_2/\mathbb{F}_3$ rank drop separates $C_3$-free from $C_3$-containing graphs. |
| 12 | **Open Frontier** (Bridging $\operatorname{depth}_B(\pi) = 1 \to \ge 2$ on Modular-Prime Equalizers) | `OPEN` | Extending Theorem 2 / Theorem 3 from $\operatorname{depth}_B(\pi) = 1$ to $\operatorname{depth}_B(\pi) \ge 2$ (specifically handling backward arcs inside $O(v_n)$ on modular-prime minimal counterexamples) is the exact remaining core obstruction inside this paradigm. |

---

## 1. Preliminaries & Exact Ordering Characterization of $C_3$-Free Digraphs

Let $D = (V, A)$ be a finite simple oriented graph ($A_{ii} = 0$, $A_{ij} A_{ji} = 0$) on $n = |V|$ vertices, with non-edge indicator $G_{ij} = 1 - \delta_{ij} - A_{ij} - A_{ji}$ and $\gamma(D) = \frac{1}{2}\sum_{i,j} G_{ij} = \binom{n}{2} - e(D)$. For a positive vertex weight vector $w \in \mathbb{R}_{>0}^n$ (default $w = \mathbf{1}$ in the unweighted case), define for any linear ordering $\pi = (v_1, \dots, v_n)$ of $V$:
- **Forward DAG** $F_\pi = \{(v_i, v_j) \in A : i < j\}$ (upper-triangular),
- **Backward Reverse-DAG** $B_\pi = \{(v_k, v_i) \in A : k > i\}$ (lower-triangular),
- **Weighted backward-arc cost** $\beta_w(\pi) = \sum_{(v_k, v_i) \in B_\pi} w_{v_k} w_{v_i}$, and $\beta_w(D) = \min_\pi \beta_w(\pi)$.

An ordering $\pi$ achieving $\beta_w(\pi) = \beta_w(D)$ is a **(weighted) median order** of $D$.

### Proposition 1.1 (`PROVED` — Exact $C_3$-Free Decomposition & Hereditary Median Property)
1. **Exact $C_3$-freeness in $(F_\pi, B_\pi)$:** For any linear ordering $\pi$, $D$ is $C_3$-free if and only if
   $$F_\pi^2 \cap B_\pi^T = \emptyset \qquad \text{AND} \qquad B_\pi^2 \cap F_\pi^T = \emptyset.$$
   *Proof:* Any triple $i < j < k$ forms a directed $C_3$ iff either $v_i \xrightarrow{F} v_j \xrightarrow{F} v_k \xrightarrow{B} v_i$ (Type I: $(i, k) \in F_\pi^2 \cap B_\pi^T$) or $v_k \xrightarrow{B} v_j \xrightarrow{B} v_i \xrightarrow{F} v_k$ (Type II: $(k, i) \in B_\pi^2 \cap F_\pi^T$). $\square$
2. **Hereditary Interval Optimality:** If $\pi = (v_1, \dots, v_n)$ is a (weighted) median order of $D$, then for every $1 \le a \le b \le n$, the sub-ordering $(v_a, \dots, v_b)$ is a (weighted) median order of $D[\{v_a, \dots, v_b\}]$.
   *Proof:* Permuting vertices inside $[a, b]$ leaves unchanged the relative order of every pair with at least one endpoint outside $[a, b]$, hence alters $\beta_w(\pi)$ solely by the internal backward weight of $D[\{v_a, \dots, v_b\}]$. $\square$
3. **Single-Vertex & Block-Swap Dominance:** In any weighted median order $\pi$:
   - For every $1 \le i < k \le n$ (moving $v_k$ left of $v_i$, resp. $v_i$ right of $v_k$):
     $$w\big(I(v_k) \cap [v_i, v_{k-1}]\big) \ge w\big(O(v_k) \cap [v_i, v_{k-1}]\big), \qquad w\big(O(v_i) \cap [v_{i+1}, v_k]\big) \ge w\big(I(v_i) \cap [v_{i+1}, v_k]\big).$$
   - For every pair of adjacent intervals $X = [a, b]$ and $Y = [b+1, c]$: $e_w(Y \to X) \le e_w(X \to Y)$.

---

## 2. Angle 1 — Median-Order / Feedback-Arc Obstructions & Global Packing Laws

### Theorem 1 (`PROVED` — Backward-Arc Span $\ge 3$, Weighted Interval-Gap Law & Span-Sum Law)
Let $\pi = (v_1, \dots, v_n)$ be any weighted median order (with weights $w_1, \dots, w_n > 0$) of a $C_3$-free oriented graph $D$. For **every** backward arc $(v_k, v_i) \in B_\pi$ ($i < k$), let $I = \{v_{i+1}, \dots, v_{k-1}\}$ be the open interval strictly between $v_i$ and $v_k$, and write $O_I(u) = O(u) \cap I$, $I_I(u) = I(u) \cap I$. Then:
$$w(I) \;\ge\; w(O_I(v_i)) + w(I_I(v_k)) \;\ge\; w(I_I(v_i)) + w(O_I(v_k)) + w_i + w_k.$$
In particular, in the unweighted case ($w = \mathbf{1}$):
1. **No Span-1 or Span-2 Backward Arcs:** Every $(v_k, v_i) \in B_\pi$ satisfies $k - i \ge |I_I(v_i)| + |O_I(v_k)| + 3 \ge 3$.
2. **Global Span-Sum Inequality:**
   $$\sum_{(v_k, v_i) \in B_\pi} (k - i - 1) \;\ge\; \sum_{k=1}^{n} \binom{d^+_{B_\pi}(v_k) + 1}{2} + \sum_{i=1}^{n} \binom{d^-_{B_\pi}(v_i) + 1}{2}.$$

*Proof:*
1. Moving $v_k$ to just before $v_i$ changes $\beta_w(\pi)$ by $w_k \big(w(I_I(v_k)) - w(O_I(v_k)) - w_i\big) \ge 0$, because $(v_k, v_i) \in B_\pi$ flips from backward to forward while every $u \in I_I(v_k)$ flips forward to backward and every $u \in O_I(v_k)$ flips backward to forward. Dividing by $w_k > 0$ yields $w(I_I(v_k)) \ge w(O_I(v_k)) + w_i$.
2. Symmetrically, moving $v_i$ to just after $v_k$ yields $w(O_I(v_i)) \ge w(I_I(v_i)) + w_k$.
3. Because $(v_k, v_i) \in B_\pi$ and $F_\pi^2 \cap B_\pi^T = \emptyset$, no vertex $v_j \in I$ can satisfy both $(v_i, v_j) \in F_\pi$ and $(v_j, v_k) \in F_\pi$. Hence $O_I(v_i) \cap I_I(v_k) = \emptyset$.
4. Since both sets are disjoint subsets of $I$, $w(I) \ge w(O_I(v_i)) + w(I_I(v_k)) \ge w(I_I(v_i)) + w(O_I(v_k)) + w_i + w_k$.
5. Setting $w = \mathbf{1}$ gives $k - i - 1 \ge |I_I(v_i)| + |O_I(v_k)| + 2$, hence $k - i \ge 3$. Summing over all $(v_k, v_i) \in B_\pi$: for fixed $k$ with backward out-neighbors $i_1 < \dots < i_{b_k} < k$ ($b_k = d^+_{B_\pi}(v_k)$), the $r$-th backward arc $(v_k, v_{i_r})$ encloses exactly $b_k - r$ shorter backward out-arcs of $v_k$, contributing $(b_k - r) + 1$; summing over $r = 1, \dots, b_k$ yields $\binom{b_k + 1}{2}$. Symmetrically, fixed $i$ with $c_i = d^-_{B_\pi}(v_i)$ contributes $\binom{c_i + 1}{2}$. $\square$

---

### Theorem 2 (`PROVED` — Exact `CH(3)` for Depth-1 Backward DAGs / $B_\pi^2 = 0$)
Let $\pi = (v_1, \dots, v_n)$ be any median order of a $C_3$-free oriented graph $D$ with $d^+(v_n) \ge 1$, and let $h_0 = \max_\pi O(v_n)$ be the rightmost out-neighbor of the feed vertex $v_n$ in $\pi$. Then:
$$n \;\ge\; d^+(v_n) + d^-(v_n) + d^+(h_0) - |O(h_0) \cap O(v_n)| + 1 \;\ge\; 2 d^+(v_n) + d^+_{F_\pi}(h_0) + 1.$$
In particular, define the **median backward depth** $\operatorname{depth}_B(\pi)$ as the maximum directed path length (in arcs) in the reverse-DAG $B_\pi$. Whenever $d^+_{B_\pi}(h_0) = 0$ — which holds automatically whenever **$\operatorname{depth}_B(\pi) \le 1$ (equivalently $B_\pi^2 = 0$, i.e. $B_\pi$ is a bipartite feedback arc set)** — unrestricted `CH(3)` holds directly:
$$n \;\ge\; 2 d^+(v_n) + d^+(h_0) + 1 \;\ge\; 3 \delta^+(D) + 1.$$
*Weighted variant:* For any $x \in \Delta_n$ and weighted median order $\pi$ with $d^+_{B_\pi}(h_0) = 0$,
$$1 - x_{v_n} \;\ge\; 2 (Ax)_{v_n} + (Ax)_{h_0} \;\ge\; 3 \min_{v \in V} (Ax)_v.$$

*Proof:*
1. By Left-Interval Dominance of $v_n$ on $[1, n-1]$, $d^-(v_n) \ge d^+(v_n)$ (weighted: $\ell(v_n) \ge d(v_n)$).
2. Because $v_n \to h_0 \in A$ and $D$ is $C_3$-free and digon-free, the sets $O(v_n)$, $I(v_n)$, and $\{v_n\}$ are pairwise disjoint, $O(h_0) \cap I(v_n) = \emptyset$, and $v_n \notin O(h_0)$.
3. By inclusion-exclusion on $O(v_n) \cup O(h_0) \cup I(v_n) \cup \{v_n\} \subseteq V$:
   $$n \ge |O(v_n)| + |I(v_n)| + |O(h_0)| - |O(h_0) \cap O(v_n)| + 1.$$
4. By maximality of $h_0 = \max_\pi O(v_n)$, every vertex of $O(v_n) \setminus \{h_0\}$ precedes $h_0$ in $\pi$. Hence $O(h_0) \cap O(v_n) \subseteq O_{B_\pi}(h_0)$, so $|O(h_0)| - |O(h_0) \cap O(v_n)| \ge d^+(h_0) - d^+_{B_\pi}(h_0) = d^+_{F_\pi}(h_0)$.
5. If $B_\pi^2 = 0$, then since $(v_n, h_0) \in B_\pi$, $h_0$ cannot be the tail of any backward arc, so $d^+_{B_\pi}(h_0) = 0$ and $d^+_{F_\pi}(h_0) = d^+(h_0)$. Substituting gives $n \ge 2 d^+(v_n) + d^+(h_0) + 1 \ge 3\delta^+(D) + 1$. The weighted inequality follows identically by summing weights $x_v$. $\square$

**Empirical Reach of Theorem 2 (`verify_median_css.py`, Section 1–3):**
- Covers $C_4$ and **all** tight circulants $C_{3d+1}^{1..d}$ ($\operatorname{depth}_B = 1$).
- Remarkably, across **all 7/7** Phase 4 modular-prime saturated extremizers (`atlas#0..6`, including the `12v 0.9926` non-blowup extremizer `atlas#0`), **every single one** has $d^+_{B_\pi}(h_0) = 0$ (and 6/7 have $\operatorname{depth}_B(\pi) = 1$)!

---

### Theorem 3 (`PROVED` — Unconditional Quantitative Feedback-Arc Jump for `CH(3)`)
For **every** finite $C_3$-free oriented graph $D$ on $n$ vertices with $d = \delta^+(D)$,
$$n + \beta(D) \;\ge\; 3d + 1 + \frac{d(d+1)}{2}.$$
Equivalently:
1. Any hypothetical `CH(3)` counterexample ($n \le 3d$) must satisfy a **strict jump** above the suffix FAS floor:
   $$\beta(D) \;\ge\; \frac{d(d+1)}{2} + (3d - n + 1) \;\ge\; \frac{d(d+1)}{2} + 1.$$
2. **Exact `CH(3)` at the FAS Floor:** Every $C_3$-free digraph achieving the minimum-FAS floor $\beta(D) = \binom{d+1}{2}$ satisfies $n \ge 3d + 1$. (Equality holds with zero slack on every $C_{3d+1}^{1..d}$.)

*Proof:*
If $n \ge 3d + 1$, the bound follows immediately from the trivial suffix inequality $\beta(D) \ge \sum_{j=0}^{d-1}(d - j) = \frac{d(d+1)}{2}$ (and the case $d = 0$ is trivial since $n \ge 1$). Assume therefore that $d \ge 1$ and $n \le 3d$, and let $\pi = (v_1, \dots, v_n)$ be a median order of $D$. Partition $V = P \sqcup S$ where $S = \{v_{n-d+1}, \dots, v_n\}$ ($|S| = d$) and $P = \{v_1, \dots, v_{n-d}\}$.

1. **Exact Suffix-Partition Identity:** Inside $S$, $\binom{d}{2} = e_F(S) + e_B(S) + g(S)$. Since every $v \in S$ has $d^+(v) \ge d$,
   $$e_F(S) + e_B(S) + e_B(S \to P) = \sum_{v \in S} d^+(v) \ge d^2.$$
   Eliminating $e_F(S) = \binom{d}{2} - e_B(S) - g(S)$ gives $e_B(S) + e_B(S \to P) \ge d^2 - \binom{d}{2} + e_B(S) + g(S) = \frac{d(d+1)}{2} + e_B(S) + g(S)$. Adding $e_B(P)$ to both sides yields the exact lower bound:
   $$\beta(D) = e_B(P) + e_B(S) + e_B(S \to P) \;\ge\; \frac{d(d+1)}{2} + g(S) + e_B(P) + e_B(S).$$
2. **Forcing Internal Out-Degree in $O(v_n)$:** Let $q := d^+(v_n) + d^-(v_n) + d - n + 1$. By median optimality $d^-(v_n) \ge d^+(v_n) \ge d$, and since $n \le 3d$, we have $q \ge 3d - n + 1 \ge 1$. For every $u \in O(v_n)$, $O(u) \cap I(v_n) = \emptyset$ and $v_n \notin O(u)$, so by inclusion-exclusion,
   $$d^+_{O(v_n)}(u) = |O(u) \cap O(v_n)| \ge |O(v_n)| + |I(v_n)| + |O(u)| - (n - 1) \ge q.$$
3. **Splitting $O(v_n)$ across $P \sqcup S$:** Let $O_S = O(v_n) \cap S$, $O_P = O(v_n) \cap P$, and $r = |O_S|$. Since $v_n \in S$ has a backward arc to every vertex of $O_S$, we have $e_B(S) \ge r$. Moreover, $r \le |S \setminus \{v_n\}| = d - 1 < d \le |O(v_n)|$, so $O_P \neq \emptyset$.
   - If $r \ge q$, then $e_B(P) + e_B(S) \ge r \ge q$.
   - If $r < q$, then every $u \in O_P$ sends at most $r$ arcs to $O_S$, hence $d^+_{O_P}(u) \ge q - r \ge 1$ inside $O_P$. Thus $|O_P| \ge q - r + 1$, and ordering $O_P$ by $\pi$, the last $q - r$ vertices of $O_P$ generate at least $\sum_{j=1}^{q-r} j = \binom{q-r+1}{2}$ backward arcs inside $O_P \subseteq P$. Therefore,
     $$e_B(P) + e_B(S) \ge \binom{q - r + 1}{2} + r \ge (q - r) + r = q.$$
4. Combining Steps 1 and 3 gives $\beta(D) \ge \frac{d(d+1)}{2} + q \ge \frac{d(d+1)}{2} + (3d - n + 1)$, proving $n + \beta(D) \ge 3d + 1 + \frac{d(d+1)}{2}$. $\square$

*(Remark: Theorem 3 kills BOTH barrier families $C_{3d}^{1..d}$ and $H_m$ from Section 4 immediately, because both satisfy $n + \beta = 3d + \binom{d+1}{2} < 3d + 1 + \binom{d+1}{2}$!)*

---

### Theorem 4 (`PROVED` — Tight Forward-2-Path + Backward-Arc Packing Law)
In every median order $\pi$ of every $C_3$-free oriented graph $D$ on $n$ vertices:
$$|B_\pi| + |\operatorname{supp}(F_\pi^2)| \;\le\; \binom{n - 1}{2}, \qquad |\operatorname{supp}(F_\pi^2) \setminus F_\pi| \;\le\; \gamma(D).$$
Furthermore, **exact equality (zero slack)** holds simultaneously on **both** known infinite extremal families of `CH(3)`:
1. Every circulant $C_{3d+1}^{1..d}$ ($d \ge 1$), AND
2. Every iterated blow-up $C_4^{\otimes k}$ ($k \ge 1$, $n = 4^k$, $\operatorname{depth}_B(\pi) = 2^k - 1$).

*Proof:*
**Upper Bound:** Consider pairs $(i, k)$ with $1 \le i < k \le n$. Any $(i, k) \in \operatorname{supp}(F_\pi^2)$ requires an intermediate $j \in (i, k)$, so $k - i \ge 2$. By Theorem 1, every $(k, i) \in B_\pi$ satisfies $k - i \ge 3 \ge 2$. By Proposition 1.1, $\operatorname{supp}(F_\pi^2) \cap B_\pi^T = \emptyset$. Thus $B_\pi^T$ and $\operatorname{supp}(F_\pi^2)$ are disjoint subsets of $\{(i, k) : k - i \ge 2\}$, whose cardinality is $\binom{n}{2} - (n - 1) = \binom{n-1}{2}$. Likewise, $\operatorname{supp}(F_\pi^2) \setminus F_\pi \subseteq G$, giving $|\operatorname{supp}(F_\pi^2) \setminus F_\pi| \le \gamma(D)$.

**Exact Equality on $C_{3d+1}^{1..d}$:** In canonical order $(0, \dots, 3d)$, $F_\pi = \{(i,k) : 1 \le k - i \le d\}$, so $\operatorname{supp}(F_\pi^2) = \{(i,k) : 2 \le k - i \le 2d\}$, while $B_\pi^T = \{(i,k) : 2d+1 \le k - i \le 3d\}$. Together they partition all pairs with $k - i \ge 2$.

**Exact Equality on $C_4^{\otimes k}$ (Induction on $k$):** In the canonical recursive order $\pi_k$ of $C_4^{\otimes k}$ ($n_k = 4^k$), we prove jointly by induction on $k$ that: (a) $(v_1 \to v_2 \to \dots \to v_{n_k})$ is a forward Hamiltonian path in $F_{\pi_k}$, and (b) every pair $(i, j)$ with $j - i \ge 2$ lies in $B_{\pi_k}^T \sqcup \operatorname{supp}(F_{\pi_k}^2)$.
- *Base $k = 1$ ($C_4$):* $0 \to 1 \to 2 \to 3$ is a forward Hamiltonian path; $(0,2), (1,3) \in \operatorname{supp}(F^2)$ and $(3,0) \in B$, covering all $\binom{3}{2} = 3$ pairs with $j - i \ge 2$.
- *Step $k \to k+1$:* Write $C_4^{\otimes (k+1)} = C_4[D_k]$ with blocks $B_0 < B_1 < B_2 < B_3$. Property (a) holds because each $B_r$ has a forward Hamiltonian path and every arc goes from $B_r$ to $B_{r+1}$, linking the last vertex of $B_r$ to the first vertex of $B_{r+1}$. For (b), take any $u < w$ with $w - u \ge 2$:
  - If $u, w \in B_r$, (b) holds by induction.
  - If $u \in B_r, w \in B_{r+1}$: if $u$ is not the last vertex of $B_r$, then $u' = u + 1 \in B_r$ gives $u \xrightarrow{F} u' \xrightarrow{F} w$; if $u$ is the last vertex of $B_r$, then $w - u \ge 2$ implies $w$ is not the first vertex of $B_{r+1}$, so $w' = w - 1 \in B_{r+1}$ gives $u \xrightarrow{F} w' \xrightarrow{F} w$. Hence $(u, w) \in \operatorname{supp}(F^2)$.
  - If $(u, w) \in (B_0 \times B_2) \cup (B_1 \times B_3)$, any intermediate vertex in $B_1$ (resp. $B_2$) gives $(u, w) \in \operatorname{supp}(F^2)$.
  - If $(u, w) \in B_0 \times B_3$, then $(w, u) \in B_{\pi_{k+1}}$. $\square$

*(Verified in `verify_median_css.py`: slack $= 0$ on $C_4, C_7^{1,2}, C_{10}^{1,2,3}, C_{13}^{1..4}, C_4[C_4]$, and slack $= 1$ or $2$ with 100% of non-edges in $\operatorname{supp}(F^2)$ on `atlas#0..5`!)*

---

## 3. Angle 2 — Weighted CSS, Cut-CSS Conjecture, and Exact CSS Barriers

### Theorem 5 (`PROVED` — 5-Line Proof of Weighted CSS $\beta_x(D) \le \gamma_x(D)$)
For every finite $C_3$-free oriented graph $D = (V, A)$ and every non-negative vertex weight vector $x \in \mathbb{R}_{\ge 0}^n$:
$$\beta_x(D) \;\le\; \gamma_x(D) := \frac{1}{2} \sum_{u, v \in V} x_u x_v G_{uv}.$$

*Proof (Induction on $|V|$):* Base $|V| \le 1$ is trivial ($0 \le 0$). Suppose $|V| \ge 2$.
1. If some vertex $v$ has $x_v = 0$ or $I_v = \emptyset$ (a source), place $v$ first (adding $0$ backward weight) and apply the inductive hypothesis to $D - v$.
2. Otherwise, every $v \in V$ has $x_v > 0$ and $I_v \neq \emptyset$, so $A_v := I_v$, $B_v := V \setminus I_v = \{v\} \cup O_v \cup G_v$ is a **non-trivial bipartition** of $V$. Because $D$ is $C_3$-free, $e_x(O_v \to I_v) = 0$ and $e_x(\{v\} \to I_v) = 0$, so:
   $$e_x(B_v \to A_v) = e_x(G_v \to I_v), \qquad g_x(A_v, B_v) = g_x(I_v, O_v) + g_x(I_v, G_v).$$
3. **Exact Weighted Open-2-Path Identity:** Summing $x_v e_x(G_v \to I_v)$ over $v \in V$ counts weighted ordered triples $(u, w, v)$ with $u \to w \to v$ and $\{u, v\} \in G$. Grouping the exact same set of triples by their middle vertex $w$ gives $\sum_{w \in V} x_w g_x(I_w, O_w)$! Therefore:
   $$\sum_{v \in V} x_v \big(e_x(B_v \to A_v) - g_x(A_v, B_v)\big) = -\sum_{v \in V} x_v g_x(I_v, G_v) \;\le\; 0.$$
4. Hence there exists $v \in V$ with $e_x(B_v \to A_v) \le g_x(A_v, B_v)$. Ordering $A_v$ before $B_v$ and applying the inductive hypothesis to $D[A_v]$ and $D[B_v]$ gives:
   $$\beta_x(D) \le \beta_x(D[A_v]) + \beta_x(D[B_v]) + e_x(B_v \to A_v) \le \gamma_x(D[A_v]) + \gamma_x(D[B_v]) + g_x(A_v, B_v) = \gamma_x(D). \quad \square$$

### Conjecture 1 (`CONJECTURED-PROMISING` — The Cut-CSS Strengthening)
> **Cut-CSS Conjecture:** Every finite $C_3$-free oriented graph $D$ on $n \ge 2$ vertices (and every weighted $(D, x)$ with $x > 0$) admits a non-empty proper bipartition $V = A \sqcup B$ such that:
> $$e_x(B \to A) \;\le\; \frac{1}{2}\, g_x(A, B) \qquad \Longleftrightarrow \qquad 3\, e_x(B \to A) + e_x(A \to B) \;\le\; x(A)\, x(B).$$

- **Why it is significant (`PROVED` implication):** Exactly as in Step 4 of Theorem 5, Cut-CSS immediately implies the open **Chudnovsky–Seymour–Sullivan Conjecture** ($\beta_x(D) \le \frac{1}{2} \gamma_x(D)$) in 3 lines by induction on $|V|$!
- **Computational Verification (`verify_median_css.py`, Section 4):**
  - Symmetry-broken CP-SAT exhaustively proved **`INFEASIBLE` (ZERO counterexamples)** to Cut-CSS for **all $n \in \{4, 5, 6, 7, 8\}$** (`0.02s` to `9.92s`).
  - Across **131** unweighted graphs (including $C_4[C_4]$, `atlas#0..6`, and 120 random/saturated $C_3$-free graphs on $n \le 15$), simple 1-vertex greedy descent on $\Phi(S) = 2 e(T \to S) - g(S, T)$ seeded from $I_v \cup \{v\}$ achieved ratio $\le 0.500000$ on **100%** of instances.
  - Across **175** weighted atlas instances (exact $x^*$ and random Dirichlet weights), the exact minimum cut ratio never exceeded `0.456816 <= 0.5`.
  - *(Note: single-neighborhood cuts $I_v, I_v \cup \{v\}$ alone fail Cut-CSS on $C_4[C_4]$ with ratio $0.6538$, showing that Cut-CSS genuinely requires moving non-neighbors across the cut as greedy descent does.)*

---

### Barrier B1 (`BARRIER` — Exact $\frac{\sqrt{3} - 1}{2} \approx 0.366025$ Wall for CSS + Median-Order Optimalities)
Even if the full CSS Conjecture ($\beta(D) \le \frac{1}{2}\gamma(D)$) is assumed true, combining CSS with **every** median-order optimality law, $d$-regularity (Eulerian!), $B^2 = 0$, Span $\ge 3$, and the Span-Sum Law — **without** using the pointwise prohibition $F_\pi^2 \cap B_\pi^T = \emptyset$ — can **never** prove better than $\delta^+(D) / n < \frac{\sqrt{3} - 1}{2} \approx 0.366025$.

*Proof:*
1. **Upper bound implied by $\beta(D) \le c \cdot \gamma(D)$:** Combining $\frac{d(d+1)}{2} \le \beta(D) \le c\left(\frac{n(n-1)}{2} - nd\right)$ yields $c (n/d)^2 - 2c (n/d) - 1 > 0$, i.e. $n/d > 1 + \sqrt{1 + 1/c}$.
   - $c = 1$ (CSS 2008, proved): $d/n < \sqrt{2} - 1 \approx 0.4142$.
   - $c = 0.8616$ (Chen–Gu–Li 2015, proved): $d/n < 0.4049$.
   - $c = 1/2$ (CSS Conjecture): $d/n < \frac{1}{1 + \sqrt{3}} = \frac{\sqrt{3} - 1}{2} \approx \mathbf{0.366025}$.
   - Reaching `CH(3)` ($n/d \ge 3$) via $\beta \le c \gamma$ alone would require $c = 1/3$, which is **refuted** by $C_4^{\otimes k}$ ($\beta / \gamma = 1/2$ exact for all $k \ge 1$).
2. **Matching Witness Family $C_n^{1..d}$:** For any $n > 2d$, the Eulerian $d$-regular circulant $C_n^{1..d}$ has $\beta(C_n^{1..d}) = \frac{d(d+1)}{2}$ achieved by the canonical order $(0, \dots, n-1)$ (matching the suffix lower bound, hence a **true global median order** satisfying all interval and block-swap optimalities!), $B_\pi^2 = 0$, $\min\text{span} = n - d$, and
   $$\frac{\beta(C_n^{1..d})}{\gamma(C_n^{1..d})} = \frac{d(d+1)}{n(n-1) - 2nd} \le \frac{1}{2}$$
   whenever $n/d \ge 1 + \sqrt{3} + O(1/d)$ (explicitly verified in `verify_median_css.py`: $C_{15}^{1..5}$ has $d/n = 1/3, \beta/\gamma = 1/2$; $C_{18}^{1..6}$ has $d/n = 1/3, \beta/\gamma = 7/15$; $C_{29}^{1..10}$ has $d/n = 0.3448 > 1/3, \beta/\gamma = 55/116 < 1/2$; $C_{56}^{1..20}$ has $d/n = 5/14 = 0.3571 > 1/3, \beta/\gamma = 1/2$ exact!). The **only** $C_3$-free law violated by $C_n^{1..d}$ is $F_\pi^2 \cap B_\pi^T = \emptyset$. $\square$

---

### Barrier B2 (`BARRIER` — $H_m$ Refutes Combining CSS + Cut-CSS + Global $|B| + |\operatorname{supp}(F^2)|$ Counting)
One might hope that combining CSS ($\beta \le \frac{1}{2}\gamma$) with the **global cardinality bounds** of Theorem 4 ($|B| + |\operatorname{supp}(F^2)| \le \binom{n-1}{2}$ and $|\operatorname{supp}(F^2) \setminus F| \le \gamma$) suffices to rule out $n = 3d$, since $C_{3d}^{1..d}$ violates Theorem 4 while $C_3[I_m]$ violates CSS. **This too is blocked!**

*Explicit Construction ($H_m$, $n = 3m$, $d = m$, for all $m \ge 5$):*
Partition $V = B_0 \sqcup B_1 \sqcup B_2$ with $|B_0| = |B_1| = |B_2| = m$ in order $(B_0, B_1, B_2)$:
- All arcs $B_0 \to B_1$ ($m^2$ arcs) and $B_1 \to B_2$ ($m^2$ arcs), with $B_0, B_1$ independent sets.
- Inside $B_2 = \{z_0, \dots, z_{m-1}\}$, place a forward transitive tournament ($z_i \to z_j$ for $i < j$, $\binom{m}{2}$ arcs).
- Backward arcs $B_2 \to B_0$: each $z_j$ ($0 \le j \le m-1$) sends $j + 1$ backward arcs to $\{x_0, \dots, x_j\} \subseteq B_0$ (total $\frac{m(m+1)}{2}$ arcs).

*Exact Properties (Proved for all $m \ge 5$, verified by exact Held-Karp at $m = 5$ in `verify_median_css.py`):*
1. $H_m$ is oriented and **$m$-out-regular** on $n = 3m$ vertices ($d = n/3$, violating `CH(3)`!).
2. The identity order $(B_0, B_1, B_2)$ achieves $|B| = \frac{m(m+1)}{2}$, matching the universal lower bound $\beta \ge \binom{m+1}{2}$, hence is an **exact global median order** (satisfying all interval/block-swap optimalities).
3. $|G| = \binom{3m}{2} - 3m^2 = \frac{3m(m-1)}{2}$, so **CSS holds**: $\frac{\beta(H_m)}{\gamma(H_m)} = \frac{m+1}{3(m-1)} \le \frac{1}{2}$ for all $m \ge 5$ ($\to 1/3$).
4. **Cut-CSS holds** with room to spare: the singleton cut $A = \{x_{m-1}\} \subset B_0$ has $e(V \setminus A \to A) = 1$ and $g(A, V \setminus A) = 2m - 2$, giving ratio $\frac{1}{2m-2} \le \frac{1}{8}$.
5. $B^2 = 0$, $\min\text{span} = 2m \ge 3$, and the Span-Sum Law holds.
6. **Both Theorem 4 cardinality bounds hold strictly:** $\operatorname{supp}(F^2) \setminus F = B_0 \times B_2$ has size $m^2 < \frac{3m(m-1)}{2} = |G|$, and $|B| + |\operatorname{supp}(F^2)| = \frac{m(m+1)}{2} + m^2 + m(m-1) + \binom{m-1}{2} = 3m^2 - 2m + 1 < \binom{3m-1}{2} = \frac{9}{2}m^2 - \frac{9}{2}m + 1$.

*Conclusion:* Any successful proof in this paradigm **must** exploit the **pointwise** disjointness $F_\pi^2 \cap B_\pi^T = \emptyset$ (as Theorems 2 and 3 do), never merely its global cardinality consequences. $\square$

---

## 4. Angle 3 — Modular-Primeness Reduction & Exact Havet–Thomassé Feed-Vertex Barriers

### Theorem 6 (`PROVED` — Modular-Primeness of Minimal Weighted `CH(3)` Counterexamples)
1. **Equivalence:** Unrestricted `CH(3)` ($\forall C_3\text{-free } D$, $\exists v: 3 d^+(v) + 1 \le |V|$) is logically equivalent to **weighted `CH(3)`**: for every finite $C_3$-free digraph $D$ and every $x \in \Delta_{|V|}$, $\exists v \in V$ with $3(Ax)_v + x_v \le 1$.
2. **Modular-Primeness:** If weighted `CH(3)` fails, let $(D, x)$ be a counterexample minimizing $|V(D)|$. Then $D$ is **modular-prime**: $D$ contains no proper non-singleton module $M \subsetneq V$ ($2 \le |M| \le |V| - 1$) having uniform adjacency to every vertex outside $M$. In particular, $C_4^{\otimes k}$ and all lexicographic blow-ups are eliminated at the threshold of any minimal counterexample.

*Proof:*
1. ($\Leftarrow$) Set $x = \frac{1}{n}\mathbf{1}$. ($\Rightarrow$) Suppose $3(Ax)_v + x_v \ge 1 + \delta$ ($\delta > 0$) for all $v \in V$. Perturbing $x$ slightly into $\mathbb{Q}_{>0}^n$ and clearing denominators with large integer $N$, choose integers $m_v = 3 r_v + 1$ approximating $N x_v$ closely enough that $3 \sum_u A_{vu} m_u + m_v > \sum_u m_u =: N'$ for all $v$. Replacing each vertex $v$ by the $C_3$-free $r_v$-out-regular circulant $C_{3r_v+1}^{1..r_v}$ produces an unweighted $C_3$-free digraph on $N'$ vertices where every vertex in block $v$ has out-degree $r_v + \sum_u A_{vu} m_u$, hence $3 d^+ + 1 = m_v + 3 \sum_u A_{vu} m_u > N'$, contradicting unweighted `CH(3)`.
2. Suppose $(D, x)$ is a vertex-minimal weighted counterexample ($3(Ax)_v + x_v > 1$ for all $v$, and note $x_v > 0$ for all $v$, else delete $v$) containing a non-trivial module $M$ ($2 \le |M| < |V|$). Let $s := \sum_{u \in M} x_u > 0$. By vertex-minimality applied to $(D[M], x|_M / s)$, there exists $u_0 \in M$ with $3 (A_M x|_M)_{u_0} + x_{u_0} \le s$. Form the quotient digraph $D' = D / M$ by contracting $M$ to a single vertex $m^*$ with weight $x'_{m^*} = s$ (and $x'_v = x_v$ for $v \notin M$). Since $M$ is a module, $D' \cong D[(V \setminus M) \cup \{u_0\}]$ is $C_3$-free with $|V(D')| < |V(D)|$. For $v \notin M$, $3(A_{D'} x')_v + x'_v = 3(Ax)_v + x_v > 1$. For $m^*$,
   $$3(A_{D'} x')_{m^*} + x'_{m^*} = 3 \sum_{w \notin M} A_{u_0, w} x_w + s \ge 3 \sum_{w \notin M} A_{u_0, w} x_w + 3(A_M x|_M)_{u_0} + x_{u_0} = 3(Ax)_{u_0} + x_{u_0} > 1,$$
   contradicting vertex-minimality of $(D, x)$. $\square$

---

### Barrier B3 (`BARRIER` — Exact Refutation of Tournament-Style Havet–Thomassé Feed-Vertex SNC on $C_3$-Free Digraphs)
In tournaments, Havet–Thomassé (2000) proved that the feed vertex $v_n$ of **every** median order satisfies Seymour's second-neighborhood inequality $s(v_n) := |O^2(v_n) \setminus O(v_n)| \ge d^+(v_n)$. On a $C_3$-free digraph, $O^2(v_n) \setminus O(v_n) \subseteq G(v_n)$; thus any of the inequalities:
- **(F0)** $s(v_n) \ge d^+(v_n)$ (Seymour at $v_n$),
- **(F1)** $s(v_n) \ge \delta^+(D)$, or
- **(F2)** $d^+(v_n) + d^-(v_n) + s(v_n) \ge 3\delta^+(D)$

would immediately imply unrestricted `CH(3)` in 2–3 lines (since $n - 1 \ge d^+(v_n) + d^-(v_n) + s(v_n)$ and $d^-(v_n) \ge d^+(v_n) \ge \delta^+(D)$). **We construct explicit $C_3$-free counterexamples refuting (F0), (F1), and (F2) — even on Eulerian graphs and even across ALL median orders simultaneously:**

1. **Eulerian 4-Regular Refutation of (F0), (F1), (F2) — $E_{14} = C_4[C_4, I_3, C_4, I_3]$ ($n = 14$, $d^+ = d^- = 4$):**
   Exact Held-Karp (`verify_median_css.py`, Section 6) gives $\beta(E_{14}) = 14$ ($\gamma = 35$, $\beta/\gamma = 0.4$). In the median order $(B_0, B_1, B_2, B_3)$, the feed vertex $v_n \in B_3 = I_3$ has $d^+(v_n) = d^-(v_n) = 4$, $O(v_n) = B_0 = C_4$, and $O^2(v_n) \setminus O(v_n) = B_1 = I_3$, so:
   $$s(v_n) = 3 < 4 = d^+(v_n) = \delta^+(E_{14}), \qquad d^+(v_n) + d^-(v_n) + s(v_n) = 11 < 12 = 3 \delta^+(E_{14}).$$
2. **Universal-Median-Order Refutation of (F1) — $M_{16} = C_4[C_4, I_3, C_7^{1,2}, I_2]$ ($n = 16$, $\delta^+ = 4$):**
   Exact Held-Karp over **all** optimal median orders proves $\beta(M_{16}) = 12$ and that the set of all possible optimal feed vertices $v_n$ is strictly $B_3 = \{14, 15\}$. Every optimal feed vertex has $d^+(v_n) = 4$, $d^-(v_n) = 7$, and **$s(v_n) = |B_1| = 3 < 4 = \delta^+(M_{16})$**.
3. **Universal-Median-Order Refutation of (F2) — $U_{46} = C_5[C_{10}^{1,2,3}, I_8, I_{10}, C_{11}^{1,2,3}, I_7]$ ($n = 46$, $\delta^+ = 10$):**
   *Complete Proof (LP Duality + Complementary Slackness, zero approximations):*
   - Check $\delta^+(U_{46})$: out-degrees on blocks $B_0, \dots, B_4$ are $3+8=11$, $10$, $11$, $3+7=10$, $10$, so $\delta^+(U_{46}) = 10$. Clearly $U_{46}$ is $C_3$-free.
   - Inter-block arc sets $E_i = B_i \times B_{i+1}$ have cardinalities $|E_0| = 80$, $|E_1| = 80$, $|E_2| = 110$, $|E_3| = 77$, $|E_4| = 70$. Assign uniform fractional weight $w_C = \frac{70}{10 \cdot 8 \cdot 10 \cdot 11 \cdot 7}$ to each of the $10 \cdot 8 \cdot 10 \cdot 11 \cdot 7$ directed 5-cycles traversing $(B_0, B_1, B_2, B_3, B_4)$. Each arc $e \in E_i$ receives total dual load $y_e = \frac{70}{|E_i|}$, satisfying $y_e = 1$ on $E_4$ and $y_e < 1$ **strictly** on $E_0 \cup E_1 \cup E_2 \cup E_3$.
   - In **any** linear ordering $\pi$, every directed 5-cycle has $\ge 1$ backward arc, so the inter-block backward count satisfies
     $$|B_\pi^{\text{inter}}| = \sum_{e \in B_\pi^{\text{inter}}} 1 \;\ge\; \sum_{e \in B_\pi^{\text{inter}}} y_e \;\ge\; \sum_C w_C = 70.$$
     Adding the internal minimums $\beta(C_{10}^{1,2,3}) = 6$ and $\beta(C_{11}^{1,2,3}) = 6$ gives $\beta(U_{46}) \ge 70 + 6 + 6 = 82$, achieved by $(B_0, B_1, B_2, B_3, B_4)$.
   - By complementary slackness, because $y_e < 1$ strictly on $E_0 \cup E_1 \cup E_2 \cup E_3$, **every** median order $\pi$ of $U_{46}$ has **zero** backward arcs in $E_0 \cup E_1 \cup E_2 \cup E_3$, forcing $B_0 < B_1 < B_2 < B_3 < B_4$ contiguously. Hence **every** median order has $v_n \in B_4 = I_7$, with $d^+(v_n) = 10$, $d^-(v_n) = 11$, $s(v_n) = |B_1| = 8$, and:
     $$d^+(v_n) + d^-(v_n) + s(v_n) = 29 \;<\; 30 = 3\,\delta^+(U_{46}). \quad \square$$
4. **Barrier Against Extending Theorem 2 via Acyclic $O(v_n)$ (Even on Modular-Prime Digraphs!):**
   - On $C_4^{\otimes k}$ ($n = 4^k, d = (n-1)/3$), **every** vertex $v \in V$ satisfies $\delta^+(D[O(v)]) = \frac{d - 1}{4} = \Omega(n)$ (and $\operatorname{depth}_B(\pi) = 2^k - 1 = \sqrt{n} - 1 \to \infty$), so single-$u \in O(v_n)$ bounds fail linearly in $n$.
   - Even after eliminating all modules (Theorem 6), deleting the 4 arcs $\{(0,4), (4,8), (8,12), (13,0)\}$ from $C_4[C_4]$ yields a **modular-prime** $C_3$-free 16-vertex digraph (`verify_median_css.py`, Section 6: `prime=True`, exact $\beta = 18$) whose optimal feed vertices $v_n \in \{14, 15\}$ still have cyclic $O(v_n)$ containing $C_4$.

*(Why `CH(3)` still survives on $E_{14}, M_{16}, U_{46}$: on all three graphs, $|G(v_n)|$ exceeds $s(v_n)$ via vertices in $G(v_n) \setminus O^2(v_n)$ — specifically $O^3(v_n)$ and non-neighbors inside $v_n$'s own block. Thus, unlike tournaments where $O^2(v_n)$ alone accounts for all needed vertices, $C_3$-free feed-vertex proofs cannot restrict to $O^2(v_n)$!)*

---

## 5. Angle 4 — Concise Reality Check: Hermitian Adjacency $H_{\pi/3}$ & $\mathbb{F}_2/\mathbb{F}_3$ Ranks

For any oriented graph $D = (V, A)$ and angle $\theta \in \mathbb{R}$, define the Hermitian adjacency matrix $H_\theta = e^{i\theta} A + e^{-i\theta} A^T$.

### Proposition 5.1 (`PROVED` + `BARRIER` — Exact Cubic Trace Identity & Spectral Indistinguishability)
1. **Exact Cubic Trace Identity (`PROVED`):** For every oriented graph $D$ and every $\theta \in \mathbb{R}$,
   $$\operatorname{tr}(H_\theta^2) = 2\, e(D), \qquad \operatorname{tr}(H_\theta^3) = 6 \cos(\theta)\, \#(TT) + 6 \cos(3\theta)\, \#(C_3).$$
   In particular, at $\theta = \pi / 3$,
   $$\operatorname{tr}(H_{\pi/3}^3) = 3\, \#(TT) - 6\, \#(C_3),$$
   so every $C_3$-free oriented graph obeys $\operatorname{tr}(H_{\pi/3}^3) = 3\,\#(TT) \ge 0$ (and $\frac{1}{n}\mathbf{1}^* H_{\pi/3} \mathbf{1} = \frac{e(D)}{n} \ge \delta^+(D)$).
   *Proof:* Each transitive triangle $u \to v \to w$, $u \to w$ contributes 3 closed 3-walks of weight $e^{i\theta} e^{i\theta} e^{-i\theta} = e^{i\theta}$ and 3 reverse walks of weight $e^{-i\theta}$, summing to $6\cos(\theta)$. Each directed $C_3$ contributes 3 walks of weight $e^{3i\theta}$ and 3 of weight $e^{-3i\theta}$, summing to $6\cos(3\theta)$. $\square$
2. **Spectral Barrier (`BARRIER`):** Neither the low moments of $H_{\pi/3}$ nor its limiting spectrum can separate $d/n = 1/3$ from $d/n < 1/3$:
   - On the $C_3$-containing circulant $C_{15}^{1..5}$ ($n = 15, d = 5, \#(C_3) = 5, \#(TT) = 150$), $\operatorname{tr}(H_{\pi/3}^3) = 3(150) - 6(5) = +420 \gg 0$ (`verify_median_css.py`, Section 7).
   - Asymptotically as $d \to \infty$, $C_{3d}^{1..d}$ (violating `CH(3)`, with $C_3$ density $O(1/n^2) \to 0$) and $C_{3d+1}^{1..d}$ ($C_3$-free) share the **identical** limiting eigenvalue distribution for $H_\theta$ at every $\theta$ (e.g., $\lambda_{\max}(H_{\pi/3})/n \to \frac{\sqrt{3}}{\pi} \approx 0.55133$ on both, compared to $\frac{\sqrt{3}}{4} + \frac{1}{12} \approx 0.51635$ on $C_4^{\otimes k}$).
   - Moreover, every matrix-trace functional $\operatorname{tr}(H_{\theta_1} \cdots H_{\theta_k})$ for $k \le 6$ is a linear combination of closed-walk densities on $\le 6$ vertices, hence already subsumed by the blocked $n = 6$ Flag Algebra relaxation.
3. **$\mathbb{F}_2 / \mathbb{F}_3$ Algebraic Rank Check (`BARRIER`):** Exact Gaussian elimination over $\mathbb{F}_2$ and $\mathbb{F}_3$ (`verify_median_css.py`, Section 7) shows no uniform rank separation on $A$ or $I \pm A$ between $C_3$-free extremizers ($C_4, C_7^{1,2}, C_{10}^{1..3}, C_{13}^{1..4}, C_4[C_4]$) and $C_3$-containing circulants ($C_{3d}^{1..d}$). The only rank drops on $C_{3d}^{1..d}$ ($n - (d-1)$) arise trivially from $d \mid 3d$ vanishing the $d-1$ circulant Fourier modes $k \equiv 0 \pmod 3$.

---

## 6. Synthesis: What Actually Works vs. What Is Blocked, and the Sharpest Open Path

This investigation cleanly separates genuine new leverage from dead ends inside the Global Median-Order / CSS / Discrete-Induction paradigm:

1. **Three Proved Dead-End Walls (Do Not Re-Try):**
   - **Pure CSS / Cut-CSS + Median-Order Optimalities without pointwise $F^2 \cap B^T = \emptyset$:** Provably capped at $\delta^+/n < \frac{\sqrt{3}-1}{2} \approx 0.366025$ (Barrier B1, $C_n^{1..d}$).
   - **Adding Global Cardinality Consequences of $F^2 \cap B^T = \emptyset$ (`|B| + |supp(F²)| <= C(n-1,2)`):** Still provably defeated at $d = n/3$ by $H_m$ (Barrier B2).
   - **Direct Tournament-Style Havet–Thomassé SNC at the Feed Vertex $v_n$ (`s(v_n) >= delta^+` or `d^+ + d^- + s >= 3 delta^+`):** Provably false on $C_3$-free digraphs, even Eulerian ($E_{14}$) and even universally across all median orders ($M_{16}, U_{46}$, Barrier B3).
   - **Low-moment Hermitian spectral methods $H_\theta$ & $\mathbb{F}_2/\mathbb{F}_3$ ranks:** Indistinguishable between $C_{3d}^{1..d}$ and $C_{3d+1}^{1..d}$ (Barrier B4).

2. **Two Genuinely Promising Open Directions Inside This Paradigm:**
   - **Direction A (`OPEN` — Depth-Stratified Pointwise $F^2 \cap B^T = \emptyset$ on Modular-Prime Minimal Counterexamples):**
     We proved that **every** minimal weighted counterexample $(D, x)$ is modular-prime (Theorem 6), that `CH(3)` holds in 6 lines whenever $\operatorname{depth}_B(\pi) \le 1$ or $d^+_{B_\pi}(h_0) = 0$ (Theorem 2 — which already kills **all 7/7** of our prime saturated extremizers including `12v 0.9926`!), and that any counterexample must jump strictly above the suffix FAS floor by $\beta(D) \ge \binom{d+1}{2} + (3d - n + 1)$ (Theorem 3) and must contain a directed cycle inside $O(v_n)$ (hence backward paths of length $\ge 2$ with every step of span $\ge 3$ by Theorem 1).
     *Sharpest Open Problem:* Can one induct on $\operatorname{depth}_B(\pi)$ (starting at $\operatorname{depth}_B(\pi) = 2$, $B_\pi^3 = 0$) or combine **Modular-Primeness + Hereditary Interval Optimality + Pointwise $F_\pi^2 \cap B_\pi^T = \emptyset$** on the backward arcs **inside** $O(v_n)$ to force a contradiction when $|G(v_n)| \le d - 1$? Note that unlike $E_{14}, M_{16}, U_{46}$ (where $|G(v_n)|$ was huge and only $s(v_n)$ was small), on a hypothetical $d$-out-regular `CH(3)` counterexample we automatically have the **stronger** constraint $|G(v_n)| \le d - 1$ (not merely $s(v_n) \le d - 1$)!
   - **Direction B (`CONJECTURED-PROMISING` — Proving Cut-CSS to Settle the Open Chudnovsky–Seymour–Sullivan Conjecture):**
     Independent of `CH(3)`, **Conjecture 1 (Cut-CSS)** (`e(B -> A) <= ½ g(A, B)`) is a clean, self-contained strengthening of the famous open CSS Conjecture ($\beta \le \frac{1}{2}\gamma$), verified with zero counterexamples exhaustively for $n \le 8$ and across 306 unweighted/weighted stress tests.
