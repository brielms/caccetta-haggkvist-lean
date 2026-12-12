# Prime-Reduced Deficit Non-Edge Program (`DEFICIT-FDN`) and Fractional Domination Bridge

[Two prices for fractional domination](DomPrices.md) proves the strict floor three on every nonempty 4-free graph, proves the floor three on `dan27_rev`, and gives a graph-only LP sufficient for the remaining all-cutoff problem.

**Update.** [The Seymour cap at a minimum](SeymourCap.md) gives an exact KKT counterexample to the pointwise cap in (5) and an 80-vertex prime obstruction to the degree-two certificate. The implication in (5) remains valid. [SeymourMinimum.lean](DirectCH/SeymourMinimum.lean) reduces literal CH to a single multiplier-weighted cap at positive global minima below the target. Existence of that certificate remains open.

This guide accompanies [`DirectCH/FracDomNonedge.lean`](DirectCH/FracDomNonedge.lean) and the exact/LP check script [`check_frac_dom_nonedge.py`](check_frac_dom_nonedge.py). It directly bridges the proved weighted non-edge floor $w^\top E w > \tfrac{5}{2} r^2$ in [`AdaptiveDensity.md`](AdaptiveDensity.md) to the exact Caccetta–Häggkvist threshold $q(q-2)$ (i.e., $3$ at $q = 3$, $8$ at $q = 4$, $15$ at $q = 5$) via an unconstrained, modular-substitution-closed $C^1$ functional.

## 1. The Master Targets (`DEFICIT-FDN(q)` and `FRAC-DOM-NONEDGE(q)`)

Let $D = (V, A)$ be a finite $q$-free digraph ($q \ge 3$), with adjacency matrix $A$ ($A_{uv} = 1$ iff $u \to v$) and symmetric zero-diagonal non-edge indicator $E$ ($E_{uv} = 1$ iff $u \neq v$, $u \not\to v$, $v \not\to u$). Write $C_q := q(q-2)$.

1. **`DEFICIT-FDN(q)`** (`DeficitFDN q D`): for every $x \in \mathbb{R}_{\ge 0}^V$,
   $$F_q(D, x) := x^\top E x + q(q-2) \sum_{v \in V} \bigl(1 - (A^\top x)_v\bigr)_+^2 \;\ge\; q(q-2). \tag{1}$$
2. **`FRAC-DOM-NONEDGE(q)`** (`FracDomNonedge q D`): for every $x \in \mathbb{R}_{\ge 0}^V$ with $A^\top x \ge \mathbf{1}$,
   $$x^\top E x \;\ge\; q(q-2). \tag{2}$$
   *(Equivalently, on $D^{\mathrm{rev}}$ in the notation of [`AdaptiveDensity.md`](AdaptiveDensity.md): $(Aw)_i \ge 1 \implies w^\top E w \ge 3$, upgrading the proved $\frac{5}{2}$ to the exact `CH(3)` threshold $3$.)*
3. **`ONE-VEC-CH(q)`** (`OneVecCH q D`): for every probability distribution $p \in \Delta(V)$ and $c \le \min_v (A^\top p)_v$,
   $$p^\top A p + \tfrac{1}{2}\|p\|_2^2 + (q-2) c \;\le\; \frac{q-1}{q}. \tag{3}$$

### Proved Reductions in `FracDomNonedge.lean`

- **`fracDomNonedge_of_deficitFDN` & `fracDomNonedge_sharp_of_deficitFDN`:** (1) implies (2) immediately, and applying (1) to $t x$ ($t \in (0,1)$) yields the **sharp finite-$n$ bound**
  $$A^\top x \ge \mathbf{1} \;\Longrightarrow\; x^\top E x \;\ge\; q(q-2)\,\frac{n}{n-1}, \tag{4}$$
  which is exact on every tight interval circulant $C_{qk+1}(1,\dots,k)$ and every iterated blowup $C_4^{\circ k}$, and recovers exact finite-$n$ $\delta^- \le (n-1)/q$ at uniform $x = \frac{1}{\delta^-}\mathbf{1}$.
- **`oneVecCH_of_fracDomNonedge`:** (2) implies (3) in one line via $(q-2)(1 - qc)^2 \ge 0$ and the orientation partition $1 = \|p\|_2^2 + 2 p^\top A p + p^\top E p$.
- **`literal_CH_of_fracDomNonedge` & `literal_CH_of_deficitFDN`:** Either (2) or (1) implies **full strict literal `CH.CaccettaHaggkvistConjecture`** for every $q \ge 2$ in 3 lines without any $D[D]$ blowup: on $D^{\mathrm{rev}}$ with $\delta^- \ge r$, plug $x = \frac{1}{r}\mathbf{1}$ into $n^2 = n + 2|A| + x^\top E x \cdot r^2 \ge n + 2nr + q(q-2)r^2$, giving $(n-r)^2 \ge n + ((q-1)r)^2 > ((q-1)r)^2$ and hence $n \ge qr + 1$.

## 2. Structural Closures of `DEFICIT-FDN(q)` (Prime Reduction!)

Unlike the constrained program (2) (whose hard constraint $A^\top x \ge \mathbf{1}$ does not factor cleanly across modules) and unlike degree-2 SPN/DNN relaxations (which fail at level-3 blowups $C_4[C_4[C_4]]$), the unconstrained $C^1$ functional $F_q$ obeys four exact closures proved in `FracDomNonedge.lean`:

1. **Exact Modular Substitution Closure (`deficitFDN_subst`):** If `DeficitFDN q D₀` and `DeficitFDN q H` hold, then `DeficitFDN q (substAdj D₀ x₀ H)` holds.
   *Proof:* Let $X$ aggregate $x|_H$ onto $x_0$, and set $t := (1 - (A_{D_0}^\top X)_{x_0})_+$. Inside the module $H$, every vertex $a \in H$ sees external in-load $(A_{D_0}^\top X)_{x_0}$, so $(1 - (A_D^\top x)_a)_+ = t \cdot (1 - (A_H^\top (x|_H / t))_a)_+$ when $t > 0$. Scaling `DeficitFDN q H` by $t^2$ yields $x|_H^\top E_H x|_H + C_q \sum_{a \in H} (1 - (A_D^\top x)_a)_+^2 \ge C_q t^2$, which replaces the $x_0$ deficit term of $D_0$ with zero loss!
   **Consequence:** Any minimal counterexample to `DEFICIT-FDN(q)` is **prime** (no nontrivial modules, no twins), eliminating all composite blowups $C_4[C_4[C_4]]$ and $C_4[C_k, C_k, T_m, T_m]$.
2. **Arbitrary One-Way Cut Closure (`deficitFDN_oneWayCut`):** If $P \subseteq V$ receives no arcs from $V \setminus P$, then `DeficitFDN q D[P]` implies `DeficitFDN q D`. Hence a minimal counterexample is **strongly connected**.
3. **Edge Monotonicity (`deficitFDN_mono`):** Adding arcs only decreases $F_q$. Hence a minimal counterexample is **maximal $q$-free** (at $q=3$, every non-edge is a two-way linked pair: $E = N_2 = N_2^\top$).
4. **Support Minimality (`deficitFDN_support_mono`):** Deleting any vertex with $x_z = 0$ only decreases $F_q$. Hence a minimal counterexample attains its minimum at strictly positive $x^* > 0$, satisfying the exact $C^1$ Euler–Lagrange equation
   $$E x^* = C_q A d^*, \qquad d^*_v := \bigl(1 - (A^\top x^*)_v\bigr)_+, \qquad F_q(D, x^*) = C_q \sum_{v \in V} d^*_v < C_q.$$
5. **Exact Vertex-Deletion Linear Cancellation (`deficitFDN_vertex_delete_cancel`):** At any vertex $w$ where $(E x)_w = C_q (A d)_w$, deleting $w$ cancels the linear term $-2 x_w (E x)_w + 2 C_q x_w (A d)_w = 0$ identically, giving
   $$F_q(D - w, x_{-w}) - F_q(D, x) \;\le\; C_q |O_w| x_w^2 - C_q d_w^2.$$

## 3. KKT Bridges for Crossing $\frac{5}{2} \to 3$ (`SEYMOUR-IN-U*(q)` and `z = x + μ`)

At any KKT pair $(x, \mu)$ of (2) — the exact same system $E x = A \mu$, $A^\top x \ge \mathbf{1}$, $\mu_w > 0 \implies (A^\top x)_w = 1$, $V^* = x^\top E x = \sum_w \mu_w$ used by `GapMultiplier` in [`AdaptiveDensity.md`](AdaptiveDensity.md) (on $D^{\mathrm{rev}}$) — `FracDomNonedge.lean` proves two structural bridges:

- **3-Line `SEYMOUR-IN-U*(q)` Bridge (`fracDomNonedge_of_seymourDual`):** If there exists $\sigma \in \Delta(V)$ satisfying
  $$E \sigma \;\ge\; (q - 2) A \sigma \quad \text{on } V \qquad \text{and} \qquad (A^\top \sigma)_w \;\le\; \frac{1}{q} \quad \forall w \in \operatorname{supp}(\mu), \tag{5}$$
  then $V^* = x^\top E x \ge q(q-2)$ immediately via
  $$q - 2 \;\le\; (q-2)\,\sigma^\top A^\top x \;\le\; x^\top E \sigma \;=\; \sigma^\top E x \;=\; \sigma^\top A \mu \;=\; \mu^\top A^\top \sigma \;\le\; \frac{V^*}{q}.$$
  At $q = 3$, the Seymour cone $\{\sigma \in \Delta(V) : E\sigma \ge A\sigma\}$ is **always nonempty** by proved weighted Seymour (`N_2 \le E` on every 3-free digraph). Empirically, (5) passed **119/119** exact-KKT 3-free tests (including `dan10`, `mixed13`, `dan27`, `C4[C10,C10,T6,T6]`, and 80+ strongly connected maximal 3-free graphs) and **52/52** exact-KKT 4-free tests!
- **5-Line $z = x + \mu$ Equalization Theorem (`fracDomNonedge_z_equalized_bound`):** If $V^* < q(q-2)$ and $x \neq 0$, then setting $z := x + \mu$ (mass $M + V^*$) gives $x_v + (Az)_v + (A^\top x)_v = M$ everywhere (so $x_w + (Az)_w = M - 1$ on every tight vertex $w$) AND
  $$\frac{M + V^*}{q} \;<\; M - 1.$$
  In particular, if $\operatorname{supp}(\mu) = V$ (every vertex tight), then $z$ violates weighted `CH(q)` at every single vertex!

## 4. Unconditional 6-Line Closure of `ONE-VEC-CH(3)` on ALL 4-Free Digraphs

`fourFree_oneVecCH_q3_sharp` and `oneVecCH_q3_of_fourFree` prove unconditionally that every finite 4-free digraph (`IsQFree D 4`) satisfies the sharpened bound
$$c + \tfrac{1}{6}\|p\|_2^2 \;\le\; \tfrac{1}{6} + \tfrac{1}{3} p^\top E p \;\le\; \tfrac{1}{6} + \tfrac{1}{2} p^\top E p \qquad \bigl(\forall p \in \Delta(V),\; c \le \min_v (A^\top p)_v\bigr),$$
using only a 5-line self-contained proof of weighted `CH(3)` on 4-free digraphs (`weighted_CH3_of_fourFree`) applied inside each in-neighborhood $D[I_v]^{\mathrm{rev}}$, plus the disjointness of strict reverse two-paths $N_2^\top$ and $N_2$ inside $E$ on 4-free digraphs.

## 5. Known Dead Ends Around This Program (Do Not Retry)

1. **Setting $v = w$ ($c = 1$) in `AdaptiveDensity` / `MIN-IN-QUAD(3)` ($W \le G \iff p^\top E p \ge \min (A^\top p)$):** FALSE on $C_4[C_\infty, C_\infty, T_\infty, T_\infty]$ ($p = (\frac{6}{31}, \frac{9}{31}, \frac{9}{31}, \frac{7}{31})$ gives $p^\top E p = \frac{273}{961} < \frac{279}{961} = c$, and finite `rand_max3_n15_4[T2]` hits `1.0141 > 1`).
2. **Global degree-2 SPN/DNN without prime reduction (`E + (1/3)J = WAᵀ + AWᵀ + S + N`):** Passes up to level-2 blowups (`C4[C4]`), but FAILS at level-3 on `C4[C4[C4]]` ($n = 64$: `0.97383 < 1`, limit `41/43`; full degree-2 SPN `2.8346 < 3`). Prime reduction via `deficitFDN_subst` is mandatory before any SDP/SPN certificate.
3. **Unconstrained $\tau(V) \le 1/3$ in (5) without using KKT $E x^* = A\mu^*$:** Fails on 30/31 random strongly connected maximal 3-free graphs and on an 8-vertex subgraph of `dan27` (`7/16 > 1/3`). Any proof of `SEYMOUR-IN-U*(3)` must use the KKT coupling $E x^* = A\mu^*$.
4. **Black-box CSS / feedback-arc bounds:** Proved CSS ($\beta \le \frac{1}{2} p^\top E p$) yields only $x^\top E x \ge 1$; even the open CSS conjecture ($\beta \le \frac{1}{4} p^\top E p$) caps at $x^\top E x \ge 2$ (tight on $C_4$, where actual $x^\top E x = 4 > 3$).
