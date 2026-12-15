# Residual Local-Triangle Flow and Eulerian Second-Neighborhood Notes

Research checkpoint recording the proved reductions, base cases, and certified counterexamples for the stationary-walk second-neighborhood route to literal `CH(3)`. All proofs below are currently on paper unless linked to existing Lean modules. **Full literal `CH(3)` remains open.**

---

## 1. Stationary-Walk Target (`Target C`) and 1-Line Bridge to `CH(3)`

**Update.** [PeriodFour](PeriodFour.md) refutes Target C for a family
of strongly connected 3-free graphs of order $3r+4$. In particular
the universal supplies for `res_bwd_tri`, `bwd_tri_only`, `MFTC` and
`MFTC2` are false. The successful tests below are historical. The
conditional implications and the restricted positive results still hold.

Let $D = (V, A)$ be a strongly connected $r$-out-regular oriented digraph ($r \ge 1$), and let $\alpha \in \Delta(V)$ be the unique stationary distribution of the uniform outgoing random walk $P_{uv} = \frac{1}{r}[u \to v]$, satisfying
$$r \alpha_v \;=\; \sum_{u \in I_D(v)} \alpha_u \qquad (\forall v \in V).$$

**Target C (`Stationary-Walk V1_min`):**
$$\sum_{v \in V} \alpha_v \Bigl(d^-_D(v) + |N_2^+(v)|\Bigr) \;\ge\; 2r.$$

- **1-line implication to literal `CH(3)`:** If $D$ is 3-free, then for every vertex $v$ the sets $\{v\}, O_D(v), I_D(v), N_2^+(v)$ are pairwise disjoint, so Target C yields a vertex $v$ with $d^-_D(v) + |N_2^+(v)| \ge 2r$, hence $|V| \ge 1 + r + 2r = 3r + 1$.
- **Proved Theorem J (3-line Jensen):** With circulation $\mu_{uv} = \frac{\alpha_u}{r}[u \to v]$,
  $$\sum_{v \in V} \alpha_v\bigl(d^-_D(v) - r\bigr) \;=\; r \sum_{u \to v} \mu_{uv} \left(\frac{\alpha_v}{\alpha_u} - 1 - \ln\frac{\alpha_v}{\alpha_u}\right) \;\ge\; 0.$$
- **Empirical status:** Zero violations across 55,000+ discrete tests and 2,500+ continuum block-graph tests ($m \le 12$), including all 3-free and oriented witnesses below.

---

## 2. Exact Lossless Canonical Flow Reduction (`bwd_tri_only` $\to$ `res_bwd_tri`)

Consider the bipartite local flow problem **`local_tri_thin`** on $D$ (and its column-decoupled restriction **`bwd_tri_only`**):
- **Left supply:** each arc $(u \to v) \in A$ has supply $2\alpha_u$ (total $2r$).
- **Right capacity:** each arc $(a \to c) \in A$ has capacity $\alpha_c$ (total $\sum_c \alpha_c d^-(c)$), and each pair $(a, c) \in N_2(D)$ has capacity $\alpha_a$ (total $\sum_a \alpha_a |N_2^+(a)|$).
- **Allowed edges (`bwd_tri_only`):** $(u \to v)$ may route to self $(u \to v) \in A$, backward transitive-triangle companion $(x \to v) \in A$ ($x \to u \to v, x \to v$), backward $(x, v) \in N_2$ ($x \to u$), and forward $(u, w) \in N_2$ ($v \to w$). (`local_tri_thin` also allows forward transitive-triangle companion $(u \to w) \in A$.)

### Theorem (`f_BWD` Lossless Canonical Half-Flow, proved for all $r \ge 1$)
Define the explicit closed-form flow $f_{\text{BWD}}$:
- Send $s_0(u, v) := \frac{1}{r}\alpha(I_u \cap I_v)$ from $(u \to v)$ to self $(u \to v) \in A$.
- Send $b_0(x, u, v) := \frac{\alpha_x}{r}$ from $(u \to v)$ to $(x, v) \in N_2(D)$ for every $x \in I_u \setminus (I_v \cup \{v\})$.

Then:
1. Total flow leaving $(u \to v)$ is $\frac{1}{r}\alpha(I_u \cap I_v) + \frac{1}{r}\alpha(I_u \setminus I_v) = \frac{1}{r}\alpha(I_u) = \alpha_u$ (exact half of $2\alpha_u$).
2. Every capacity is respected: $s_0(a, c) \le \frac{1}{r}\alpha(I_c) = \alpha_c$, and total flow entering $(a, c) \in N_2(D)$ is $\frac{|O_a \cap I_c|}{r}\alpha_a \le \alpha_a$.
3. Subtracting $f_{\text{BWD}}$ yields the **100% lossless residual flow problem `res_bwd_tri`**:
   - Remaining supply on $(u \to v) \in A$: $\alpha_u$ (an exact weighted Eulerian circulation of total mass $r$).
   - Remaining capacity on $(a \to c) \in A$: $c_{\text{res}}(a \to c) = \frac{1}{r}\alpha(I_c \setminus I_a) \ge 0$.
   - Remaining capacity on $(a, c) \in N_2(D)$: $c_{\text{res}}(a, c) = \frac{|O_a \setminus I_c|}{r}\alpha_a \ge 0$.
   - Total residual surplus equals exact Target C:
     $$\sum_{A} c_{\text{res}} + \sum_{N_2} c_{\text{res}} - \sum_{A} \alpha_u \;=\; \sum_{v \in V} \alpha_v\bigl(d^-(v) + |N_2^+(v)| - 2r\bigr).$$
4. **Immediate 1-line corollary:** Every $r$-regular transitive-triangle-free oriented digraph satisfies $c_{\text{res}}(u \to v) = \alpha_u$ on self-arcs alone, closing `res_bwd_tri` and Target C immediately.

### Theorem BWD (Unconditional Column Hall Bound, proved for all $r \ge 1$)
For any $S \subseteq A$ and any $v \in V$, let $Y_v := S^-(v)$ and $B_v := (Y_v \cup I_D(Y_v)) \cap I_v$. Then
$$\alpha_v |B_v| + \sum_{x \in I_D(Y_v) \setminus I_v} \alpha_x \;\ge\; \sum_{u \in Y_v} \alpha_u.$$

*Proof:* If $|Y_v| > r$, then $Y_v \subseteq I_v \implies r\alpha_v \ge \alpha(Y_v)$, so $\alpha_v |B_v| \ge |Y_v|\alpha_v > \alpha(Y_v)$. If $1 \le |Y_v| \le r$, set $P_v = \alpha(I_D(Y_v) \cap I_v) \le r\alpha_v$ and $Q_v = \alpha(I_D(Y_v) \setminus I_v)$; then $\alpha_v |B_v| + Q_v \ge \frac{|Y_v|}{r}(P_v + Q_v) \ge \frac{|Y_v|}{r}\max_{u \in Y_v} r\alpha_u \ge \alpha(Y_v)$. $\square$

### Numerical verification of `res_bwd_tri`
- Exact `0.000000` shortfall across `83/83` finite strongly connected oriented and 3-free graphs, including the 80-vertex 20-out-regular 3-free graph below (`res_bwd_tri = 0.000000`, Target C $= +2.745$), `A6`, `Ring3_C4_E3`, `B22_reg7`, `C7(1,2)`, `C10(1,2,3)`, and a 41-vertex 5-regular 3-free graph.
- Dropping `bwd_N2` from the residual fails both on 3-free non-regular graphs and on an explicit 11-vertex 5-regular 3-free DAG gadget ($I_v = \{u_1,\dots,u_4 \to u_5\} \to v$ at $S = I_v \times \{v\}$: $4.6 < 5.0$, whereas `res_bwd_tri` gives $5.4 > 5.0$).

---

## 3. Eulerian Unification and Proved Step-1 Core Theorems

On any **Eulerian** oriented digraph $D$ ($d^+(v) = d^-(v) = d_v$ for all $v \in V$), the following hierarchy generalizes the $r$-regular specialization of `local_tri_thin` / Target C without regularity:

1. **Eulerian `Q`:** $\rho\bigl(\mathrm{diag}(|N_2^+|^{-1}) A\bigr) \le 1$.
2. **Eulerian `Geom-A`:** $\sum_{v \in V} d_v \ln(|N_2^+(v)| / d_v) \ge 0$ (3-line consequence of Eulerian `Q` via stationary distribution $\pi_v = d_v / |A|$ and Jensen).
3. **Eulerian `Target A`:** $\sum_{v \in V} |N_2^+(v)| \ge |A(D)|$ (1-line consequence of Eulerian `Geom-A`).
4. **Eulerian `(H1-Eul)` (`local_tri_thin`):** On 3-free Eulerian $D$, $|\mathrm{supp}(M + MA + AM)| \ge 2|\mathrm{supp}(M)|$ for all $0 \le M \le A$.

- **Verification:** Zero violations across 53,488+ Eulerian tests (2,400 finite non-regular Eulerian graphs $n = 7..18$, 44,440 dense continuum non-regular Eulerian blowups $m = 5..9$, and 21,648+ continuum $r$-regular blowups $m = 6..10$), with exact $\rho(Q) = 1$ on tight 4-block rings $E_a \to T_M \to E_a' \to T_M'$.
- **Proved base cases:**
  - **All $r \in \{1, 2, 3\}$ oriented $r$-regular AND all $r = 4$ 3-free $r$-regular digraphs:** Explicit 2-valued Perron witness $y_v = 1$ on $T = \bigcup_{|N_2^+(u)| = r-1} O_u$ and $y_v = \frac{r}{r-1}$ outside $T$ proves $Qy \le y$, closing `Q-reg`, `Geom-A`, and `Target A`.
  - **Conjecture M (`Theorem M3`):** Local 2-path matching $\mathcal{D}_0 \hookrightarrow \mathcal{P}_2$ proved for all $r \in \{1, 2, 3\}$ $r$-regular oriented digraphs, all stars, all single block-arcs, and all $N^+(S) \cap N^-(S) = \emptyset$ subsets.
  - **All $n = 2r + 2$ $r$-regular oriented digraphs:** $|N_2^+(u)| \ge r$ pointwise.
  - **Zero-slack max-eigenvector inequality for Eulerian `Q`:** For any Perron vector $y > 0$ with $y_{u^*} = \max y = 1$, $A = O_{u^*}$, $B = N_2^+(u^*)$, $\rho(Q) > 1$ forces
    $$\sum_{v \in A} \bigl(|N_2^+(v)| - d^-_A(v)\bigr) y_v \;<\; \sum_{w \in B} d^-_A(w) y_w \;\le\; e(A \to B).$$
  - **Symmetric 2-path strengthening (`sym_2path`):** Proved in 3 lines for all bicliques $S = X \times Y \subseteq A$ via AM-GM; `0.000000` shortfall across `36/36` tested finite $r$-regular graphs.

---

## 4. Certified Counterexamples Eliminating False Shortcuts

Keep these exact witnesses in mind so none of the refuted strengthenings are re-attempted:

1. **Refuted: Non-Eulerian $r$-out-regular `Conjecture Q`, `Geom-K`, and `Conjecture K` ($\sum \alpha_v |N_2^+(v)| \ge r$).**
   - **6-block oriented family `A6`:** $0 \to \{1, 4\}, 1 \to \{2, 5\}, 2 \to \{0, 3\}, 3 \to \{1, 4\}, 4 \to \{1, 5\}, 5 \to \{0, 2\}$ with internal regular circulants of degrees $m, 4m, 2m, m, 0, 0$.
   - **Explicit finite witness (`m=1, r=50, n=143`, block sizes `[45, 9, 5, 3, 40, 41]`):** $\rho(Q) = 1.002669 > 1$, $\mathrm{geom}_K = -0.002578 < 0$, $\sum \alpha_v |N_2^+(v)| - r = -0.083844 < 0$. On the same graph, Theorem J $= +2.839553$ and Target C $= +2.755709 > 0$ (the transitive triangle $0 \to 4 \to 1$ causes the $N_2^+$ dip while generating $5\times$ larger Bregman surplus at block $1$).
   - Spectral relaxations $\rho(\mathrm{diag}(\frac{2}{d^- + |N_2^+|}) A) \le 1$ and $\rho(\mathrm{diag}(\frac{1}{\sqrt{d^-|N_2^+|}}) A) \le 1$ also fail on continuum $m = 6$ ($1.001271$, $1.001550$).

2. **Refuted: Unconstrained weighted `EqW` ($\forall w \ge 0,\; \exists v,\; w(N_2^+(v)) + w(I_v) \ge 2 w(O_v)$), even on 3-free graphs.**
   - **Explicit 13-vertex 3-free witness:** row masks `(7056, 8, 7088, 1125, 2818, 7057, 4916, 2, 2690, 2178, 4436, 130, 18)` (from `check_degree_product.py:ce`) with exact integer blowup weights `w = (195, 2262, 382, 2580, 687, 523, 531, 255, 489, 177, 843, 177, 899)` (total $N = 10000$, non-out-regular): every vertex satisfies $w(N_2^+(v)) + w(I_v) - 2 w(O_v) \in \{-3, -2, -1\} < 0$.

3. **Refuted: `VarA` (`DUAL-SNC-REG`: $\exists p \in \mathcal{P}_{\text{SNC}}(D),\; \sum p_v d^-(v) \ge r$) and `VarA-Delta`, even on strongly connected $r$-out-regular 3-free graphs.**
   - **Explicit 80-vertex, 20-out-regular, strongly connected, 3-free witness:** blow up the 13-vertex 3-free graph `ce` above by block sizes `(1, 20, 1, 20, 1, 1, 2, 1, 1, 1, 15, 1, 15)` and cyclically trim the 26 excess arcs entering the large blocks `{1, 3, 10, 12}` to exact out-degree $r = 20$. Then $\max_{p \in \mathcal{P}_{\text{SNC}}} \sum p_v d^-(v) = 16.75 < 20$ (gap $-3.25$). On the same 80-vertex graph, Target C $= +2.7881$, `bwd_tri_only` shortfall $= 0.000000$, and `res_bwd_tri` shortfall $= 0.000000$.

4. **Refuted: Fixed-radius local averaging for `Target A` and pointwise $\Phi^+(u) \ge 0$.**
   - Explicit 41-vertex, 5-regular, 3-free, strongly connected graph violates 2-step local averaging $\mathcal{L}(u_0) = -0.2000 < 0$ (while $\rho(Q) = 0.796984 < 1$).
   - Explicit 3-free $r = 7$ DAG gadget violates $\Phi^+(u) = \sum_{y \in O_u} |N_2^-(y) \setminus I_u| - e(O_u) \ge 0$ ($\Phi^+(u) = -4$).

---

## 5. Next Steps When Resuming

1. **Prove Eulerian `Q` / Eulerian `Target A` (Step 1 core)** using Eulerian cycle deletion, vertex splitting, and the zero-slack max-eigenvector identity (and/or the `sym_2path` LP dual).
2. Restrict any proposed lift to a class that excludes the [period-four obstruction](PeriodFour.md). The residual supply being Eulerian is insufficient.
3. Formalize `f_BWD`, `Theorem BWD`, and the proved base cases (`r <= 3` oriented and `r = 4` 3-free `Q-reg`) in Lean once the all-$r$ proof architecture closes.
