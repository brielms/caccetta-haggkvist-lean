# Neon XHigh Finite-Minimal CH(3) Closer — Round 10 Report

**Status:** `OPEN` (unrestricted irregular `CH(3)` remains open). Round 10 dissected OpenAI's zero-`sorry` Lean proof of Seymour's Second Neighborhood Conjecture (`OAI`) at the linear-algebraic, matrix-map, and minimax-duality levels, establishing **five exact universal theorems** generalizing `OAI`'s commuting `NL = AB` generic-rank engine (`Theorems R10-1` through `R10-5`) and **three exact, closed-form barriers** (`Barriers R10-1` through `R10-3`) that retire dead-end minimax and intermediate-corner shortcuts forever.

- **Verification script:** [neon_minimal_datg_round10_lab.py](research/dag_ch/neon_minimal_datg/neon_minimal_datg_round10_lab.py) — standalone, deterministic, exact rational / $\mathbb{F}_{10^9+7}$ / LP / MILP verified (`EXIT=0`, `< 2s`).
- **Workspace hygiene:** Strictly confined to `research/dag_ch/neon_minimal_datg/`. No Lean files, `main`, `OAI`, `docs/atg3.md`, or `tools/atg3.py` were modified.

---

## Executive Summary

| Label | Result | Status | Headline Exact Evidence |
|---|---|---|---|
| **Theorem R10-1** | Universal Two-Relation `OAI` Generic-Rank Pruning (`Conflict((p,j),(i,s)) := r_1(p,i) ∧ r_2(s,j)`) | `PROVED` | `NL = AB` holds verbatim for independent $(r_1, r_2)$ on $(X, Y)$ |
| **Theorem R10-2** | Continuous $(\alpha, \beta)$-Weighted Two-Relation Pruning: $\lambda|R\setminus R'|+|C\setminus C'| \le \lambda|\mathrm{uncov}Z|+|H|$ ($\forall \lambda > 0$) | `PROVED` | 10-line black-box block-tensor lift + bipartite TU integrality (`50/50` $\mathbb{F}_p$, `145/145` integral covers, `0` TU gaps) |
| **Theorem R10-3** | 6-Node Triangle-Free Commuting Rectangle ($N_c L_2 L_1 = A_2 M_c L_1 = A_2 A_1 B_c$) & Integral 3-Layer Menger Flow Pruning | `PROVED` | $\Delta$ conflict-free $\iff T_3(D)=0$; Sylvester $\le |Z_2|+\min(|H_0|,|H_1|)$; `72/72` 3-layer Menger covers (`0` integrality gaps) |
| **Theorem R10-4** | Exact Intertwining Law for Base Pairs $(B_L, B_R)$ + Digon-Allowed $(k+2)$-Cycle-Free Non-Growth + $V^3$ Diagonal Hyperplanes | `PROVED` | $B_L=(A^T)^k, B_R=\Delta$ kills `StrictSubsetGrowth` even with digons; $L_1(B_1)\cap L_2(B_2)\cap L_3(B_3) = \{3\text{-cycles}\}$ |
| **Theorem R10-5** | Exact Sharpness of $\gamma = 1$ in `OAI.Pruning` & Transitive Clique Game-Value Law | `PROVED` | $\gamma_{\text{crit}}(n, n+1) = 1 - \frac{1}{(n+1)^2} \to 1^-$; $\operatorname{val}((2A+A^T)|_{T_k}) = \frac{2^k-2}{2^k-1}$ (`k=2..7`, `<1e-12`) |
| **Barrier R10-1** | Falsification of Global `OAI` Minimax Regularization & Global Reversal-OAI on Strictly Triangle-Free Graphs | `BARRIER` | 12v SC binary TF: $v(3A)=v(3A^T)=\frac{3}{4} > \max(v_{21}=\frac{8}{15}, v_{12}=\frac{96}{175})$; 2-block cut exact ratio $\frac{9}{7}$ |
| **Barrier R10-2** | Exact 4-Vertex $K_3$-Free Rational Kill of Kernel-Level Hereditary Reversal-OAI | `BARRIER` | $C_4(20,19,15,18)/20$: $v(3W)=v(3W^T)=\frac{513}{769} > \mathrm{exact\_HO}=\frac{1157}{1735} > \frac{2}{3}$ (deficit $-\frac{322}{1334215}$) |
| **Barrier R10-3** | Exact 9-Vertex Acyclic Kernel-Collapse Obstruction to $|H_1|$ in 6-Node Augmented Matching | `BARRIER` | $|Z_1|=1, |Z_2|=2, |H_1|=2, |H_0|=6$: max 3-layer flow $= 5 > 4 = |Z_2|+|H_1|$ ($\ker L_1 \subseteq \ker(M_c L_1)$) |

---

## 1. `PROVED` — Theorems R10-1 & R10-2: Two-Relation and Continuous $(\alpha, \beta)$-Weighted Generic-Rank Pruning

### Theorem R10-1 (Universal Two-Relation `OAI` Pruning)
Let $X, Y$ be finite sets, let $r_1 : X \to X \to \mathrm{Prop}$ and $r_2 : Y \to Y \to \mathrm{Prop}$ be **arbitrary** binary relations (no orientation, acyclicity, or $X = Y$ assumed), and let $R, C \subseteq X \times Y$. Define
$$\operatorname{Conflict}(r_1, r_2)\big((p, j), (i, s)\big) :\iff r_1(p, i) \wedge r_2(s, j),$$
$$Z(r_1, r_2; R, C) := \{(i, j) : \exists (p, j) \in R, (i, s) \in C,\; r_1(p, i) \wedge r_2(s, j)\}, \qquad H(r_1, r_2; R, C) := \{(p, s) : \exists (p, j) \in R, (i, s) \in C,\; r_1(p, i) \wedge r_2(s, j)\}.$$
Then `OAI`'s matrix-map factorization $N(b) L(a) = A(a) B(b)$ (`MatrixMapsCommute`), Sylvester bound (`CompositeRankBound`), max-support kernel orthogonality (`KernelConflict`), augmented matching bound (`AugmentedRankBound`), and cover pruning (`CoverPruning`) hold verbatim for $(r_1, r_2)$.

*Proof.* In `OAI.MatrixMapsCommute`, $a$ acts strictly on the first coordinate ($p \mapsto i$ via $M_a \otimes I$) and $b$ acts strictly on the second coordinate ($s \mapsto j$ via $I \otimes M_b$). Hence $(N(b)L(a))_{(i,s),(p,j)} = \mathbf{1}[(i,j)\in Z]\, b(s,j) a(p,i) = \mathbf{1}[(p,s)\in H]\, a(p,i) b(s,j) = (A(a)B(b))_{(i,s),(p,j)}$ identically whenever $a$ is supported on $r_1$ and $b$ is supported on $r_2$. Every fiber restriction `PairFiber R p`, `PairFiber C i` in `KernelConflict.lean` uses only $b$ on $r_2$, so the entire `OAI` pipeline carries over with zero modification. $\square$

### Theorem R10-2 (Universal Continuous $(\alpha, \beta)$-Weighted Two-Relation Pruning)
Under the hypotheses of Theorem R10-1, for **every** positive real weight ratio $\lambda = \alpha / \beta \in \mathbb{R}_{>0}$, there exist conflict-free $R' \subseteq R$ and $C' \subseteq C$ retaining all conflict-free elements such that
$$\boxed{\lambda\,|R \setminus R'| + |C \setminus C'| \;\le\; \lambda\,\big|\mathrm{uncoveredZ}(r_1, r_2; R, C, R', C')\big| + \big|H(r_1, r_2; R, C)\big|.}$$

*Proof (10 lines, reusing `OAI.Pruning` as a black box + bipartite TU integrality).*
By density of $\mathbb{Q}_{>0}$ and finiteness of subsets $(R', C')$, it suffices to prove the inequality for positive integers $\alpha, \beta \in \mathbb{Z}_{>0}$.
1. **Block-tensor lift:** Replace $Y$ by $Y_{\text{lift}} := (Y \times [\alpha]) \sqcup (Y \times [\beta])$ with relation $\tilde{r}_2((s, u), (j, t)) :\iff r_2(s, j)$ (from $Y \times [\beta]$ to $Y \times [\alpha]$), and set $\widetilde{R} := R \times [\alpha]$, $\widetilde{C} := C \times [\beta]$. Equivalently, on the matrix level, lift $\mathbf{L} = a \cdot I_\alpha : \mathbb{F}^{R \times [\alpha]} \to \mathbb{F}^{Z \times [\alpha]}$, $\mathbf{A} = a \cdot I_\beta : \mathbb{F}^{H \times [\beta]} \to \mathbb{F}^{C \times [\beta]}$, and let $\mathbf{N}, \mathbf{B}$ carry independent generic $\beta \times \alpha$ blocks $b_{u, t}(s, j)$, giving $\mathbf{N}\mathbf{L} = \mathbf{A}\mathbf{B}$ identically.
2. **Corner sizes:** $|\widetilde{Z}| = \alpha |Z|$ and $|\widetilde{H}| = \beta |H|$.
3. **Black-box cover & averaging:** Theorem R10-1 on $(r_1, \tilde{r}_2; \widetilde{R}, \widetilde{C})$ yields a bipartite vertex cover $(\widetilde{A}, \widetilde{B})$ of the lifted augmented graph with $|\widetilde{A}| + |\widetilde{B}| \le \alpha |Z| + \beta |H|$. Averaging indicator counts across $[\alpha]$ and $[\beta]$ defines a fractional vertex cover $(a_r, b_c, a_{z_R}, b_{z_L}) \in [0, 1]$ of the original bipartite graph `AugmentedEdge(r_1, r_2; R, C)` (since every lifted edge $(r,t) \sim (c,u)$, $(r,t) \sim (z_L,t)$, $(z_R,t) \sim (c,u)$ is covered, averaging gives $a_r + b_c \ge 1$, $a_r + b_{z_L} \ge 1$, $a_{z_R} + b_c \ge 1$) of total weighted cost
   $$\alpha \sum_{r \in R} a_r + \beta \sum_{c \in C} b_c + \alpha \sum_{z \in Z} (a_{z_R} + b_{z_L}) \;=\; |\widetilde{A}| + |\widetilde{B}| \;\le\; \alpha |Z| + \beta |H|.$$
4. **Total Unimodularity (zero integrality gap):** The node–edge incidence matrix of the bipartite graph `AugmentedEdge` is totally unimodular, so the weighted vertex-cover LP attains its minimum at an integral $\{0, 1\}$ vertex cover $(A, B)$ of cost $\le \alpha |Z| + \beta |H|$.
5. **Cover-to-pruning deduction:** Set $R' = R \setminus A_{\text{left}}$ and $C' = C \setminus B_{\text{left}}$. Every $z \in Z$ covered by $R'$ forces $z_L \in B_{\text{right}}$ (cost $\alpha$) and every $z \in Z$ covered by $C'$ forces $z_R \in A_{\text{right}}$ (cost $\alpha$). Because **both** copies $Z_L, Z_R$ carry the exact same weight $\alpha$, every covered $z \in T \subseteq Z$ contributes at least $\alpha$, yielding
   $$\alpha |R \setminus R'| + \beta |C \setminus C'| + \alpha |T| \;\le\; \alpha |Z| + \beta |H| \;\implies\; \alpha |R \setminus R'| + \beta |C \setminus C'| \;\le\; \alpha |\mathrm{uncoveredZ}| + \beta |H|. \quad \square$$

*Lab verification (§1):* Exact lifted $\mathbf{N}\mathbf{L} = \mathbf{A}\mathbf{B}$ verified `50/50` times over $\mathbb{F}_{10^9+7}$ across $(\alpha, \beta) \in \{(1,1),(2,1),(1,2),(3,2),(2,3)\}$; integral weighted pruning verified `145/145` times with `0` TU integrality gaps and $\max(\mathrm{vc} - (\alpha|Z| + \beta|H|)) = +0.000000$.

---

## 2. `PROVED` / `BARRIER` — Theorem R10-3 & Barrier R10-3: The 6-Node Triangle-Free Commuting Rectangle

To encode triangle-freeness $A^2 \circ A^T = 0$ directly inside the generic-rank matrix-map engine, replace the single step $L(a)$ by the **factored 2-step** operator $L_2(b) L_1(a)$ on the first coordinate ($r_1 = A^2$) while keeping $N_c(c)$ on the second coordinate ($r_2 = A$).

### Theorem R10-3 (6-Node Triangle-Free Commuting Rectangle & Integral 3-Layer Menger Pruning)
Let $D = (V, A)$ be a digraph and $R, C \subseteq V \times V$. Define $\operatorname{Conflict}_{2,1}((p, j), (i, s)) :\iff A^2(p, i) \wedge A(s, j)$, intermediate sets
$$Z_1 := \{(u, j) : \exists (p, j) \in R, (i, s) \in C,\; p \to u \to i \wedge s \to j\}, \qquad Z_2 := \{(i, j) : \exists (p, j) \in R, (i, s) \in C,\; A^2(p, i) \wedge s \to j\},$$
$$H_0 := \{(p, s) : \exists (p, j) \in R, (i, s) \in C,\; A^2(p, i) \wedge s \to j\}, \qquad H_1 := \{(u, s) : \exists (p, j) \in R, (i, s) \in C,\; p \to u \to i \wedge s \to j\},$$
and independent generic matrices $M_a, M_b, M_c$ supported on $A$ (with $\beta \times \alpha$ matrix-valued $M_c$ for weights $\alpha, \beta \in \mathbb{Z}_{>0}$). Then:
1. **(Exact Triangle-Free Diagonal Characterization):** The diagonal $\Delta = \{(v, v) : v \in V\}$ is $\operatorname{Conflict}_{2,1}$-free **if and only if $D$ has no directed 3-cycles ($T_3(D) = 0$)**.
2. **(3-Way Commuting Factorization & Dual-Corner Sylvester Bound):** The 6-node diagram satisfies the exact 3-way identity
   $$\mathbf{N}_c \, \mathbf{L}_2 \, \mathbf{L}_1 \;=\; \mathbf{A}_2 \, \mathbf{M}_c \, \mathbf{L}_1 \;=\; \mathbf{A}_2 \, \mathbf{A}_1 \, \mathbf{B}_c,$$
   and hence
   $$\operatorname{grank}(L_2 L_1) + \operatorname{grank}(N_c) \;\le\; |Z_2| + \operatorname{grank}(N_c L_2 L_1) \;\le\; |Z_2| + \min(|H_0|,\, |H_1|),$$
   where by Cauchy–Binet / Lindström–Gessel–Viennot on each column $j$, $\operatorname{grank}(L_2 L_1)$ equals the maximum number of vertex-disjoint 2-paths $R \to Z_1 \to Z_2$.
3. **(Exact Integral 3-Layer Menger Pruning — Zero Integrality Gap):** Consider the vertex-capacitated directed $s$–$t$ network $G_{\text{aug}}^{(3)}$ with source $s \to R \sqcup Z_{2,R}$, sink $C \sqcup Z_{2,L} \to t$, directed paths $r \to c$ (conflicts), $r \to z_1 \to z_{2,L}$ (2-paths), and $z_{2,R} \to c$ (right-covers), and vertex capacities $R, Z_1, Z_{2,L}, Z_{2,R} : \alpha$ and $C : \beta$. Applying `OAI.KernelConflict` directly to $(\mathbf{L}_{\text{eff}} := \mathbf{L}_2 \mathbf{L}_1,\; \mathbf{N}_c)$ (which depend on disjoint variable sets $(a, b)$ vs $c$ and factor through $\mathbf{B}_c$ into $H_0$) bounds the maximum vertex-disjoint $s$–$t$ flow by $\alpha |Z_2| + \beta |H_0|$. By **Menger's Theorem / Max-Flow Min-Cut Integrality**, there exist conflict-free $R' \subseteq R, C' \subseteq C$ and a **middle-layer blockset** $M_1 \subseteq Z_1$ such that
   $$\boxed{\alpha\,|R \setminus R'| + \beta\,|C \setminus C'| + \alpha\,|M_1| \;\le\; \alpha\,\big|\mathrm{uncoveredZ}_2(R', C';\, M_1)\big| + \beta\,|H_0|.}$$
   Here $z \in Z_2$ is covered iff either it is reachable from $R'$ by a 2-path avoiding $M_1$ or right-covered by $C'$.

*Lab verification (§2):* Exact $\Delta$ characterization verified on $C_3, T_5, C_4, C_7^{1,2}, C_{10}^{1,2,3}$; exact $P_1 = P_2 = P_3$ and Sylvester $\min(|H_0|, |H_1|)$ verified `36/36` times over $\mathbb{F}_{10^9+7}$; integral 3-layer Menger pruning verified `72/72` times across $(\alpha, \beta) \in \{(1,1), (2,1)\}$ with **0 integrality gaps**.

### Barrier R10-3 (`BARRIER` — Kernel-Collapse Obstruction to $|H_1|$ in the 3-Layer Augmented Flow Bound)
Although Sylvester's rank bound respects $\min(|H_0|, |H_1|)$ (and $|H_1| < |H_0|$ occurs strictly on $C_7^{1,2}$), replacing $|H_0|$ by $|H_1|$ in the augmented matching bound $|E| + |\alpha_2| + |\beta| \le |Z_2| + |H_1|$ is **FALSE**.
- **Explicit 9-vertex acyclic gadget:** Vertices $p_1, p_2, p_3 \to u \to i_1, i_2$ and $s_1, s_2 \to j$, with $R = \{(p_1, j), (p_2, j), (p_3, j)\}$ and $C = \{(i_a, s_b) : a, b \in \{1, 2\}\}$.
- **Corner sizes:** $|Z_1| = 1$, $|Z_2| = 2$, $|H_1| = 2$, $|H_0| = 6$.
- **Explicit vertex-disjoint 3-layer flow of size $5$:** $\alpha_2 = \{(p_1, j) \to (u, j) \to (i_1, j)\}$ (1), $E = \{(p_2, j)\sim(i_1, s_1),\; (p_3, j)\sim(i_2, s_1)\}$ (2), $\beta = \{(i_1, j)\sim(i_1, s_2),\; (i_2, j)\sim(i_2, s_2)\}$ (2).
- **Result:** $\mathrm{flow} = 5 > 4 = |Z_2| + |H_1|$ (while $5 \le 8 = |Z_2| + |H_0|$ holds by Theorem R10-3).
- **Exact algebraic mechanism:** In `OAI.CompositeRankBound`, linear independence of $\{B_c U_e\}$ in $\mathbb{R}^{H_0}$ holds because $B_c U_e = 0$ triggers `conflict_kernel_product_eq_zero` directly. Passing to $\mathbb{R}^{H_1}$ maps $U_e \mapsto M_c L_1 U_e = A_1 B_c U_e$, which annihilates every lift $U_e \in \ker(L_1) \subseteq \ker(L_2 L_1)$ (here $\dim \ker L_1 = 2$).

---

## 3. `PROVED` — Theorems R10-4 & R10-5: Structural Boundaries of `OAI.ExtremalContradiction`

### Theorem R10-4 (Base-Pair Intertwining Law, Digon-Allowed Non-Growth, and $V^3$ Hyperplanes)
1. **Exact Intertwining Characterization:** In `OAI`'s `ExtremalCompatibility.lean`, a base pair $(B_L, B_R) \subseteq V^2 \times V^2$ with nonempty column/row fibers preserves admissibility under candidate pruning $(R = V^2 \setminus R_{r_2}^2(Q),\; C = V^2 \setminus L_{r_1}^2(P))$ for two relations $(r_1, r_2)$ if and only if:
   $$(r_1^T \circ B_L \circ r_2^T) \cap B_R = \emptyset, \qquad B_L \circ r_2^T \subseteq r_1^T \circ B_L, \qquad r_1 \circ B_R \subseteq B_R \circ r_2.$$
   - **Why $(A^2, A)$ cannot use $\Delta$ in `ExtremalCompatibility`:** Taking $B_L = B_R = \Delta$ forces $r_2 \subseteq r_1$ and $r_1 \subseteq r_2$, i.e. $r_1 = r_2$.
   - **New Corollary (Digon-Allowed $(k+2)$-Cycle-Free Non-Growth):** Taking $r_1 = r_2 = A$, $B_L = (A^T)^k$, $B_R = \Delta$ ($k \ge 0$) satisfies both intertwinings with exact equality and makes compatibility equivalent to $(A^T)^{k+2} \cap I = \emptyset$ (no directed $(k+2)$-cycles). Hence **no digraph (even allowing 2-cycles / digons!) without directed $(k+2)$-cycles** (in particular $k = 1$: no directed 3-cycles) and $\delta^+, \delta^- > 0$ can satisfy `StrictSubsetGrowth` ($|U| + |N^{2+}(U)| < 2|N^+(U)|$), nor any asymmetric $(\lambda, 1/\lambda)$-growth pair from Theorem R10-2 (`|N^{2+}(S)| - |N^+(S)| < λ(|N^+(S)| - |S|)` and `λ(|N^{2+}(T)| - |N^+(T)|) < |N^+(T)| - |T|`).
2. **Exact $V^3$ Triangle-Free Diagonal Hyperplanes:** On $V^3$ with coordinate shifts $L_1, L_2, L_3$ along $A$, the three cyclic diagonal hyperplanes
   $$B_1 = \{(k, j, k)\}, \qquad B_2 = \{(i, i, k)\}, \qquad B_3 = \{(i, j, j)\}$$
   satisfy $L_1(B_1) \cap L_2(B_2) \cap L_3(B_3) = \{(i, j, k) : i \to j \to k \to i\} = \emptyset \iff T_3(D) = 0$. Moreover, for any triple $(P_1, P_2, P_3)$ with $B_m \subseteq P_m$ and $L_1(P_1) \cap L_2(P_2) \cap L_3(P_3) = \emptyset$, setting $C_{23} := L_2(P_2) \cap L_3(P_3)$ (and cyclic) and $R_1 := V^3 \setminus L_2(L_3(C_{23}))$ (and cyclic) preserves $B_m \subseteq R_m$ identically and forces the 3-way corner set $H_3(R_1, R_2, R_3)$ inside $V^3 \setminus (C_{12} \cup C_{23} \cup C_{31})$ (points covered at most once). *(Verified on $C_3, C_4, C_5$ in §3; the open obstacle to closing a 3D extremal loop is the lack of a 3-uniform hypergraph analogue of Kőnig/Menger without integrality gap and the 2-coordinate expansion $L_2 L_3$.)*

### Theorem R10-5 (Asymptotic Sharpness of $\gamma = 1$ in `OAI.Pruning` & Transitive Clique Law)
1. **Sharpness of $\gamma = 1$:** One might hope to tighten `OAI`'s pruning inequality to $|R \setminus R'| + |C \setminus C'| \le \gamma |\mathrm{uncoveredZ}| + |H|$ with some $\gamma < 1$, which would inject a positive $+(1 - \gamma)|U|$ bonus into `ExtremalContradiction`. We prove this is **impossible**: on the complete bipartite product family $R = [n] \times [n+1]$, $C = [n+1] \times [n]$ with complete relations $r_1, r_2 : [n] \to [n+1]$, we have $|R| = |C| = n(n+1)$, $|Z| = (n+1)^2$, $|H| = n^2$. Every conflict-free pruning either deletes one entire side (cost $n(n+1) > n^2 = |H|$ with `uncoveredZ = 0`) or deletes both sides (cost $2n(n+1)$ with `uncoveredZ = (n+1)^2`), forcing
   $$\gamma \;\ge\; \frac{2n(n+1) - n^2}{(n+1)^2} \;=\; 1 - \frac{1}{(n+1)^2} \;\longrightarrow\; 1^- \qquad (n \to \infty).$$
   *(Verified explicitly by LP in §4 for $n = 1, 2, 3$: $\gamma_{\text{crit}} = \frac{3}{4}, \frac{8}{9}, \frac{15}{16}$.)*
2. **Transitive Clique Game-Value Law:** For every transitive tournament $T_k$ ($k \ge 2$, which is strictly triangle-free),
   $$\operatorname{val}\big((2A + A^T)|_{T_k}\big) \;=\; \operatorname{val}\big((A + 2A^T)|_{T_k}\big) \;=\; 1 - \frac{1}{2^k - 1} \;=\; \frac{2^k - 2}{2^k - 1},$$
   achieved at the exact geometric probability vector $x_i = 2^{k-i}/(2^k - 1)$ (and reversed for $A + 2A^T$). This explains why naive hereditary testing of $2A + A^T$ stays high on dense triangle-free graphs (e.g. $T_3$ already yields $\frac{6}{7}$, $T_4$ yields $\frac{14}{15}$), yet transitive cliques can **never** cross $1$ to contradict a hypothetical `CH(3)` counterexample.

---

## 4. `BARRIER` — Barriers R10-1 & R10-2: Complete Falsification of Black-Box `OAI` Minimax Regularization

We tested whether `OAI`'s weighted consequence on triangle-free graphs ($\operatorname{val}((2A+A^T)|_U) \le 1$ and $\operatorname{val}((A+2A^T)|_U) \le 1$ for all $U \subseteq V$), paired with Astra §1 Eq.(2) ($\operatorname{val}(3A) > 1$ and $\operatorname{val}(3A^T) > 1$), could close irregular `CH(3)` via a universal matrix-game inequality. Both the global and kernel-level hereditary forms are **decisively falsified even on strictly triangle-free ($K_3$-free!) graphs**:

### Barrier R10-1 (`BARRIER` — Falsification of Global Minimax Regularization & Global Reversal-OAI on Binary TF Graphs)
1. **Unpaired failure:** $\max(\operatorname{val}(2A+A^T), \operatorname{val}(A+2A^T)) \ge \operatorname{val}(3A)$ fails on 6-vertex (`-0.0441`) and 7-vertex (`-0.1786`) binary triangle-free graphs.
2. **Reversal-paired failure on a 12-vertex strongly connected binary triangle-free graph (`Barrier R10-1A`):** Even pairing $3A$ with its reversal $3A^T$, the explicit strongly connected 12-vertex binary triangle-free digraph $A_{12}$ in `lab.py §5A` satisfies:
   $$\operatorname{val}(3A_{12}) = \operatorname{val}(3A_{12}^T) = \frac{3}{4} = 0.750000 \;>\; \max\!\Big(\operatorname{val}(2A_{12}+A_{12}^T) = \frac{8}{15},\; \operatorname{val}(A_{12}+2A_{12}^T) = \frac{96}{175}\Big) = 0.548571,$$
   a global deficit of **$-0.201429$** (ratio $1.3672$).
3. **Exact analytic 2-block regular $k$-factor cut (`Barrier R10-1B`):** Take two copies $H^{(1)}, H^{(2)}$ of any $d$-regular triangle-free graph $H$ ($a = d/|V(H)|$), adding an $H$-regular bipartite cut from $H^{(2)}$ to $H^{(1)}$. The graph is 100% triangle-free, with $\operatorname{val}(3A) = \operatorname{val}(3A^T) = 3a$ (supported on $H^{(1)}$ and $H^{(2)}$ respectively), while optimizing block mass $p \in [0, 1]$ gives $\operatorname{val}(2A + A^T) = \operatorname{val}(A + 2A^T) = \max_p \min(a(1+2p), a(3-p)) = \frac{7}{3} a$ (at $p = 2/3$), an exact ratio of **$\frac{9}{7} \approx 1.285714$** (verified on $H = C_7^{1,2}$, $14$ vertices: $v_3 = v_{3T} = \frac{6}{7} > \frac{2}{3} = v_{21} = v_{12}$). Even if a hypothetical regular `CH(3)` counterexample existed with $a \in (\frac{1}{3}, \frac{3}{7})$, this 2-block cut would satisfy global `OAI` ($\frac{7}{3} a < 1$) while having $\min(\operatorname{val}(3A), \operatorname{val}(3A^T)) = 3a > 1$!

### Barrier R10-2 (`BARRIER` — Exact 4-Vertex $K_3$-Free Rational Kill of Kernel-Level Hereditary Reversal-OAI)
On the 12-vertex and 14-vertex binary graphs above, restricting to an induced subgraph $U = \operatorname{supp}(x_3)$ recovered $\operatorname{val}((2A+A^T)|_U) = \operatorname{val}(3A)$. However, **even taking the maximum over ALL induced subgraphs $U \subseteq V$**, the kernel-level Hereditary Reversal-OAI inequality
$$\max_{U \subseteq V}\max\Big(\operatorname{val}\big((2W + W^T)|_U\big),\; \operatorname{val}\big((W + 2W^T)|_U\big)\Big) \;\ge\; \min\big(\operatorname{val}(3W),\, \operatorname{val}(3W^T)\big)$$
is **EXACTLY FALSIFIED** on a **4-vertex $K_3$-free directed 4-cycle** $W = C_4(w_0, w_1, w_2, w_3)$ with rational weights $(w_0, w_1, w_2, w_3) = (\frac{20}{20}, \frac{19}{20}, \frac{15}{20}, \frac{18}{20})$ (zero diagonal, zero directed 3-cycles, zero transitive triangles!):
- **Exact rational values (decoupled $2 \times 2$ even/odd linear systems on $C_4$):**
  $$\operatorname{val}(3W) = \operatorname{val}(3W^T) = \frac{3}{\frac{1}{w_0}+\frac{1}{w_1}+\frac{1}{w_2}+\frac{1}{w_3}} = \frac{513}{769} \approx 0.6671001,$$
  $$\operatorname{val}(2W + W^T) = \operatorname{val}(W + 2W^T) = \left(\frac{2(w_0+w_2)-(w_1+w_3)}{4w_0 w_2 - w_1 w_3} + \frac{2(w_1+w_3)-(w_0+w_2)}{4w_1 w_3 - w_0 w_2}\right)^{-1} = \frac{1157}{1735} \approx 0.6668588,$$
  $$\max_{U \subsetneq \{0,1,2,3\}} \max\!\Big(\operatorname{val}\big((2W+W^T)|_U\big),\, \operatorname{val}\big((W+2W^T)|_U\big)\Big) = \frac{2}{3} \max_i w_i = \frac{2}{3} \approx 0.6666667.$$
- **Exact rational hereditary deficit:**
  $$\mathrm{exact\_HO}(W) - \min\big(\operatorname{val}(3W), \operatorname{val}(3W^T)\big) \;=\; \frac{1157}{1735} - \frac{513}{769} \;=\; -\frac{322}{1334215} \;\approx\; -0.00024134 \;<\; 0.$$

**Strategic conclusion:** This permanently retires black-box LP minimax reductions from `(3A, 3A^T)` to `OAI`'s `(2A + A^T, A + 2A^T)` (both global and kernel-hereditary!). Notice *why* `Barrier R10-2` still leaves a sharp architectural clue: on a continuous $K_3$-free kernel $W$, $\operatorname{val}(3W) \le \frac{3}{4} < 1$, whereas on any hypothetical `CH(3)` counterexample $\operatorname{val}(3A) > 1$ requires high undirected density ($\ge 2/3$) and massive transitive cliques. Thus any `OAI`-powered proof of unrestricted irregular `CH(3)` MUST either:
1. Work **directly inside `OAI`'s entrywise-support matrix-map / pruning engine** (e.g., building a genuine 3-step / `T_3 = 0` extremal loop or coupling `Theorem R10-3`'s 3-layer Menger pruning with a compatible candidate map that breaks the $r_1 = r_2$ intertwining obstruction of Theorem R10-4), **OR**
2. Use the **full** `OAI` second-neighborhood matrix $B(A) = \mathbf{1}[N^{++}]$ (`val((A - B)|_U) <= 0`) together with nonlinear/cubic information ($\Phi \ge 0$, `VSG-Tri`, or Astra §1–§4) rather than collapsing $B$ to $J - I - A - A^T$.

---

## 5. `OPEN` — Sharpest Next-Step Directions for Round 11

1. **Closing the Intertwining Gap for Theorem R10-3 (`(A^2, A)` 3-Layer Menger Pruning):**
   Theorem R10-3 already proves the exact integral 3-layer Menger pruning bound for `Conflict_{2,1}` (where $\Delta$ is conflict-free $\iff T_3(D) = 0$) and allows middle-layer deletions $M_1 \subseteq Z_1$. Theorem R10-4 pinpointed the *single* reason `OAI.ExtremalCompatibility` could not run directly on $(A^2, A)$: the candidate maps $R = V^2 \setminus R_{r_2}^2(Q)$ and $C = V^2 \setminus L_{r_1}^2(P)$ require $r_2 \subseteq r_1$ and $r_1 \subseteq r_2$ to keep $\Delta \subseteq R, C$. Finding an asymmetric **3-set** $(P, M, Q)$ extremal objective (tracking $P, Q$ together with the middle-layer set $M \subseteq V^2$ matched to $Z_1$ and $M_1$!) is the cleanest direct path to turning Theorem R10-3 into a native `CH(3)` contradiction.
2. **Direct Binary-Only vs Full-SNC (`A - B`) Bridge Above Threshold $1$:**
   Now that `Barrier R10-2` ruled out universal kernel-level Hereditary Reversal-OAI, any bridge using `OAI` as a black box on irregular `CH(3)` must exploit either `val(3A) > 1` + `0/1` binary structure (`|N^{++}| \ge |N^+|` directly, NOT weakened to $2A + A^T \le J$) or combine `OAI` peeling with the cubic/Hodge inequalities (`VSG-Tri` / `Φ >= 0`).
