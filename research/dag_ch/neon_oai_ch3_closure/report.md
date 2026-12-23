# Direct All-$n$ OAI Rank–Pruning–Kernel Attack on Unrestricted Caccetta–Häggkvist $\mathrm{CH}(3)$

## Executive Verdict

- **`[OPEN]` Unrestricted $\mathrm{CH}(3)$ closure:** We do **not** obtain an unconditional proof of unrestricted $\mathrm{CH}(3)$ or Tight-Balance Rigidity.
- **`[PROVED]` Four new all-$n$ algebraic / generic-rank theorems extending OpenAI's vendored `OAI.Combinatorics.SecondNeighborhood` architecture onto $C_3$-free digraphs:**
  1. **Theorem 1 (4-Vector Weighted Two-Relation OAI Pruning):** Exact universal lifting of `OAI.Pruning` to four independent vertex-weight vectors $(a,b,c,d) \in \mathbb{R}_{\ge 0}^V$ via 4-axis block-tensor cloning and uniform threshold rounding, plus proof that direct sums of rank-1 clonings exhaust all linear-scaling tensor lifts of $NL = FB$.
  2. **Theorem 2 (Asymptotic $\lambda$-Cloning Ratio Bound & Strict Minimal-Cut Deficit Floor):** On any saturated $C_3$-free digraph with $m > g$ and no dominated arcs, $\lambda$-cloning unconditionally proves $\rho \le g - 1$ (without Seymour's SNC) and $g - \rho = \sum_v e_v \ge (m - g)/\mu$. On any minimal prime saturated weighted $\mathrm{CH}(3)$ counterexample $(D,x,p)$, strict cuts force $\mu(x) < \frac{3}{2}$ and the vertex-mass-free global floor $\sum_v x_v e_v(x) \ge \left(\frac{2}{3} + \frac{x_{\min}}{1+\delta-x_{\min}}\right)\delta + \sum_s x_s b_s'^{(2/3)}(x) > \frac{2}{3}\delta$ (and symmetrically $\sum_v p_v b_v'(p) > \frac{2}{3}\delta$).
  3. **Theorem 3 (Triangle-Free Half-Codomain Kernel Theorem — Main Discovery):** Using the exact $C_3$-free 3-step sandwich factorization $\mathcal{S}_{U,V}(B) = \pi_{A^T}(UBV) = \widetilde{R}_V \circ L_U(B) = \widetilde{L}_U \circ R_V(B)$ together with the exact transpose identities $\widetilde{L}_U = R_U^T$, $\widetilde{R}_V = L_V^T$ and double Sylvester rank bounds, the **stacked** gap-projection operator $\mathcal{K}_{a,b}(B) = (\pi_G(UB), \pi_G(BV))$ has generic rank **at most half its codomain dimension**:
     $$\operatorname{rk}(\mathcal{K}_{a,b}) \;\le\; r_1(a,b) + l_1(a,b) - t(a,b) \;\le\; \frac{a^T G a + b^T G b}{2}, \qquad \dim\ker(\mathcal{K}_{a,b}) \;\ge\; a^T A b - \frac{a^T G a + b^T G b}{2}.$$
     Unweighted ($a=b=\mathbf{1}$): $\kappa \le \rho + \rho' - t \le g$ and $\dim\ker(\mathcal{K}) \ge m - g$ (overturning `oai_rank_report.md` §6.1's belief that only the sum map $\mathcal{J}$, not the stack $\mathcal{K}$, admits an $(m-g)$-dimensional kernel), sharpening OAI's augmented pruning bound to $\nu \le \rho + \kappa \le 2\rho + \rho' - t \le \rho + g$ and forcing $2(m-g)+\sum e_v \le \mathcal{D} \le 2(m-g)+2\sum e_v$. For any positive bilateral equalizer $C_t x = C_t^T p = (1+\delta)\mathbf{1}$ ($t \in [0,1]$), taking $(a,b) \propto (p,x)$ forces the continuous kernel density bound $k(p,x) \ge \delta(t) + \mathcal{B}(t)$; at $t=1$, $k(p,x) \ge \delta + \frac{\|p-x\|^2}{6}$, forcing a strictly positive stacked kernel density on **both** $\mathrm{CH}(3)$ counterexamples ($\delta > 0$) and tight unbalanced digraphs ($\delta = 0, p \ne x$). On a minimal weighted $\mathrm{CH}(3)$ CE ($\Pi = \delta K^{-1} > 0$), $\Pi^T(A-G)\Pi = \frac{\delta}{3}(\Pi + 2\Pi^T)$ yields $k(\Pi z, \Pi z) \ge \delta z^T \Pi z > 0$ for every $z \in \Delta_n$.
  4. **Theorem 4 (Iterated Dulmage–Mendelsohn Bi-Surplus Core $C^{(\infty)}(a,b)$ & Generalized `MaxSupportKernel` Orthogonality):** Every $B \in \ker(\mathcal{K}_{a,b})$ is supported strictly on the canonical iterated DM bi-surplus fixed point $C^{(\infty)}(a,b) \subseteq A$, yielding $(a \otimes b)(C^{(\infty)}(a,b)) \ge k(a,b)$, closed-form exact rational $k(p,x)$ whenever $C^{(\infty)}$ is a matching, and first-order max-rank orthogonality $\pi_{A^T}(BY_1^T) = \pi_{A^T}(Y_2^T B) = 0$. At $t=1$, Theorems 3–4 deterministically certify $\delta < 0$ in exact rational arithmetic on **7/7** leading prime saturated graphs in the Phase 4 archive (`prime_0`–`prime_6`) without LP routing or Bernstein subdivision.
- **`[BARRIER]` Exact universal obstructions isolating why none of Levers 1–3 alone closes unrestricted $\mathrm{CH}(3)$:**
  - **(B1 — Lever 1):** The exact quadratic identity $\mathrm{RHS}(\alpha,\eta) = (1+\alpha\eta)\delta - (1-\alpha)(1-\eta)x^T A x$ shows 4-vector pruning on $(A^T,A)$ cannot contradict strict cuts without an independent upper bound on $\sum x_i e_i$. Also $g_v < d$ cannot hold everywhere on any $d$-out-regular $C_3$-free graph (OAI forces $\min_v d^-(v) \le d - \Delta$).
  - **(B2 — Lever 2):** Strictly prime, saturated, strongly connected, inclusion-free ($O(x)\not\subseteq O(y)$, $I(x)\not\subseteq I(y)$) $C_3$-free digraphs can still have $m > g$, $\ker(\mathcal{K}) \ne 0$, and $\operatorname{coker}(\mathcal{J}) \ne 0$ (`prime_2`: $\dim\ker\mathcal{K}=3$; `prime_3`: $\dim\ker\mathcal{K}=7$, $\dim\operatorname{coker}\mathcal{J}=1$). Moreover, $k(p,x) \le \frac{\|p-x\|^2}{6}$ fails on legal balanced-shortfall 4-block substitutions ($\varepsilon=(0,\frac{1}{5},\frac{1}{5},0)$ gives $k_{\mathrm{join}}=\frac{1681}{4247721} > \frac{221}{1415907}=\frac{\|p-x\|^2}{6}$, scaling as $\Theta(1)$ vs $O(1/N)$ on blowups), and on `prime_0` at $t=0,\frac{1}{4}$. On Astra's Theorem 2 compensator ($d_0=1+a$, $d_{1,2,3}=1-\frac{a}{3}$), $k_{\mathrm{join}} = 0$ identically, so $\ker(\mathcal{K}_{p,x})$ passes transparently into Block 0.
  - **(B3 — Lever 3):** Although 4-vector weighting $(t,s)=(1,2)$ fixes the sign of Astra Eq. (8) on one axis ($3|O(U)| - 2|U| - |r_1'O(U)| > 0$), the determinant law $\alpha\beta = \gamma_Z\gamma_H$ cancels $ts$ in the two-axis gain identity leaving $-\frac{s+t}{3}N^2 < 0$ for all $(t,s) \in \mathbb{R}_{>0}^2$. Every non-ordinary basic relation pair from $\{\Delta, A, A^T, G\}$ collapses to $R = C = \Delta$ on $D_{15}$-amplifications, and $(\Delta \cup A^T, \Delta)$ is an exact conflict-free fixed point of the unseeded $(1,1)$ update with gain $-(\gamma_Z+\gamma_H)n < 0$ for all $(t,s) > 0$.

All theorems, exact rational certificates, finite-field ranks (checked over both $\mathbb{F}_{1000000007}$ and $\mathbb{F}_{1000000009}$), and barriers are verified deterministically in [verify_oai_ch3.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_oai_ch3_closure/verify_oai_ch3.py) (`python -B -W error`, exit code `0`).

---

## Conventions and Vendored Inputs `[PROVED]`

Let $D = (V, A)$ be a finite, loopless, oriented digraph on $n = |V| > 0$ vertices with diagonal $\Delta = \{(v,v)\}$, ordered gaps $G = V^2 \setminus (\Delta \cup A \cup A^T)$, $m = |A|$, $g = |G|$, and out-, in-, and gap-neighborhoods $O_v, I_v, G_v$. Triangle-freeness is $A^2 \cap A^T = \emptyset$, equivalently $A^2 \subseteq A \cup G$. Saturation is $A^2 \supseteq G$. For a matrix $M$ on $V \times V$ and $S \subseteq V^2$, $\pi_S(M)$ zeros entries outside $S$, and $\operatorname{Mat}(S)$ is the $\mathbb{F}$-vector space of matrices supported on $S$.

For a weighted $\mathrm{CH}(3)$ problem with $B = I + 3A$, $K = B - J = 2A - A^T - G$, and $C_t = I + (2+t)A + (1-t)A^T$ ($t \in [0,1]$), a **minimal prime saturated weighted $\mathrm{CH}(3)$ CE** $(D, x, p)$ (established in [oai_rank_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/paradigm_oai_rank_lift/oai_rank_report.md) §3 and [astra_sat_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_sat_closure/astra_sat_report.md) §1) has strictly positive probability laws $x, p \in \Delta_n$, $\lambda = 1 + \delta > 1$, $Bx = B^T p = \lambda\mathbf{1}$, $H = K^{-1} \ge 0$, $\Pi = \delta H$ ($\Pi\mathbf{1} = x$, $\Pi^T\mathbf{1} = p$, $K\Pi = \Pi K = \delta I$), primality (no nontrivial module), saturation ($A^2 \supseteq G$), every arc on a directed $C_4$, no distinct $x',y'$ with $I_{x'} \subseteq I_{y'}$ or $O_{x'} \subseteq O_{y'}$, and strict cuts:
$$x(S) + 3x(O(S) \setminus S) \;\ge\; 1 + \delta, \qquad p(S) + 3p(I(S) \setminus S) \;\ge\; 1 + \delta \qquad (\forall \emptyset \ne S \subsetneq V).$$
We use OpenAI's vendored `OAI.Combinatorics.SecondNeighborhood` (`GenericRank`, `KernelBasisLifts`, `MaxSupportKernel`, `CompositeRankBound`, `Pruning`) and its two-relation extension (`Conflict((p,j),(i,s)) := r_1(p,i) \wedge r_2(s,j)`).

---

## 1. Lever 1: 4-Vector Weighted Cloning & Asymptotic $\lambda$-Deficit Floor

### Theorem 1 (4-Vector Weighted Two-Relation OAI Pruning) `[PROVED]`

Let $X, Y$ be finite sets, $r_1 : X \to X$, $r_2 : Y \to Y$ arbitrary binary relations, and $R, C \subseteq X \times Y$ with corner sets $Z = \{(i,j) : \exists (p,j)\in R, (i,s)\in C, r_1(p,i) \wedge r_2(s,j)\}$ and $H = \{(p,s) : \exists (p,j)\in R, (i,s)\in C, r_1(p,i) \wedge r_2(s,j)\}$. For **every** four nonnegative vectors $a, c \in \mathbb{R}_{\ge 0}^X$ and $b, d \in \mathbb{R}_{\ge 0}^Y$, there exist conflict-free $R' \subseteq R$ and $C' \subseteq C$, retaining all conflict-free elements, such that
$$\sum_{(p,j)\in R\setminus R'} a_p b_j \;+\; \sum_{(i,s)\in C\setminus C'} c_i d_s \;\le\; \sum_{(i,j)\in \operatorname{uncov}Z(R',C')} c_i b_j \;+\; \sum_{(p,s)\in H} a_p d_s. \tag{1}$$

**Proof.** By density of $\mathbb{Q}_{>0}$ and finiteness of subsets $(R', C')$, assume $a, c \in \mathbb{Z}_{>0}^X$ and $b, d \in \mathbb{Z}_{>0}^Y$. Form the four cloned coordinate sets
$$P_{\mathrm{set}} = \bigsqcup_{p\in X}[a_p], \quad J_{\mathrm{set}} = \bigsqcup_{j\in Y}[b_j], \quad I_{\mathrm{set}} = \bigsqcup_{i\in X}[c_i], \quad S_{\mathrm{set}} = \bigsqcup_{s\in Y}[d_s],$$
with lifted relations $\tilde r_1((p,\alpha),(i,\gamma)) \iff r_1(p,i)$ on $P_{\mathrm{set}} \times I_{\mathrm{set}}$ and $\tilde r_2((s,\delta),(j,\beta)) \iff r_2(s,j)$ on $S_{\mathrm{set}} \times J_{\mathrm{set}}$, and lifted candidates $\widetilde R = \{((p,\alpha),(j,\beta)) : (p,j)\in R\}$, $\widetilde C = \{((i,\gamma),(s,\delta)) : (i,s)\in C\}$. The lifted matrix maps $\widetilde N \widetilde L = \widetilde F \widetilde B$ commute identically since every nonzero monomial fixes a unique corner in $\widetilde Z$ and $\widetilde H$, where $|\widetilde Z| = \sum_{(i,j)\in Z} c_i b_j$ and $|\widetilde H| = \sum_{(p,s)\in H} a_p d_s$.

Applying two-relation `OAI.Pruning` to $(\tilde r_1, \tilde r_2; \widetilde R, \widetilde C)$ yields a vertex cover of the lifted augmented bipartite graph of cardinality $\le |\widetilde Z| + |\widetilde H|$. Averaging cover indicators across each vertex's copy block produces a fractional vertex cover $(x_{p,j}, y_{i,s}, u^R_{i,j}, u^L_{i,j}) \in [0,1]$ of the original augmented bipartite graph (every lifted conflict edge $(r,\alpha,\beta)\sim(c,\gamma,\delta)$ averages to $x_{p,j} + y_{i,s} \ge 1$; every left incidence $(r,\alpha,\beta)\sim(z_L,\gamma,\beta)$ averages to $x_{p,j} + u^L_{i,j} \ge 1$; every right incidence $(z_R,\gamma,\beta)\sim(c,\gamma,\delta)$ averages to $u^R_{i,j} + y_{i,s} \ge 1$) of weighted cost
$$\sum_{(p,j)\in R} a_p b_j x_{p,j} + \sum_{(i,s)\in C} c_i d_s y_{i,s} + \sum_{(i,j)\in Z} c_i b_j (u^R_{i,j} + u^L_{i,j}) \;\le\; \sum_{(i,j)\in Z} c_i b_j + \sum_{(p,s)\in H} a_p d_s.$$
Sampling $h \sim \mathrm{Unif}[0,1]$ and choosing left vertices with weight $\ge h$ and right vertices with weight $> 1-h$ covers every edge (since $w_L + w_R \ge 1$) with expected cost equal to the fractional cost; hence an integral $\{0,1\}$ cover of at most this cost exists. Setting $R' = \{(p,j)\in R : x_{p,j}=0\}$ and $C' = \{(i,s)\in C : y_{i,s}=0\}$ makes $(R',C')$ conflict-free, retains isolated vertices (which have cost $0$ in a minimal cover), and pays $c_i b_j$ for each covered $z = (i,j) \in Z$, yielding (1). $\square$

**Corollary 1.1 (Saturated $C_3$-Free 4-Vector Surplus Inequality) `[PROVED]`.** For any saturated $C_3$-free digraph $D = (V,A)$ with $R = A^T$, $C = A$ ($Z = H = G$) and $E(X) = (XA) \cap G$, every $a, b, c, d \in \mathbb{R}_{\ge 0}^V$ satisfy
$$\max_{\substack{X, Y \subseteq A \\ E(X)^T \cap E(Y) = \emptyset}} \left[ \sum_{j\in V} b_j\bigl(a(X_j) - c(G_j \cap O(X_j))\bigr) + \sum_{i\in V} c_i\bigl(d(Y_i) - b(G_i \cap O(Y_i))\bigr) \right] \;\ge\; b^T A a + c^T A d - b^T G c - a^T G d. \tag{2}$$

**Remark (Completeness of Rank-1 Lifts) `[PROVED]`.** Extending the cloning indices to an auxiliary set $[T]$ with relation $E_1, E_2 \subseteq [T]^2$ either preserves $t = t'$ (decoupling into a direct sum of $T$ independent rank-1 instances) or mixes $(t, t')$ across $\widetilde Z$ (inflating $|\widetilde Z|$ quadratically as $T^2$ while $|\widetilde R|$ grows as $T$). Thus direct sums of (1) exhaust all linear-scaling tensor lifts of $NL = FB$.

### Theorem 2 (Asymptotic $\lambda$-Cloning Ratio Bound & Strict Minimal-Cut Deficit Floor) `[PROVED]`

Let $D = (V, A)$ be a saturated $C_3$-free digraph with no dominated arc ($v \to u \implies O_u \not\subseteq O_v$, equivalently $Y \ne \emptyset \implies E(Y) \ne \emptyset$). Write $\rho = \sum_v (d^+(v) - a_v) = g - \sum_v e_v$ for the forward gap-matching rank, where $a_v = \max_{S\subseteq O_v}(|S| - |G_v \cap O(S)|)$ and $e_v = a_v - (d^+(v) - g_v) = \max_{T\subseteq G_v}(|T| - |O_v \cap I(T)|) \ge 0$.

1. **(Unweighted Asymptotic $\lambda$-Ratio Bound — Independent of OAI/SNC):** If $m > g$, set $E_{\mathrm{tot}} := g - \rho = \sum_v e_v$ and $\mu := \max_{v\in V} \max_{\emptyset \ne S \subseteq O_v} \frac{|S|}{|G_v \cap O(S)|} < \infty$. Then $E_{\mathrm{tot}} \ge 1$ (so $\rho \le g - 1$) and
   $$g - \rho \;=\; \sum_{v\in V} e_v \;\ge\; \frac{m - g}{\mu}. \tag{3}$$
2. **(Weighted Minimal-Cut Global Deficit Floor):** On any minimal prime saturated weighted $\mathrm{CH}(3)$ CE $(D, x, p)$ with $Bx = B^T p = (1+\delta)\mathbf{1}$ ($\delta > 0$), every $v \in V$ and every $\emptyset \ne S \subseteq O_v$ satisfy
   $$x(G_v \cap O(S)) \;\ge\; \frac{2}{3} x(S) + \frac{1}{3} x_v \;\ge\; \left(\frac{2}{3} + \frac{x_{\min}}{1+\delta-x_{\min}}\right) x(S) \;>\; \frac{2}{3} x(S). \tag{4}$$
   Consequently $\mu(x) < \frac{3}{2}$, and with $b_s'^{(2/3)}(x) := \max_{T \subseteq G_s}\bigl(\frac{2}{3} x(T) - x(I_s \cap O(T))\bigr) \ge 0$,
   $$\sum_{v\in V} x_v e_v(x) \;\ge\; \max\left\{\left(\frac{2}{3} + \frac{x_{\min}}{1+\delta-x_{\min}}\right)\delta,\;\; \frac{2}{3}\delta + \sum_{s\in V} x_s b_s'^{(2/3)}(x)\right\} \;>\; \frac{2}{3}\delta, \tag{5}$$
   and symmetrically $\sum_{v\in V} p_v b_v'(p) > \frac{2}{3}\delta$ in the dual orientation.

**Proof.**
1. Plugging $(a,b,c,d) = (\mathbf{1}, \lambda\mathbf{1}, \mathbf{1}, \mathbf{1})$ ($\lambda > 0$) into (2) gives a conflict-free pair $(X, Y)$ with
   $$\lambda\bigl((|X|-e(X)) - (m-g)\bigr) + \bigl(|Y| - \lambda e(Y)\bigr) \;\ge\; m - g.$$
   Since $|X| - e(X) - (m - g) \le E_{\mathrm{tot}}$ and $|Y| = \sum_v |Y_v| \le \mu \sum_v |G_v \cap O(Y_v)| = \mu e(Y)$ for every $Y \subseteq A$ (including $Y = \emptyset$), if $E_{\mathrm{tot}} = 0$ then taking $\lambda = \mu + 1$ yields $0 + (|Y| - (\mu+1)e(Y)) \le 0 < m-g$, contradiction. Thus $E_{\mathrm{tot}} \ge 1$. If $\mu E_{\mathrm{tot}} < m - g$, picking any $\lambda \in \bigl(\mu, \frac{m-g}{E_{\mathrm{tot}}}\bigr)$ makes $\lambda E_{\mathrm{tot}} < m - g$ and $|Y| - \lambda e(Y) \le 0$, contradiction. Hence $E_{\mathrm{tot}} \ge (m-g)/\mu$.
2. For any $\emptyset \ne S \subseteq O_v$, triangle-freeness gives $O(S)\setminus S \subseteq (O_v\setminus S) \cup (G_v \cap O(S))$. Applying the strict cut $x(S) + 3x(O(S)\setminus S) \ge 1 + \delta = x_v + 3d_v$ yields $3x(G_v \cap O(S)) \ge 2x(S) + x_v$. Since $x(S) \le d_v = \frac{1+\delta-x_v}{3} \le \frac{1+\delta-x_{\min}}{3}$, we obtain (4). Setting $\alpha := \frac{2}{3} + \frac{x_{\min}}{1+\delta-x_{\min}}$ and plugging $(a,b,c,d) = (\alpha x, x, x, x)$ into (2) kills the entire $X$-term ($\alpha x(X_j) - x(G_j\cap O(X_j)) \le 0$ for all $j$), while the $Y$-term is at most $\sum_i x_i a_i(x) = \delta + \sum_i x_i e_i(x)$ and the RHS equals $(1+\alpha)\delta$, giving the first bound in (5). For the second bound, restrict $C$ to $C_W = \{(i,s)\in A : i \in W_s\}$ with $W_s \subseteq I_s$ maximizing $x(W_s) - \frac{2}{3}x(G_s \cap I(W_s))$ in Theorem 1 with $(a,b,c,d) = (\frac{2}{3}x, x, x, x)$: the $X$-term remains $\le 0$, the $Y$-term is $\le \delta + \sum_i x_i e_i(x)$, and the RHS is at least $(\frac{2}{3}x^T A x - x^T G x) + \sum_s x_s\bigl(l_s - \frac{2}{3}g_s + b_s'^{(2/3)}(x)\bigr) = \frac{5}{3}\delta + \sum_s x_s b_s'^{(2/3)}(x)$. $\square$

**Comparison with Prior Work & Clarification of $g_v < d$ `[PROVED]`.**
- Astra's Theorem 1 (`astra_sat_report.md` Eq. (3)) yields $2\sum x_i \min(a_i, e_i) \ge \sum_{d_i \le g_i} x_i \kappa_i$, which degrades to $O(x_{\min}\delta)$ if almost all vertices satisfy $d_i > g_i$. Equation (5) gives a full $\frac{2}{3}\delta$ floor regardless of how few vertices satisfy $d_i \le g_i$.
- On any $d$-out-regular $C_3$-free digraph with $n = 3d + 1 - \Delta$, the exact identity $d - g_v = \Delta + (d^-(v) - d)$ combines with OAI (Seymour's SNC: $\exists v, g_v \ge |N^{++}(v)| \ge d$) to force $\min_v d^-(v) \le d - \Delta$; thus $g_v < d$ **cannot** hold at every vertex. However, in the near-in-regular regime $d^-(v) \ge d - \Delta$ everywhere (so $g_v \le d$ everywhere and $(g_v - d)_+ = 0$ identically), Theorem 2 still forces $\sum_v e_v \ge n\Delta / \mu > 0$ purely via **proper nonempty** subsets $S_v \subsetneq O_v$.

### Barrier B1: Exact Quadratic Limit of 4-Vector Pruning on $(A^T, A)$ `[BARRIER]`

In (2), taking scalar scalings $(a,b,c,d) = (\alpha x, x, x, \eta x)$ gives the exact identity
$$\mathrm{RHS}(\alpha, \eta) \;=\; (\alpha+\eta)x^T A x - (1+\alpha\eta)x^T G x \;=\; (1+\alpha\eta)\delta - (1-\alpha)(1-\eta)x^T A x.$$
Killing the $X$-side via (4) requires $\alpha \le \frac{2}{3} + O(x_{\min}) < 1$. Then:
- $\eta < 1$ makes $-(1-\alpha)(1-\eta)x^T A x = -\Theta(1) < 0$;
- $\eta = 1$ recovers (5);
- $\eta > 1$ makes the trivial full-$Y$ choice $Y=A$ grow with slope $x^T A x$, outpacing the RHS slope $(1-\alpha)x^T A x$.
Allowing arbitrary $b, d \in \mathbb{R}_{\ge 0}^V$ at $a = \frac{2}{3}x, c = x$ yields RHS $= b^T(\frac{2}{3}A - G)x + d^T(A^T - \frac{2}{3}G)x$, where $(\frac{2}{3}A - G)x \le -\frac{1}{3}x < 0$ coordinatewise by (4) at $S = O_v$, so the optimal $b$ is $b = 0$ (which gives the tautology $0 \ge -\frac{2}{3}d^T G x$). Hence Lever 1 alone cannot close $\mathrm{CH}(3)$ without an independent upper bound on $\sum_v x_v e_v(x)$.

---

## 2. Lever 2: The Triangle-Free Half-Codomain Kernel Theorem & Iterated DM Core

### Theorem 3 (Triangle-Free Half-Codomain Kernel Theorem) `[PROVED]`

Let $D = (V, A)$ be **any** finite triangle-free oriented digraph (saturation is not required) and let $a, b \in \mathbb{Z}_{>0}^V$. Assign each arc $(i,j) \in A$ the block space $\operatorname{Mat}_{a_i \times b_j}(\mathbb{F})$, giving $\operatorname{Mat}_{a,b}(A)$ of dimension $a^T A b$, and define $\operatorname{Mat}_{a,a}(G)$ (dim $a^T G a$), $\operatorname{Mat}_{b,b}(G)$ (dim $b^T G b$), and $\operatorname{Mat}_{b,a}(A^T)$ (dim $a^T A b$). Over a field $\mathbb{F}$ of generic independent arc matrices $U, V \in \operatorname{Mat}_{b,a}(A)$ (blocks $U_{r,i} \in \operatorname{Mat}_{b_r \times a_i}$, $V_{j,c} \in \operatorname{Mat}_{b_j \times a_c}$), define:
$$\begin{aligned}
L_U &: \operatorname{Mat}_{a,b}(A) \to \operatorname{Mat}_{b,b}(G), \quad B \mapsto \pi_G(U B), &
\widetilde{R}_V &: \operatorname{Mat}_{b,b}(G) \to \operatorname{Mat}_{b,a}(A^T), \quad Z \mapsto \pi_{A^T}(Z V), \\
R_V &: \operatorname{Mat}_{a,b}(A) \to \operatorname{Mat}_{a,a}(G), \quad B \mapsto \pi_G(B V), &
\widetilde{L}_U &: \operatorname{Mat}_{a,a}(G) \to \operatorname{Mat}_{b,a}(A^T), \quad Z \mapsto \pi_{A^T}(U Z),
\end{aligned}$$
the stacked operator $\mathcal{K}_{a,b}(B) := (L_U(B), R_V(B))$, and the 3-step sandwich $\mathcal{S}_{U,V}(B) := \pi_{A^T}(U B V)$. Put $r_1 = \operatorname{rk}(R_V)$, $l_1 = \operatorname{rk}(L_U)$, $t = \operatorname{rk}(\mathcal{S}_{U,V})$, and $\kappa = \operatorname{rk}(\mathcal{K}_{a,b})$. Then:

1. **(Exact $C_3$-Free Double Factorization & Transpose Duality):**
   $$\widetilde{R}_V \circ L_U \;=\; \mathcal{S}_{U,V} \;=\; \widetilde{L}_U \circ R_V, \qquad \widetilde{L}_U \;=\; R_U^T, \qquad \widetilde{R}_V \;=\; L_V^T. \tag{6}$$
   In particular, generically $\operatorname{rk}(\widetilde{L}_U) = \operatorname{rk}(R_U) = \operatorname{rk}(R_V) = r_1$ and $\operatorname{rk}(\widetilde{R}_V) = \operatorname{rk}(L_V) = \operatorname{rk}(L_U) = l_1$.
2. **(Half-Codomain Rank Bound):** Writing $\sigma_1 := a^T G a + t - 2 r_1 \ge 0$ and $\sigma_2 := b^T G b + t - 2 l_1 \ge 0$,
   $$\boxed{\quad \kappa \;=\; \operatorname{rk}(\mathcal{K}_{a,b}) \;\le\; r_1 + l_1 - t \;=\; \frac{a^T G a + b^T G b}{2} - \frac{\sigma_1 + \sigma_2}{2} \;\le\; \frac{a^T G a + b^T G b}{2}, \quad} \tag{7}$$
   cutting the codomain dimension $a^T G a + b^T G b$ **exactly in half**, and forcing
   $$\boxed{\quad \dim\ker(\mathcal{K}_{a,b}) \;\ge\; a^T A b - \frac{a^T G a + b^T G b}{2} + \frac{\sigma_1 + \sigma_2}{2} \;\ge\; a^T A b - \frac{a^T G a + b^T G b}{2}. \quad} \tag{8}$$
3. **(Unweighted Sharpening of `oai_rank_report.md` §§6–6.1):** For $a = b = \mathbf{1}$ (writing $\rho = r_1$, $\rho' = l_1$):
   $$\kappa \;\le\; \rho + \rho' - t \;\le\; g, \qquad \dim\ker(\mathcal{K}) \;\ge\; m - g,$$
   and in Astra's augmented pruning bound $\nu \le \rho + \kappa$ (Eq. (4), (15)–(16)),
   $$\nu \;\le\; \rho + \kappa \;\le\; 2\rho + \rho' - t \;\le\; \rho + g, \qquad 2(m-g) + \sum_{v\in V} e_v \;\le\; \mathcal{D} \;\le\; 2(m-g) + 2\sum_{v\in V} e_v. \tag{9}$$
4. **(Bilateral Equalizer & Coupling-Cone Corollaries):** For any positive bilateral equalizer $C_t x = C_t^T p = (1+\delta)\mathbf{1}$ ($t \in [0,1]$), taking $(a,b) = (Mp, Mx)$ and letting $M \to \infty$ (over common denominators) defines $k(p,x) := \lim_{M\to\infty} \frac{\dim\ker(\mathcal{K}_{Mp,Mx})}{M^2}$ and yields
   $$\boxed{\quad k(p,x) \;\ge\; p^T A x - \frac{p^T G p + x^T G x}{2} \;=\; \delta(t) + \mathcal{B}(t) \;=\; \delta(t) + \frac{(1-t)p^T(A-A^T)x}{3} + \frac{\|p-x\|^2}{6}. \quad} \tag{10}$$
   At $t = 1$, $k(p,x) \ge \delta + \frac{\|p-x\|^2}{6}$; thus **both** a $\mathrm{CH}(3)$ CE ($\delta > 0$) **and** a tight unbalanced graph ($\delta = 0, p \ne x$) force $k(p,x) > 0$. On any minimal weighted $\mathrm{CH}(3)$ CE ($\Pi = \delta K^{-1} > 0$), the exact congruence
   $$\Pi^T (A - G) \Pi \;=\; \frac{\delta}{3}(\Pi + 2\Pi^T) \tag{11}$$
   implies $k(\Pi z, \Pi z) \ge \delta z^T \Pi z > 0$ for every probability vector $z \in \Delta_n$.

**Proof.**
1. Because $D$ is oriented and $C_3$-free, $A^2 \subseteq A \cup G$ and $(A \cdot A) \cap A^T = \emptyset$. For any $B \in \operatorname{Mat}_{a,b}(A)$, $UB$ is supported on $A \cup G$, so $\pi_A(UB) \cdot V$ is supported on $A^2$, which misses $A^T$; hence $\pi_{A^T}(UBV) = \pi_{A^T}(\pi_G(UB)V) = \widetilde{R}_V(L_U(B))$. Symmetrically $\pi_{A^T}(UBV) = \pi_{A^T}(U\pi_G(BV)) = \widetilde{L}_U(R_V(B))$.
   For transpose duality, under the Frobenius pairing $\langle X, Y \rangle = \operatorname{tr}(X^T Y)$:
   - Fix $i \in V$. On row $i$, $R_U(B)_{i,c} = \sum_{k \in O_i \cap I_c} B_{i,k} U_{k,c}$ ($c \in G_i$), which is $I_{a_i} \otimes U[O_i, G_i]^T$ (mapping $\bigoplus_{k\in O_i} \mathbb{F}^{a_i \times b_k} \to \bigoplus_{c\in G_i} \mathbb{F}^{a_i \times a_c}$). On column $i$, $\widetilde{L}_U(Z)_{j,i} = \sum_{c \in O_j \cap G_i} U_{j,c} Z_{c,i}$ ($j \in O_i$, since $(j,i)\in A^T \iff i \to j$), which is $U[O_i, G_i] \otimes I_{a_i}$ (mapping $\bigoplus_{c\in G_i} \mathbb{F}^{a_c \times a_i} \to \bigoplus_{j\in O_i} \mathbb{F}^{b_j \times a_i}$). After transposing each block, $\widetilde{L}_U$ is identically $R_U^T$.
   - Symmetrically, fixing $j \in V$, $L_V$ is $V[G_j, I_j] \otimes I_{b_j}$ and $\widetilde{R}_V$ is $I_{b_j} \otimes V[G_j, I_j]^T$, so $\widetilde{R}_V = L_V^T$.
   Since $U$ and $V$ are independent generic matrices with identical support and block dimensions, $\operatorname{rk}(\widetilde{L}_U) = \operatorname{rk}(R_U) = \operatorname{rk}(R_V) = r_1$ and $\operatorname{rk}(\widetilde{R}_V) = \operatorname{rk}(L_V) = \operatorname{rk}(L_U) = l_1$.
2. Applying Sylvester's rank inequality (`CompositeRankBound.matrix_rank_add_rank_le_rank_mul_add_card`) to $\mathcal{S} = \widetilde{L}_U \circ R_V$ (middle dimension $a^T G a$) and to $\mathcal{S} = \widetilde{R}_V \circ L_U$ (middle dimension $b^T G b$) gives
   $$2 r_1 \le a^T G a + t, \qquad 2 l_1 \le b^T G b + t.$$
   Next, projecting $\operatorname{im}(\mathcal{K}_{a,b})$ onto its second factor gives $\kappa = \operatorname{rk}(R_V) + \dim L_U(\ker R_V)$. For every $B \in \ker R_V$, (6) gives $\widetilde{R}_V(L_U(B)) = \widetilde{L}_U(R_V(B)) = 0$, so $L_U(\ker R_V) \subseteq \operatorname{im}(L_U) \cap \ker(\widetilde{R}_V)$. By rank-nullity of $\widetilde{R}_V|_{\operatorname{im}(L_U)}$, $\dim(\operatorname{im}(L_U) \cap \ker(\widetilde{R}_V)) = \operatorname{rk}(L_U) - \operatorname{rk}(\widetilde{R}_V \circ L_U) = l_1 - t$. Thus $\kappa \le r_1 + l_1 - t$. Averaging $2 r_1 \le a^T G a + t$ and $2 l_1 \le b^T G b + t$ gives $r_1 + l_1 - t = \frac{a^T G a + b^T G b - \sigma_1 - \sigma_2}{2}$, proving (7) and (8).
3. Substitute $a = b = \mathbf{1}$ into (7)–(8) and Astra Eq. (4) ($\nu \le \rho + \kappa$).
4. The algebraic identity $p^T A x - \frac{p^T G p + x^T G x}{2} = \delta(t) + \mathcal{B}(t)$ follows from $K_t = A - G + t(A - A^T)$ and $K_t + K_t^T = J - (I + 3G)$ (cf. `astra_sat_report.md` §6.1). For (11), $A - G = \frac{1}{2}(J - (I + 3G)) + \frac{1}{2}(A - A^T)$; substituting $\Pi^T(I+3G)\Pi = pp^T - \delta(\Pi+\Pi^T)$ and $3\Pi^T(A-A^T)\Pi = \delta(\Pi^T-\Pi)$ (`neon_ch3_proof/report.md` Thm 2) gives $\Pi^T(A-G)\Pi = \frac{\delta}{2}(\Pi+\Pi^T) + \frac{\delta}{6}(\Pi^T-\Pi) = \frac{\delta}{3}(\Pi + 2\Pi^T)$. Hence for $z \in \Delta_n$, $(\Pi z)^T(A-G)(\Pi z) = \delta z^T \Pi z > 0$. $\square$

**Sharpness: Triangle-Freeness Is Strictly Necessary `[PROVED]`.** On the 4-vertex oriented graph with arcs $\{(1,0),(0,2),(0,3),(3,1),(2,3)\}$ (containing the directed triangle $1 \to 0 \to 3 \to 1$), we have $m = 5$, $g = 2$ ($G = \{(1,2),(2,1)\}$), $\rho = \rho' = 2$, and $\kappa = 4 = 2g > g$ (the four rows of $\mathcal{K}$ isolate the four distinct arcs $(0,2),(3,1),(1,0),(2,3)$). Removing $(0,3)$ restores $C_4$, raising $g$ to $4 = \kappa$.

**Remark (Secondary 3-Step Diagonal Square on $\operatorname{Mat}(G)$) `[PROVED]`.** On any $C_3$-free digraph, $(A^2 \cup GA) \cap \Delta = \emptyset$, so $\operatorname{diag}(U Z V) = \operatorname{diag}(\pi_{A^T}(U Z) V) = \operatorname{diag}(U \pi_{A^T}(Z V))$ for all $Z \in \operatorname{Mat}(G)$, giving $\operatorname{rk}\binom{\widetilde{L}_U}{\widetilde{R}_V} \le \rho + \rho' - \operatorname{rk}(Z \mapsto \operatorname{diag}(UZV))$.

### Theorem 4 (Iterated Dulmage–Mendelsohn Bi-Surplus Core & Generalized `MaxSupportKernel`) `[PROVED]`

1. **(Iterated DM Bi-Surplus Core $C^{(\infty)}(a,b)$):** Given $a, b \in \mathbb{Q}_{>0}^V$, define inductively $C^{(0)} := A$ and $C^{(r+1)} := C_{\mathrm{out}}^{(r)} \cap C_{\mathrm{in}}^{(r)}$, where for each $i \in V$, $(C_{\mathrm{out}}^{(r)})_i \subseteq C^{(r)}_i$ is the unique inclusion-minimal maximizer of $b(S) - a(G_i \cap O(S))$ over $S \subseteq C^{(r)}_i$, and for each $j \in V$, $(C_{\mathrm{in}}^{(r)})^{\mathrm{in}}_j \subseteq (C^{(r)})^{\mathrm{in}}_j$ is the unique inclusion-minimal maximizer of $a(W) - b(G_j \cap I(W))$ over $W \subseteq (C^{(r)})^{\mathrm{in}}_j$. Let $C^{(\infty)}(a,b)$ be the finite fixed point. Then for every $M$ clearing denominators of $(a,b)$ and generic $(U, V)$:
   $$\ker(\mathcal{K}_{Ma, Mb}) \;\subseteq\; \operatorname{Mat}_{Ma, Mb}\bigl(C^{(\infty)}(a,b)\bigr), \qquad (a \otimes b)\bigl(C^{(\infty)}(a,b)\bigr) \;\ge\; k(a,b) \;\ge\; a^T A b - \frac{a^T G a + b^T G b}{2}. \tag{12}$$
   Moreover, if $C^{(\infty)}(a,b) = \{(i_1,j_1),\dots,(i_r,j_r)\}$ is a **matching** (all $i_\ell$ distinct and all $j_\ell$ distinct), the blocks decouple completely and
   $$k(a,b) \;=\; \sum_{\ell=1}^r \bigl(a_{i_\ell} - b(G_{j_\ell} \cap I_{i_\ell})\bigr)_+ \bigl(b_{j_\ell} - a(G_{i_\ell} \cap O_{j_\ell})\bigr)_+. \tag{13}$$
   In particular, $C^{(\infty)}(p,x) = \emptyset \implies k(p,x) = 0 \implies \delta \le -\frac{\|p-x\|^2}{6} \le 0$.
2. **(Generalized `MaxSupportKernel` First-Order Orthogonality):** Let $(U, V) \in \operatorname{Mat}(A)^2$ attain the maximal rank of $\mathcal{K}$ (resp. $\mathcal{J}$). Then every $B \in \ker(\mathcal{K})$ and $(Y_1, Y_2) \in \ker(\mathcal{K}^T)$ satisfy
   $$\pi_{A^T}(B Y_1^T) = 0, \qquad \pi_{A^T}(Y_2^T B) = 0, \tag{14}$$
   and every $B \in \ker(\mathcal{J})$, $Y \in \ker(\mathcal{J}^T)$ satisfy $\pi_{A^T}(B Y^T) = \pi_{A^T}(Y^T B) = 0$.

**Proof.**
1. By induction on $r$: suppose $\ker(\mathcal{K}_{Ma, Mb}) \subseteq \operatorname{Mat}_{Ma,Mb}(C^{(r)})$. For each row $i$, the row block of $B$ lies in $\ker(V[C^{(r)}_i, G_i]^T)$. By the Dulmage–Mendelsohn decomposition of the generic bipartite block matrix $V[C^{(r)}_i, G_i]^T$ (whose max-matching blocks are full-rank), every right null vector is supported strictly on the DM over-constrained component, which coincides with the unique inclusion-minimal minimizer of $b(C^{(r)}_i \setminus S) + a(G_i \cap O(S))$, i.e. the unique inclusion-minimal maximizer of $b(S) - a(G_i \cap O(S))$. Symmetrically, every column $j$ of $B$ is supported on $(C_{\mathrm{in}}^{(r)})^{\mathrm{in}}_j$. Thus $\operatorname{supp}(B) \subseteq C^{(r+1)}$. When $C^{(\infty)}$ is a matching, each block $B_{i_\ell, j_\ell}$ satisfies independent left and right linear constraints of nullities $M(a_{i_\ell} - b(G_{j_\ell} \cap I_{i_\ell}))_+$ and $M(b_{j_\ell} - a(G_{i_\ell} \cap O_{j_\ell}))_+$, so the solution space is their tensor product, giving (13).
2. Let $M = \mathcal{K}(U,V)$ have maximal rank $r$, and change basis so $M = \operatorname{diag}(I_r, 0)$. Perturbing $U \mapsto U + \tau E_{a,b}$ gives $M + \tau \Delta_{a,b}$ whose Schur complement is $\tau (\Delta_{a,b})_{22} + O(\tau^2)$. Maximality of $\operatorname{rk}(M)$ forces $(\Delta_{a,b})_{22} = 0$, i.e. $\langle (Y_1, Y_2), (\pi_G(E_{a,b} B), 0) \rangle = \operatorname{tr}(Y_1^T E_{a,b} B) = (B Y_1^T)_{b,a} = 0$ for all $(a,b) \in A$. Perturbing $V \mapsto V + \tau E_{a,b}$ symmetrically yields $(Y_2^T B)_{b,a} = 0$. The same argument applies to $\mathcal{J}$. $\square$

### Deterministic 7/7 Exact Rational Certification on the Phase 4 Prime Archive `[PROVED]`

Applying Theorems 3 and 4 at $t = 1$ to all seven leading prime saturated digraphs (`prime_0`–`prime_6`, extracted verbatim from `attack2_p4_checkpoint.json` and verified prime, saturated, strongly connected, $C_4$-covered, and inclusion-free in `verify_oai_ch3.py`), $C^{(\infty)}(p,x)$ is a matching on all seven, yielding **zero-LP, zero-sampling exact rational proofs of $\delta < 0$**:

| Graph | $n$ | $C^{(\infty)}(p,x)$ | Exact $k(p,x)$ | Exact $\frac{\|p-x\|^2}{6}$ | Certified $\delta \le k - \frac{\|p-x\|^2}{6}$ | True $\delta$ |
|---|---:|---|---:|---:|---:|---:|
| `prime_0` | 12 | $\{(6,9)\}$ | $\frac{2209}{6180196} \approx 0.000357$ | $\frac{62195}{30339144} \approx 0.002050$ | $-0.001693 < 0$ | $-\frac{659}{89496} \approx -0.007363$ |
| `prime_1` | 9 | $\emptyset$ | $0$ | $\frac{26524}{7124043} \approx 0.003723$ | $-0.003723 < 0$ | $-\frac{91}{4623} \approx -0.019684$ |
| `prime_2` | 10 | $\emptyset$ | $0$ | $\frac{1397985645}{232737740041} \approx 0.006007$ | $-0.006007 < 0$ | $-\frac{19515}{482429} \approx -0.040452$ |
| `prime_3` | 12 | $\emptyset$ | $0$ | $\frac{209498309}{34261025868} \approx 0.006115$ | $-0.006115 < 0$ | $-\frac{6640}{160299} \approx -0.041423$ |
| `prime_4` | 8 | $\emptyset$ | $0$ | $\frac{969957}{132319009} \approx 0.007330$ | $-0.007330 < 0$ | $-\frac{569}{11503} \approx -0.049465$ |
| `prime_5` | 10 | $\{(3,4),(5,9)\}$ | $\frac{170302620}{64697483449} \approx 0.002632$ | $\frac{24638190}{2812934063} \approx 0.008759$ | $-0.006127 < 0$ | $-\frac{13059}{254357} \approx -0.051341$ |
| `prime_6` | 8 | $\emptyset$ | $0$ | $\frac{2673}{157609} \approx 0.016960$ | $-0.016960 < 0$ | $-\frac{68}{397} \approx -0.171285$ |

### Barrier B2: Sharp Obstructions in Lever 2 `[BARRIER]`

1. **(Prime + Saturated + Inclusion-Free $\not\Rightarrow \ker\mathcal{K}=0$ or $\operatorname{coker}\mathcal{J}=0$):** Under uniform weights, both `prime_2` ($n=10, m=31, g=28, \rho=\rho'=24, t=20, \kappa=\operatorname{rk}\mathcal{J}=28, \dim\ker\mathcal{K}=3$) and `prime_3` ($n=12, m=46, g=40, \rho=31, \rho'=32, t=24, \kappa=\operatorname{rk}\mathcal{J}=39, \dim\ker\mathcal{K}=7, \dim\operatorname{coker}\mathcal{J}=1$) are strictly prime, saturated, strongly connected, $C_4$-covered, and inclusion-free, yet exhibit large stacked kernels (exact support $C^{(\infty)}(1,1)$ of sizes $8$ and $14$ respectively) and even a nontrivial cokernel of $\mathcal{J}$ on `prime_3`.
2. **(Universal $k(p,x) \le \frac{\|p-x\|^2}{6}$ Fails):** On a legal 4-block cyclic $C_4$ substitution with shortfalls $\varepsilon = (0, \frac{1}{5}, \frac{1}{5}, 0)$ (so $M = \operatorname{diag}(1, \frac{4}{5}, \frac{4}{5}, 1) + 3A_{C_4}$), the exact positive equalizers give $\delta = -\frac{52}{2061}$, while the cross-block rectangular kernel density of $\mathcal{K}_{p,x}$ is
   $$k_{\mathrm{join}}(p,x) \;=\; \sum_{i=0}^3 (p_i - x_{i-1})_+ (x_{i+1} - p_{i+2})_+ \;=\; \frac{1681}{4247721} \;\approx\; 0.000396 \;>\; \frac{221}{1415907} \;\approx\; 0.000156 \;=\; \frac{\|p-x\|^2}{6}$$
   (ratio $\frac{1681}{663} \approx 2.5354$; on $N$-vertex regular block realizations, $\frac{\|p_{\mathrm{vtx}}-x_{\mathrm{vtx}}\|^2}{6} = O(1/N) \to 0$ while $k_{\mathrm{join}}$ stays constant $\frac{1681}{4247721}$). Likewise on `prime_0` at $t = 0, \frac{1}{4}$, $k(p(t),x(t))$ slightly exceeds $\mathcal{B}(t)$ even though Directed Coffee Drop $\mathcal{R}(t) < \mathcal{B}(t)$, proving $k(p,x)$ and $\mathcal{R}$ are incomparable.
3. **(Astra Theorem 2 Compensator Transparency):** On Astra's 4-block compensator $M = \operatorname{diag}(1+a, 1-\frac{a}{3}, 1-\frac{a}{3}, 1-\frac{a}{3}) + 3A_{C_4}$ ($a > 0$), $p_i - x_{i-1}$ and $x_{i+1} - p_{i+2}$ have opposite signs on every join, giving $k_{\mathrm{join}} = 0$ identically; hence $\ker(\mathcal{K}_{p,x})$ sees straight through the compensator into Block 0.

---

## 3. Lever 3: Parameterized `ExtremalContradiction` & Exact Sign Obstruction

### Exact 4-Vector Parameterized Gain Identity `[PROVED]`

Apply Theorem 1 with constant weights $(a,b,c,d) = (t, s, 1, 1)$ ($t, s > 0$), giving pruning weights $(\alpha, \beta, \gamma_Z, \gamma_H) = (ts, 1, s, t)$ subject to the **exact determinant invariant** $\alpha\beta = \gamma_Z\gamma_H$. Maximizing $M(P, Q) = ts|P| + |Q| + s u(P, Q)$ ($u = N^2 - |\mathcal{L}_{r_1}(P)| - |\mathcal{R}_{r_2}(Q)|$) and passing to $R = \Omega \setminus \mathcal{R}_{r_2'}\mathcal{R}_{r_2}(Q)$, $C = \Omega \setminus \mathcal{L}_{r_1'}\mathcal{L}_{r_1}(P)$ (with $H(R,C) \subseteq \operatorname{uncov}(P,Q)$) yields $M(P', Q') > M(P, Q)$ whenever
$$(t-1)(s-1)N^2 + \Bigl((s+t)|\mathcal{L}_{r_1}(P)| - ts|P| - |\mathcal{L}_{r_1'}\mathcal{L}_{r_1}(P)|\Bigr) + \Bigl((s+t)|\mathcal{R}_{r_2}(Q)| - |Q| - ts|\mathcal{R}_{r_2'}\mathcal{R}_{r_2}(Q)|\Bigr) \;>\; 0. \tag{15}$$
- **One-Axis Sign Fix `[PROVED]`:** At $(t, s) = (1, 2)$ ($\lambda = 2$, $r_1 = A$), the first parenthesis is $3|O(U)| - 2|U| - |r_1'O(U)| \ge 3|O(U)| - 2|U| - N > 0$ on every amplified $\mathrm{CH}(3)$ CE satisfying Astra Eq. (8) ($3|O(U)| > N + 2|U|$) — fixing the sign of Astra Eq. (8) unconditionally on the $P$-axis for *every* $r_1'$.

### Barrier B3: Universal Obstructions to Two-Axis $V^2$ `ExtremalContradiction` `[BARRIER]`

1. **(Bilinear Sign Cancellation on Both Axes):** Substituting Astra Eq. (8) ($|\mathcal{L}_A(P)| > \frac{N^2+2|P|}{3}$, $|\mathcal{R}_A(Q)| > \frac{N^2+2|Q|}{3}$) and trivial upper bounds $|\Phi_R|, |\Phi_L| \le N^2$ into (15) cancels $ts$ identically and reduces the $N^2$-coefficient to
   $$(t-1)(s-1) + \frac{2(s+t)}{3} - 1 - ts \;=\; -\frac{s+t}{3} \;<\; 0 \qquad (\forall t, s > 0).$$
2. **(Complete Classification of Basic Relation Pairs on $D_{15}$-Amplifications):** For diagonal-seeded admissibility ($\Delta \subseteq P, Q$), diagonal retention and isolation under pruning axes $(r_1', r_2')$ require $r_1' \subseteq r_2$, $r_2' \subseteq r_1$, $(r_1 \circ r_1')\cap\Delta = (r_2 \circ r_2')\cap\Delta = \emptyset$. For every non-ordinary maximal pair from $\{\Delta, A, A^T, G\}$ — namely $(A \cup G, A)$, $(G, A)$, and $(A \cup A^T, G)$ — on any $D_{15}$-amplification (which preserves Astra Eq. (8) and satisfies $A^2 = A \cup G$, $A^3 = \Omega\setminus\Delta$) we have $r_1 \circ r_1' = r_2 \circ r_2' = \Omega \setminus \Delta$, collapsing candidates immediately to $R = C = \Delta$ with negative gain.
3. **(Exact Unseeded $(1,1)$ Update on $D_{15}$-Amplifications):** Under $A^2 = A \cup G$, every diagonal-admissible pair for $(A, A)$ is $(\Delta \cup X^T, \Delta \cup Y)$ with $E(X)^T \cap E(Y) = \emptyset$, and its candidate map is $R = \Delta \cup \widetilde{X}^T$, $C = \Delta \cup \widetilde{Y}$ where $\widetilde{X} = \{(j,p)\in A : Y_p \subseteq O_j\}$ and $\widetilde{Y} = \{(i,s)\in A : X_s \subseteq O_i\}$. In particular, $(\Delta \cup A^T, \Delta)$ is an exact conflict-free fixed point ($R = P$, $C = Q$, $Z = H = \emptyset$) whose gain in (15) is $-(\gamma_Z+\gamma_H)n = -(s+t)n < 0$ for all $(t,s) > 0$.

---

## 4. Exact Remaining Open Target `[OPEN]`

Combining Theorems 2, 3, and 4 sharpens the open algebraic target of `oai_rank_report.md` §10 from $\ker(\mathcal{J}_w)$ to the **much more rigid** stacked kernel $\ker(\mathcal{K}_{p,x}) = \ker(R_V) \cap \ker(L_U)$ supported strictly inside the iterated DM bi-surplus core $C^{(\infty)}(p,x)$:

> **Sharpest Remaining Open Problem (`[OPEN]`):** On a **minimal prime saturated** weighted $\mathrm{CH}(3)$ CE $(D, x, p)$ (with $\delta > 0$, $\Pi = \delta K^{-1} > 0$, strict cuts (4), and $\mathrm{supp}(\ker\mathcal{K}_{p,x}) \subseteq C^{(\infty)}(p,x)$), prove **either**:
> $$k(p,x) \;<\; \delta + \frac{\|p-x\|^2}{6}, \qquad \text{or} \qquad \exists z \in \Delta_n:\; k(\Pi z, \Pi z) \;<\; \delta\, z^T \Pi z.$$
> By Theorem 3 (Eqs. (10)–(11)), either inequality closes unrestricted $\mathrm{CH}(3)$ unconditionally (and the $t=1$ inequality with $\delta = 0$ closes Tight-Balance Rigidity). Barrier B2 proves that any proof must invoke **primality + strict cuts ($\delta \ge 0$)** directly, since $k(p,x) > \frac{\|p-x\|^2}{6}$ already occurs on modular 4-block graphs with $\delta < 0$.

---

## 5. Exact Verification Table (`verify_oai_ch3.py`) `[PROVED]`

Reproduce via `python -B -W error research/dag_ch/neon_oai_ch3_closure/verify_oai_ch3.py` (exit code `0`, deterministic, zero external file I/O):

| Fixture | $n$ | $m$ | $g$ | $\rho$ | $\rho'$ | $t = \operatorname{rk}\mathcal{S}$ | $\rho+\rho'-t$ | $\kappa = \operatorname{rk}\mathcal{K}$ | $\dim\ker\mathcal{K}$ | $\operatorname{rk}\mathcal{J}$ | $\nu$ | $\rho+\kappa$ | $\rho+g$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $C_4$ | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 0 | 4 | 8 | 8 | 8 |
| $C_7^{1,2}$ | 7 | 14 | 14 | 14 | 14 | 14 | 14 | 14 | 0 | 14 | 28 | 28 | 28 |
| $C_{10}^{1,2,3}$ | 10 | 30 | 30 | 30 | 30 | 30 | 30 | 30 | 0 | 30 | 60 | 60 | 60 |
| $D_{15}$ | 15 | 60 | 90 | 60 | 60 | 60 | 60 | 60 | 0 | 60 | 120 | 120 | 150 |
| `Sat14` | 14 | 44 | 94 | 34 | 34 | 24 | 44 | 44 | 0 | 44 | 74 | 78 | 128 |
| `disc6` | 6 | 11 | 8 | 7 | 7 | 6 | 8 | 8 | 3 | 8 | 14 | 15 | 15 |
| `prime_0` | 12 | 43 | 46 | 39 | 39 | 34 | 44 | 43 | 0 | 43 | 78 | 82 | 85 |
| `prime_1` | 9 | 23 | 26 | 21 | 21 | 19 | 23 | 23 | 0 | 23 | 42 | 44 | 47 |
| `prime_2` | 10 | 31 | 28 | 24 | 24 | 20 | 28 | 28 | 3 | 28 | 48 | 52 | 52 |
| `prime_3` | 12 | 46 | 40 | 31 | 32 | 24 | 39 | 39 | 7 | 39 | 62 | 70 | 71 |
| `prime_4` | 8 | 18 | 20 | 16 | 16 | 14 | 18 | 18 | 0 | 18 | 32 | 34 | 36 |
| `prime_5` | 10 | 27 | 36 | 25 | 25 | 21 | 29 | 27 | 0 | 27 | 50 | 52 | 61 |
| `prime_6` | 8 | 17 | 22 | 15 | 15 | 10 | 20 | 17 | 0 | 17 | 32 | 32 | 37 |
| *Non-TF 4v* | 4 | 5 | 2 | 2 | 2 | — | — | **4** | 1 | 2 | — | — | — |

All ranks agree identically across $\mathbb{F}_{1000000007}$ and $\mathbb{F}_{1000000009}$ (and over $\mathbb{Q}$ on `C_4`, `disc6`, non-uniform weighted tests, and the 4-vertex non-TF control).
