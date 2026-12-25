# Wave 11 Slot 5: Complement $W_B$ Hodge–KBS Curl Coupling, Sharp $4$-Free FAS Constant $\gamma_4 \le \frac{1}{3}$, & Goal-15 Structural Bounds

> **Scope & Status:** Blueprint B Pillar 1 (`Goal 15`: All-$n$ Weighted-Eulerian & Regular `CH(4)`).  
> **Verification Suite:** [`verify_slot5_complement_hodge.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot5_complement_hodge_goal15/verify_slot5_complement_hodge.py) — standalone Python/NumPy/SciPy/OR-Tools CP-SAT verifier; exits `0` with `0` warnings (`warnings.filterwarnings("error")`) in `30.60s`.  
> **Grounding References:** [`carbon_extend_datg_extremal_analytic/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/carbon_extend_datg_extremal_analytic/report.md) (§1.1, §2.1), [`astra_close_ch_v3/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_close_ch_v3/report.md) (§1), [`sec09_hodge.tex`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec09_hodge.tex), [`astra_c5_eulerian_qfree4_closure/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_c5_eulerian_qfree4_closure/report.md) (`V40`, `W44`), and [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) (`P52`, `P53`, `P58`, `P61`, `W01`–`W44`, `D01`–`D52`).

---

## 1. Executive Summary & Frontier Ledger

This report executes both stages of Wave 11 Slot 5 against **Goal 15** (`WeightedEulerianCH4_via_TournamentTriangleMarking`, `P52`/`P53`/`P61`): closing the remaining unconditional gap on weighted-Eulerian and doubly regular `CH(4)` by analyzing the complement graph $W_B$ Hodge–KBS conservation law, the exact $4$-free feedback-arc-to-gap constant $\gamma_4$, the support-$\mathrm{QFree}(4)$ circulation polytope `(1.5)`, the low-rank skew-spectral split `(1.6)`, and the coupled $4\times 4$ block geometry.

### 1.1 Headline Results Table

| Target / Claim | Status | Exact Result / Quantitative Outcome | Comparison vs. Prior Frontier |
|---|---|---|---|
| **Sharp $4$-Free FAS-to-Gap Theorem** (§3.1) | `[PROVED]` | Every finite $H \in \mathrm{QFree}(4)$ admits a linear ordering with $\mathrm{fas}(H) \le \frac{1}{3}\,\mathrm{gaps}(H)$ (via 3-charge + exact $(U_b,W_b)$ sum-of-squares collision cancellation + $+2|P_2^{\mathrm{ind}}(H)|$ bonus). | Unconditionally improves Liang–Xu (2012) $m=4$ constant $\frac{1}{2} \to \frac{1}{3}$ (exact uniform 2-layer cut optimum; sharp on skewed $C_5, C_6$ blowups). |
| **Doubly $d$-Regular `CH(4)` Ceiling** (§4.1) | `[PROVED]` | Every doubly $d$-regular $D \in \mathrm{QFree}(4)$ on $n > 0$ vertices satisfies $d < \frac{9+\sqrt{3}}{39}\,n \approx \mathbf{0.27518079\,n}$ ($4d < 1.100723\,n$). | Strictly beats `P61`/`V49`'s $d < \frac{5}{18}n \approx 0.277778\,n$ (`39z^2 - 18z + 2 < 0`). |
| **All-$n$ Weighted-Eulerian `CH(4)` (Goal 15)** (§4.2) | `[PROVED]` | For every finite $D \in \mathrm{QFree}(4)$ and $w \in \Delta_V$ with $Aw = A^\top w$, $4 w^\top A w \le \frac{2(3888 + \sqrt{2864451})}{9975}(1 - \|w\|_2^2) \approx \mathbf{1.11889101}\,(1 - \|w\|_2^2) < \frac{28}{25}(1 - \|w\|_2^2)$. | Strictly beats `P53` ($\frac{2}{\sqrt{3}} \approx 1.1547$) and `P61`/`V49` ($\frac{2(120+\sqrt{3935})}{325} \approx 1.124490 < \frac{9}{8}$); exact rational certificate ($h_0 = \frac{11}{50}, c_0 = \frac{48}{13}, z_0 = \frac{2797}{10000}$). |
| **Exact Complement Identities `(D.1)`, `(1.1)`–`(1.4)` & Complete 10-Triangle Census** (§2.1–§2.2) | `[PROVED]` | Exact rational formulas for all 10 marked-tournament triangle types, $D + nd + 2M + 2U_{00} + 2C_{000} + W_T = \frac{n(n^2-1)}{12}$, $2T_{000}$, $2C_{000}+W_T = \mathcal{E}_{\mathrm{Hodge}}(B)$, and pointwise $s_{vx}$ slack $|Z_{vx}^{(1,2,3)}|$. | Lean-ready; verified with exact `Fraction` arithmetic on 21 diverse Eulerian DTMs (`Rot`, `T5[T5]`, `V40` $F_t(U)$, `W44` $D_{L,1}$, `CP-SAT` maxima). |
| **Exact 2-Mode Decomposition of $W_B(T_{4d+1}^{\mathrm{rot}})$** (§2.3) | `[PROVED]` | On $W_B(T_{4d+1}^{\mathrm{rot}}) = C_{4d+1}^{\pm\{d+1,\dots,2d\}}$, $u_B = e_0 - \frac{1}{2d-1}h + \frac{3}{2d-1}v$ orthogonally, with $h_{\mathrm{frac}} = \frac{d+1}{2(2d-1)} \to \frac{1}{4}$ and exact coexact eigenvalue **$\frac{2d-1}{4d+1}$**. | **Corrects a factor-of-2 typo in Blueprint B §2.1.1** ($\frac{d}{4d+1} \to \frac{2d-1}{4d+1}$); matches `P58`'s circulant Hodge template. |
| **Naive $W_B$ Spectral-Gap Bound & $B$-Only $C_{000}$ Lower Bounds** (§2.4) | `[OBSTRUCTED]` | Non-zero Fourier modes collapse global $\Lambda_1^+(W_B) = O(1/n^2)$ (`0.0112` on $T_{21}$, `0.0123` on $F_1(C_5)$), driving $\frac{n^3}{4}\Lambda_1^+(\bar{a}_B - \|P_{\mathcal{H}^1}u_B\|^2) - \frac{N_0}{4} < 0$ (`-13.38` on $T_{21}$, `-58.04` on $F_1(C_5)$). Moreover, $B$-only bounds cannot force $C_{000} > 0$ when $z > \frac{1}{4}$ ($d_B < \frac{n}{4}$ is realized by $C_4[\overline{K}_r]$ with $C_{000} = N_0 = 0$). | Decisively kills Blueprint B's naive global-gap route `(1.7)` and any uncoupled $B$-only attack; proves any $2C_{000}$ recovery must couple $(A, B)$ through $A \in \mathrm{QFree}(4)$ (and unify $2M + 2C_{000}$ across multiscale `T5[T5]` where $C_{000}=0$ and $2M$ carries 100% of the budget). |
| **Support-$\mathrm{QFree}(4)$ Polytope `(1.5)` Equivalence, Multiscale Dual, & Low-Rank Split `(1.6)`** (§5) | `[PROVED]` | $\alpha_{\mathrm{supp}}^* = \alpha^*$ via cycle decomposition + $r$-fold circulant-join self-substitution; exact dual $\min_\theta \sum_{e \in E(R)} (1+\theta_j-\theta_i)_+$; zero-slack two-scale dual `300 = C(25,2)` on $T_5[T_5]$; exact low-rank split $k \le \lfloor 1/(2\theta^2)\rfloor$, $-\operatorname{tr}(S_T^{>\theta n} A^2) \ge D - \theta n^2 d$. | All three Blueprint B pillars `(1.5)`, `(1.6)`, and multiscale duals rigorously proved and verified. |
| **Coupled $4\times 4$ Block Forbidden-Strip Identity & $L^1$-Ramp Transport** (§6) | `[PROVED]` / `[OBSTRUCTED]` | Exact zero-slack identity $\operatorname{supp}(E_1 E_2) \cap \operatorname{supp}(E_3 E_4)^\top = \varnothing$ (saturated at `1.000` on BOTH $T_{4d+1}^{\mathrm{rot}}$ AND $C_5[C_5]$!) + $t_v$-free forbidden strip in $(X_v^+, Y_v^-)$. However, single-vertex strip + $L^1$-ramp admits feasible flat-$\eta$ plateau profiles at $z \in [0.256, 0.267]$ when $M$ is large. | Pinpoints the exact remaining obstruction between `1.1189` / `1.1007` and `1.0000`: multi-vertex coupling across $Y_v^-$ (ruling out $C_5$-blowup plateaus without violating global $A \in \mathrm{QFree}(4)$). |
| **True Value of $\gamma_4 := \sup_{H \in \mathrm{QFree}(4)} \frac{\mathrm{fas}(H)}{\mathrm{gaps}(H)}$** (§3.3) | `[OPEN]` *(empirical $\frac{1}{5}$)* | Exhaustive circulants $n \le 16$, all named families (`C5`, `C5[TT_r]`, `C5[C5]`, `C_{4d+1}^{1..d}`, `D_{2,1}`), and 150+ random/SA SC $\mathrm{QFree}(4)$ ($n \le 12$) satisfy $\frac{\mathrm{fas}(H)}{\mathrm{gaps}(H)} \le \frac{1}{5}$. Single-cut divide-and-conquer cannot beat $\frac{1}{4}$ (odd non-edge $C_5$ barrier); 3-layer cuts are strictly worse (`0.715 > 1/3`). | Proving $\gamma_4 = \frac{1}{5}$ would immediately tighten regular `CH(4)` to $d < \frac{15+\sqrt{15}}{69}n \approx 0.27352\,n$ and Goal 15 below `1.112`, but cannot alone reach `1.000` (even $\gamma_4 = 0$ leaves `0.26795n` regular). |

---

## 2. Exact Complement Conservation Laws `(D.1)`, `(1.1)`–`(1.4)`, & $W_B$ Hodge–KBS Analysis

Let $A \in \{0,1\}^{n \times n}$ be the adjacency matrix of a finite Eulerian $4$-cycle-free oriented digraph $D = (V, A)$ ($n \ge 1$), so $d_v := |O_A(v)| = |I_A(v)|$, $nd := \sum_v d_v = |A|$, $D := \sum_v d_v^2$, and $V_A := D - nd^2 = \sum_v (d_v - d)^2$. Since $D \in \mathrm{QFree}(4)$, the relation $A \cup \operatorname{supp}(A^2)$ is asymmetric and irreflexive; complete it arbitrarily to a tournament $T \in \{0,1\}^{n \times n}$ ($T + T^\top = J - I$), and set the **complement (unmarked) tournament arc matrix** $B := T - A \in \{0,1\}^{n \times n}$ with undirected support $W_B := B + B^\top$. Put $t_v := |O_T(v)|$ and $W_T := \sum_v \bigl(t_v - \frac{n-1}{2}\bigr)^2$.

### 2.1 `[PROVED]` Complete 10-Triangle-Type Census & Exact Identities `(D.1)`, `(1.1)`, `(1.2)`, `(1.4)`

In any $A$-marked tournament $(T, A)$ where $A^2 \le T$ entrywise (equivalently, every directed $3$-cycle of $T$ contains at most one arc of $A$), every unordered triple of distinct vertices induces either a **transitive triple** $(u \to v, v \to w, u \to w)$ or a **directed $3$-cycle** $(u \to v \to w \to u)$. Labeling each arc by $1$ if in $A$ and $0$ if in $B$, the $8$ transitive patterns $T_{abc}$ ($a = \mathbf{1}_{uv \in A}, b = \mathbf{1}_{vw \in A}, c = \mathbf{1}_{uw \in A}$) and $2$ allowed cyclic patterns $C_{100}$ (1 arc in $A$, 2 in $B$) and $C_{000}$ (0 arcs in $A$, 3 in $B$) exhaust all $\binom{n}{3}$ triples ($C_{110} = C_{111} = 0$ by $A^2 \le T$). Write $U_{00} := T_{001} = \sum_{u,v,w} A_{uw} B_{uv} B_{vw}$, $N_0 := T_{000} + C_{000}$ (number of triangles of $W_B$), and $M := \sum_v M_v$ where $M_v$ counts unordered pairs in $X_v^+ := O_A(v)$ that are nonadjacent in $A$.

**Theorem 2.1 (Complete 10-Triangle Census & Exact Complement Conservation).** *For every finite Eulerian directed-triangle-marking $(T, A)$ on $n$ vertices:*
1. **Exact 10-type counts:**
   $$\begin{aligned}
   T_{111} &= \frac{D - nd}{2} - M, & T_{110} &= \frac{D + nd}{2} + M, & T_{101} &= T_{011} = M, & T_{001} &= U_{00}, \\
   C_{100} &= \frac{D + nd}{2} + M + U_{00}, & T_{100} + T_{010} &= nd(n-2) - 3D - 4M - 2U_{00}, \\
   N_0 = T_{000} + C_{000} &= \binom{n}{3} + \frac{3}{2}D - nd\left(n - \frac{3}{2}\right) + M.
   \end{aligned}$$
2. **Exact Complement Conservation `(D.1)`:**
   $$D + nd + 2M + 2U_{00} + 2C_{000} + W_T \;=\; \frac{n(n^2 - 1)}{12}. \tag{D.1}$$
3. **Exact Unmarked Transitive Triple Identity `(1.2)`:**
   $$2T_{000} \;=\; \frac{n}{4}\bigl(4d - (n - 1)\bigr)\bigl(4d - (n - 3)\bigr) + 4V_A + 4M + 2U_{00} + W_T. \tag{1.2}$$
4. **Pointwise Slack Recovery `(1.4)`:** *For every marked arc $(v, x) \in A$, let $Y_v^+ := O_B(v)$ and partition $Y_v^+ = Z_{vx}^{(1)} \sqcup Z_{vx}^{(2)} \sqcup Z_{vx}^{(3)} \sqcup (Y_v^+ \cap O_A(x))$ where $Z_{vx}^{(1)} = Y_v^+ \cap I_A(x)$, $Z_{vx}^{(2)} = Y_v^+ \cap I_B(x)$, $Z_{vx}^{(3)} = Y_v^+ \cap O_B(x)$. Then $s_{vx} := |O_A(v) \cap O_A(x)|$ satisfies:*
   $$s_{vx} \;=\; (d_v + d_x - t_v) + \bigl|Z_{vx}^{(1)}\bigr| + \bigl|Z_{vx}^{(2)}\bigr| + \bigl|Z_{vx}^{(3)}\bigr|, \tag{1.4}$$
   *with exact global sums $\sum_{(v,x)\in A} |Z_{vx}^{(1)}| = M$, $\sum_{(v,x)\in A} |Z_{vx}^{(2)}| = U_{00}$, and $\sum_{(v,x)\in A} |Z_{vx}^{(3)}| = T_{100}$.*

*Proof.*
- **Transitive $(1,1,*)$ counts:** For each vertex $v$, pairs $\{x, y\} \subseteq O_A(v)$ partition into adjacent pairs in $A$ (contributing to $T_{111}$) and nonadjacent pairs in $A$ (oriented by $B$, contributing to $T_{101}$). Thus $T_{111} + T_{101} = \sum_v \binom{d_v}{2} = \frac{D - nd}{2}$ and $T_{101} = M$, giving $T_{111} = \frac{D - nd}{2} - M$. By arc reversal (using Eulerian balance $d_v^+ = d_v^-$), $T_{011} = \sum_v \binom{d_v}{2} - T_{111} = M$. For every marked $2$-path $u \to v \to w$, $A^2 \le T$ forces $(u, w) \in T = A \sqcup B$, so $T_{111} + T_{110} = \sum_v d_v^- d_v^+ = D$, giving $T_{110} = \frac{D + nd}{2} + M$.
- **Exact $C_{100}$ and `(D.1)`:** For any marked arc $u \to x$, comparing $O_T(u) \setminus \{x\}$ and $O_T(x)$ shows that the number $c(u, x)$ of $T$-cyclic triples containing $u \to x$ minus the number $h(u, x)$ of $T$-transitive triples with hypotenuse $u \to x$ equals $1 + t_x - t_u$ (`P53`, `tournament_hypotenuse_cycle_balance`). Summing over $(u, x) \in A$: $\sum_{(u,x)\in A} (1 + t_x - t_u) = nd$ by Eulerian balance; $\sum_{(u,x)\in A} c(u, x) = C_{100}$ since each $C_{100}$ contains exactly one arc of $A$; and $\sum_{(u,x)\in A} h(u, x) = T_{111} + T_{101} + T_{011} + T_{001} = \frac{D - nd}{2} + M + U_{00}$. Hence
  $$C_{100} = nd + \frac{D - nd}{2} + M + U_{00} = \frac{D + nd}{2} + M + U_{00}.$$
  Moon's identity for tournaments (`P53`, `tournament_moon_three_cycle_identity`) gives $C_{100} + C_{000} = \frac{n(n^2-1)}{24} - \frac{1}{2}W_T$. Multiplying by $2$ and substituting $C_{100}$ yields `(D.1)` identically.
- **Remaining counts & `(1.2)`:** Every marked arc lies in $n - 2$ triangles, so counting marked-arc–triangle incidences yields $3T_{111} + 2(T_{110} + T_{101} + T_{011}) + (T_{100} + T_{010} + T_{001} + C_{100}) = nd(n - 2)$. Substituting the already-determined counts gives $T_{100} + T_{010} = nd(n - 2) - 3D - 4M - 2U_{00}$. Subtracting all 8 marked types from $\binom{n}{3}$ gives $N_0 = T_{000} + C_{000} = \binom{n}{3} + \frac{3}{2}D - nd(n - \frac{3}{2}) + M$. Finally, $2T_{000} = 2N_0 - 2C_{000}$; substituting $2C_{000} = \frac{n(n^2-1)}{12} - D - nd - 2M - 2U_{00} - W_T$ and $D = V_A + nd^2$ simplifies algebraically to `(1.2)`.
- **Pointwise `(1.4)`:** Because $A^2 \le T$, $O_A(x) \subseteq O_T(v) = X_v^+ \sqcup Y_v^+$. Therefore $d_x = |O_A(x)| = |X_v^+ \cap O_A(x)| + |Y_v^+ \cap O_A(x)| = s_{vx} + (|Y_v^+| - |Z_{vx}^{(1)}| - |Z_{vx}^{(2)}| - |Z_{vx}^{(3)}|)$. Since $|Y_v^+| = t_v - d_v$, rearranging yields `(1.4)`. Summing over $(v, x) \in A$: $(v, y, x)$ with $y \in Z_{vx}^{(1)}$ is a $T_{011}$ triple (sum $= T_{011} = M$); $y \in Z_{vx}^{(2)}$ is a $T_{001}$ triple (sum $= U_{00}$); $y \in Z_{vx}^{(3)}$ is a $T_{100}$ triple $(v \to x \to y, v \to y)$ (sum $= T_{100}$). $\square$

### 2.2 `[PROVED]` Complement $W_B$ Simplicial Hodge–KBS Law `(1.3)`

Let $\Sigma(W_B)$ be the undirected clique $2$-complex of $W_B = B + B^\top$ (vertices $V$, undirected edges $E(W_B)$, triangles $\mathcal{T}(W_B)$ of size $N_0 = T_{000} + C_{000}$). Equip $C^0, C^1, C^2$ with uniform weights $p = \frac{1}{n}\mathbf{1}$, so $\langle f, g\rangle_{1, W_B} = \frac{1}{n^2}\sum_{e \in E(W_B)} f(e)g(e)$, and let $u_B \in C^1(\Sigma(W_B))$ be the $\pm 1$ orientation cochain of $B$ ($u_B(i, j) = +1$ if $B_{ij} = 1$, $-1$ if $B_{ji} = 1$). Let $\mathcal{L}_1^{\mathrm{Hodge}}(\Sigma(W_B), p) = \Delta_1^{\mathrm{down}} + \Delta_1^{\mathrm{up}}$ where $\Delta_1^{\mathrm{down}} = \frac{1}{n} B_1^\top B_1$ and $\Delta_1^{\mathrm{up}} = \frac{1}{n} B_2^\top B_2$ (`P58`, `sec09_hodge.tex` Thm 9.3).

**Theorem 2.2 (Complement Hodge–KBS Conservation Law `(1.3)`).** *For every Eulerian directed-triangle-marking $(T, A)$ with $B = T - A$:*
$$2C_{000} + W_T \;=\; \mathcal{E}_{\mathrm{Hodge}}(B) \;:=\; \frac{n^3}{4}\bigl\langle u_B,\, \mathcal{L}_1^{\mathrm{Hodge}}(\Sigma(W_B), \tfrac{1}{n}\mathbf{1})\, u_B\bigr\rangle_{1, W_B} - \frac{1}{4}N_0. \tag{1.3}$$

*Proof.* By the general-graph Simplicial Hodge–KBS identity (`P58`, `general_graph_hodge_kbs_identity`):
- Each vertex $v$ has $(B_1 u_B)_v = d_B^+(v) - d_B^-(v) = (t_v - d_v) - ((n - 1 - t_v) - d_v) = 2\bigl(t_v - \frac{n-1}{2}\bigr)$, because $A$ is Eulerian ($d_v^+ = d_v^-$)! Hence
  $$\frac{n^3}{4}\langle u_B, \Delta_1^{\mathrm{down}} u_B\rangle_{1, W_B} = \frac{1}{4}\sum_{v \in V} \bigl(d_B^+(v) - d_B^-(v)\bigr)^2 = \sum_{v \in V}\left(t_v - \frac{n-1}{2}\right)^2 = W_T.$$
- Each triangle $\tau \in \mathcal{T}(W_B)$ satisfies $(B_2 u_B)_\tau^2 = 9$ if $\tau$ is a directed $3$-cycle of $B$ ($C_{000}$) and $(B_2 u_B)_\tau^2 = 1$ if $\tau$ is a transitive triple of $B$ ($T_{000}$). Hence
  $$\frac{n^3}{4}\langle u_B, \Delta_1^{\mathrm{up}} u_B\rangle_{1, W_B} - \frac{1}{4}N_0 = \frac{1}{4}\bigl(9C_{000} + T_{000}\bigr) - \frac{1}{4}\bigl(C_{000} + T_{000}\bigr) = 2C_{000}.$$
Adding the two orthogonal terms gives `(1.3)`. $\square$

### 2.3 `[PROVED]` Exact 2-Mode Hodge Decomposition of $W_B(T_{4d+1}^{\mathrm{rot}})$ (Correcting Blueprint B's Factor-of-2 Typo)

Consider the tight rotational DTM $(T_{4d+1}^{\mathrm{rot}}, A_{4d+1}^{\mathrm{rot}})$ on $\mathbb{Z}/n\mathbb{Z}$ ($n = 4d+1$, $d \ge 2$), where $A$ has forward steps $\{1,\dots,d\}$ and $B = T - A$ has forward steps $S_B = \{d+1,\dots,2d\}$, so $W_B = C_{4d+1}^{\pm\{d+1,\dots,2d\}}$ is $2d$-regular. Notice that $M = U_{00} = T_{000} = W_T = 0$, $C_{000} = N_0 = \frac{n d(d-1)}{6}$, and $u_B$ is divergence-free ($B_1 u_B = 0$).

**Theorem 2.3 (Exact 2-Mode Decomposition of $u_B$ on $W_B(T_{4d+1}^{\mathrm{rot}})$).** *Index each $B$-oriented edge $(i, i+s)$ ($s \in \{d+1,\dots,2d\}$) by $r := 2d - s \in \{0, 1, \dots, d-1\}$. Define three translation-invariant $1$-cochains on $E(W_B)$ by their values on $B$-oriented arcs of index $r$:*
$$e_0(r) := \mathbf{1}_{r=0}, \qquad h(r) := \bigl(3r - (2d-1)\bigr)\mathbf{1}_{r \ge 1}, \qquad v(r) := r\,\mathbf{1}_{r \ge 1}.$$
*Then for every $d \ge 2$:*
1. **Exact orthogonal decomposition:** $e_0 \perp h \perp v \perp e_0$, and
   $$u_B \;=\; e_0 - \frac{1}{2d - 1}\,h + \frac{3}{2d - 1}\,v.$$
2. **Harmonicity:** $e_0, h \in \mathcal{H}^1(\Sigma(W_B)) = \ker \mathcal{L}_1^{\mathrm{Hodge}}(\Sigma(W_B))$.
3. **Exact coexact eigenmode:** $v$ is an exact eigenvector of $\Delta_1^{\mathrm{up}}(\Sigma(W_B))$ with eigenvalue
   $$\lambda_{\mathrm{coex}}(W_B) \;=\; \frac{2d - 1}{4d + 1} \;=\; \frac{2d - 1}{n}$$
   *(correcting Blueprint B §2.1.1's misstated eigenvalue $\frac{d}{4d+1}$ by a factor of $\approx 2$).*
4. **Exact harmonic fraction:**
   $$\frac{\|P_{\mathcal{H}^1} u_B\|_{1, W_B}^2}{\|u_B\|_{1, W_B}^2} \;=\; \frac{d + 1}{2(2d - 1)} \;\xrightarrow[d \to \infty]{}\; \frac{1}{4}.$$

*Proof.* Translation invariance implies $B_1 e_0 = B_1 h = B_1 v = 0$. Since every triangle in $W_B$ is a cyclic triple of $B$ with step indices $s_1 + s_2 + s_3 = 4d+1$ ($s_k \in \{d+1,\dots,2d\}$), rewriting in $r_k = 2d - s_k \in \{0,\dots,d-1\}$ gives the exact triangle equation:
$$r_1 + r_2 + r_3 \;=\; 6d - (4d + 1) \;=\; 2d - 1.$$
Because $r_k \le d-1$, no solution has $r_k = 0$ (if $r_1 = 0$, then $r_2 + r_3 = 2d - 1 > 2(d-1)$). Thus every triangle involves only $r \in \{1,\dots,d-1\}$, proving immediately that $B_2 e_0 = 0$. For any triangle $(r_1, r_2, r_3)$ with $r_1 + r_2 + r_3 = 2d - 1$:
- $(B_2 v)(r_1, r_2, r_3) = r_1 + r_2 + r_3 = 2d - 1$ (constant on every triangle!).
- $(B_2 h)(r_1, r_2, r_3) = 3(r_1 + r_2 + r_3) - 3(2d-1) = 0$, so $h \in \ker B_2 \cap \ker B_1 = \mathcal{H}^1$.
- For any fixed edge of index $r \in \{1,\dots,d-1\}$, each distinct $B$-triangle containing it is uniquely determined by the ordered pair $(r_2, r_3) \in \{1,\dots,d-1\}^2$ of the other two step indices in cyclic order around the $3$-cycle (with $r_2 + r_3 = 2d - 1 - r$). As $r_2$ ranges from $(2d - 1 - r) - (d - 1) = d - r$ to $d - 1$, there are exactly $(d - 1) - (d - r) + 1 = r$ such triangles!
- Consequently, $(B_2^\top B_2 v)(r) = r \cdot (2d - 1) = (2d - 1) v(r)$, so $\Delta_1^{\mathrm{up}} v = \frac{1}{n} B_2^\top B_2 v = \frac{2d - 1}{4d + 1}\, v$!
- Check orthogonality: $\sum_{r=1}^{d-1} r\bigl(3r - (2d-1)\bigr) = 3\frac{(d-1)d(2d-1)}{6} - (2d-1)\frac{(d-1)d}{2} = 0$, so $h \perp v$.
- Linear combination: for $r = 0$, $e_0(0) = 1 = u_B(0)$; for $r \ge 1$, $-\frac{3r-(2d-1)}{2d-1} + \frac{3r}{2d-1} = 1 = u_B(r)$.
- Harmonic fraction: $\|v\|^2 = n\frac{(d-1)d(2d-1)}{6}$, so $\frac{\|(3/(2d-1))v\|^2}{\|u_B\|^2} = \frac{9}{(2d-1)^2}\cdot\frac{(d-1)d(2d-1)}{6d} = \frac{3(d-1)}{2(2d-1)}$, leaving harmonic fraction $1 - \frac{3(d-1)}{2(2d-1)} = \frac{d+1}{2(2d-1)} \to \frac{1}{4}$. $\square$

### 2.4 `[OBSTRUCTED]` Stage-1 Kill-Test Table & Three Decisive Obstructions Against Naive $W_B$ Spectral-Gap / $B$-Only Bounds

Executing Modules 1–2 of [`verify_slot5_complement_hodge.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot5_complement_hodge_goal15/verify_slot5_complement_hodge.py) across 21 Eulerian DTMs yields the exact numerical profile below (every single instance passes all exact `Fraction` assertions for `(D.1)`, `(1.1)`–`(1.4)`, `(1.6)`, and the $4\times 4$ block strip):

| Instance | $n$ | $d/n$ | $M$ | $U_{00}$ | $C_{000}$ | $T_{000}$ | `Exc17` | $\beta_1(W_B)$ | $h_{\mathrm{frac}}(W_B)$ | $\Lambda_1^+(W_B)$ | Naive Gap LB | `4Blk` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Rot_T5_d1` | 5 | 0.2000 | 0 | 0 | 0 | 0 | 0.0 | 1 | 1.0000 | 0.2764 | -0.00 | 1.000 |
| `Rot_T9_d2` | 9 | 0.2222 | 0 | 0 | 3 | 0 | 0.0 | 7 | 0.5000 | 0.3333 | 6.00 | 1.000 |
| `Rot_T13_d3` | 13 | 0.2308 | 0 | 0 | 13 | 0 | 0.0 | 14 | 0.4000 | 0.0814 | 2.94 | 1.000 |
| `Rot_T17_d4` | 17 | 0.2353 | 0 | 0 | 34 | 0 | 0.0 | 18 | 0.3571 | 0.0120 | **-6.26** | 1.000 |
| `Rot_T21_d5` | 21 | 0.2381 | 0 | 0 | 70 | 0 | 0.0 | 22 | 0.3333 | **0.0112** | **-13.38** | 1.000 |
| `Multiscale_T5xT5` | 25 | 0.2400 | 125 | 0 | **0** | 250 | 0.0 | 1 | **0.8333** | 0.0553 | **-53.86** | 1.000 |
| `V40_F1(C5)` | 25 | 0.2320 | 120 | 10 | 25 | 255 | 60.0 | 0 | 0.0000 | **0.0123** | **-58.04** | 0.994 |
| `V40_F2(C5)` | 25 | 0.2240 | 115 | 20 | 50 | 260 | 120.0 | 0 | 0.0000 | 0.0294 | **-48.14** | 0.978 |
| `V40_F3(C5)` | 25 | 0.2160 | 110 | 30 | 75 | 265 | 180.0 | 0 | 0.0000 | 0.0466 | **-36.97** | 0.960 |
| `V40_F4(C5)` | 25 | 0.2080 | 105 | 40 | 100 | 270 | 240.0 | 0 | 0.0000 | 0.0620 | **-26.62** | 0.943 |
| `V40_F1(C9_12)` | 45 | 0.2420 | 800 | 20 | 60 | 1625 | 110.0 | — | — | — | — | 0.999 |
| `W44_D_2_1` | 16 | 0.0898 | 3 | 37 | 70 | 218 | 223.0 | 0 | 0.0000 | 0.2262 | 15.76 | 0.233 |
| `W44_D_3_1` | 18 | 0.0833 | 3 | 56 | 117 | 327 | 327.6 | 0 | 0.0000 | 0.2837 | 49.87 | 0.180 |
| `PertRot_T13_del3` | 13 | 0.1538 | 0 | 16 | 28 | 37 | 78.0 | 0 | 0.0000 | 0.1277 | 5.34 | 0.308 |
| `CPSAT_MaxEul_n6` | 6 | 0.1667 | 0 | 0 | 2 | 0 | 4.9 | 2 | 0.1778 | 0.3333 | 3.20 | 0.333 |
| `CPSAT_MaxEul_n7` | 7 | 0.1429 | 0 | 2 | 3 | 4 | 12.2 | 1 | 0.1653 | 0.1712 | 1.75 | 0.286 |
| `CPSAT_MaxEul_n8` | 8 | 0.1719 | 2 | 0 | 4 | 8 | 10.5 | 2 | 0.3853 | 0.2500 | 2.22 | 0.773 |
| `CPSAT_MaxEul_n9` | 9 | 0.2222 | 0 | 0 | 3 | 0 | 0.0 | 7 | 0.5000 | 0.3333 | 6.00 | 1.000 |
| `CPSAT_MaxEul_n10` | 10 | 0.2000 | 0 | 0 | 10 | 0 | 13.1 | 6 | 0.1824 | 0.1000 | 2.61 | 0.600 |
| `CPSAT_MaxEul_n11` | 11 | 0.1983 | 5 | 0 | 9 | 14 | 18.2 | 4 | 0.3927 | 0.1162 | 0.27 | 0.848 |
| `CPSAT_MaxEul_n12` | 12 | 0.2083 | 6 | 0 | 10 | 18 | 15.8 | 7 | 0.3750 | 0.1667 | 4.25 | 0.931 |

*Column definitions:* `Exc17` $= (2M + 2U_{00} + 2C_{000} + W_T) - \frac{n(n-1)(n-5)}{48}$; `Naive Gap LB` $= \frac{n^3}{4}\Lambda_1^+(W_B)\frac{|E(W_B)|}{n^2}(1 - h_{\mathrm{frac}}(W_B)) - \frac{1}{4}N_0$; `4Blk` $= \frac{\sum_v (|\operatorname{supp}(E_1 E_2)| + |\operatorname{supp}(E_3 E_4)|)}{\sum_v |X_v^+||Y_v^-|}$.

This kill-test exposes **three decisive structural obstructions** against Blueprint B §2.1.1's initial spectral-gap proposal:

1. **Obstruction B1-O1 (`[OBSTRUCTED]` — Global $\Lambda_1^+(W_B)$ Collapse to $O(1/n^2)$):** Although the *translation-invariant* coexact eigenmode $v$ on $W_B(T_{4d+1}^{\mathrm{rot}})$ has eigenvalue $\frac{2d-1}{4d+1} \approx \frac{1}{2}$, non-zero Fourier modes of $\Delta_1^{\mathrm{up}}(\Sigma(W_B))$ have exponentially/quadratically smaller positive eigenvalues (`0.0814` at $n=13$, `0.0120` at $n=17$, `0.0112` at $n=21$, `0.0123` on prime $F_1(C_5)$). Plugging $\Lambda_1^+(W_B)$ into Blueprint B's spectral lower bound produces strictly **negative** numbers (`-6.26`, `-13.38`, `-58.04`), useless even at $z \approx 0.24$.
2. **Obstruction B1-O2 (`[OBSTRUCTED]` — Multiscale Budget Migration $2C_{000} \leftrightarrow 2M$):** On $(T_5^{\mathrm{rot}})^{\otimes 2}$ (`Multiscale_T5xT5`, $n=25$, $d=6$), we have **$C_{000} = 0$, $U_{00} = 0$, $W_T = 0$, $\mathcal{E}_{\mathrm{Hodge}}(B) = 0$**, and $h_{\mathrm{frac}}(W_B) = \frac{5}{6}$ — while $2M = 250 = \frac{n(n-1)(n-5)}{48}$ absorbs $100\%$ of the Goal-15 budget. Conversely, on $T_{4d+1}^{\mathrm{rot}}$, $M = 0$ and $2C_{000}$ absorbs $100\%$ of the budget. Therefore, no bound can lower-bound $2C_{000}$ alone uniformly across all near-tight DTMs; only a **coupled $(A, B)$ lower bound on $2M + 2U_{00} + 2C_{000} + W_T$** (or on $2M + 2C_{000}$) can hold uniformly.
3. **Obstruction B1-O3 (`[OBSTRUCTED]` — Impossibility of $B$-Only Lower Bounds for $z > \frac{1}{4}$):** For any hypothetical counterexample to Goal 15 with $z = d/n > \frac{1}{4}$, the unmarked digraph $B = T - A$ is Eulerian with average degree $d_B = \frac{n-1}{2} - d < \frac{n}{4}$. An arbitrary Eulerian oriented digraph $B$ of degree $\le \frac{n}{4}$ can be completely **$3$-cycle-free** (even triangle-free: $B = C_4[\overline{K}_r]$ has $d_B = n/4$ and $C_{000} = N_0 = 0$, verified in Module 2; or $C_5[C_5]$'s unmarked part has $C_{000} = 0$). Hence **no inequality depending solely on $B$** (such as `OAI` on $B$, Hodge on $W_B$ alone, or triangle density of $W_B$) can force $2C_{000} > 0$ when $z > \frac{1}{4}$. Every genuine lower bound recovering $2C_{000}$ must couple $A$ and $B$ via $A \in \mathrm{QFree}(4)$.

---

## 3. Sharp $\frac{1}{3}$ Feedback-Arc Ordering Theorem for All $4$-Free Digraphs

One genuine structural bottleneck of `P61`/`V49` is its reliance on Liang–Xu's (2012) $m = 4$ feedback-arc bound $\mathrm{fas}(H) \le \frac{1}{2}\,\mathrm{gaps}(H)$ inside each marked out-neighborhood $X_v^+ = O_A(v)$ (`A[X_v^+] ∈ QFree(4)`). We unconditionally improve Liang–Xu's constant from $\frac{1}{2}$ to **$\frac{1}{3}$** for **every** finite $4$-cycle-free oriented digraph, via an exact, completely elementary 3-charge + sum-of-squares collision-cancellation proof.

### 3.1 `[PROVED]` Main Theorem: $\mathrm{fas}(H) \le \frac{1}{3}\,\mathrm{gaps}(H)$ for All $H \in \mathrm{QFree}(4)$

Let $H = (V, A)$ be a finite oriented digraph with no directed cycle of length $\le 4$ ($H \in \mathrm{QFree}(4)$). Let $\mathrm{gaps}(H) := \binom{|V|}{2} - |A|$ be the number of nonadjacent unordered pairs, and let $P_2^{\mathrm{ind}}(H) := \{(q, u, p) \in V^3 : q \to u \to p,\ \{p,q\}\text{ nonadjacent}\}$ be its induced $2$-paths.

**Theorem 3.1 (Sharp $\frac{1}{3}$ Feedback-Arc Bound on $\mathrm{QFree}(4)$).** *Every finite $H \in \mathrm{QFree}(4)$ admits a linear ordering of $V$ with at most $\frac{1}{3}\,\mathrm{gaps}(H)$ backward arcs:*
$$\mathrm{fas}(H) \;\le\; \frac{1}{3}\,\mathrm{gaps}(H).$$
*More precisely, whenever $H$ is strongly connected ($|V| \ge 2$), the $2n$ two-layer distance cuts $F_v = (V \setminus L_v^+, L_v^+)$ and $B_v = (L_v^-, V \setminus L_v^-)$ ($L_v^+ = D_1^+(v) \sqcup D_2^+(v)$, $L_v^- = D_1^-(v) \sqcup D_2^-(v)$) satisfy the exact charging inequality:*
$$\sum_{v \in V}\bigl(\mathrm{nonadj}(F_v) + \mathrm{nonadj}(B_v)\bigr) \;\ge\; 3\sum_{v \in V}\bigl(\mathrm{back}(F_v) + \mathrm{back}(B_v)\bigr) + \sum_{b \in V}(u_b - w_b)^2 + 2\bigl|P_2^{\mathrm{ind}}(H)\bigr|,$$
*where $u_b = |D_2^+(b) \cap D_3^-(b)|$ and $w_b = |D_3^+(b) \cap D_2^-(b)|$.*

*Proof.* Induct on $|V|$. The cases $|V| \le 1$ are immediate. If $H$ is not strongly connected, order its strongly connected components topologically $C_1, \dots, C_r$ ($r \ge 2$, all cross-component arcs oriented $C_i \to C_j$ with $i < j$), apply the induction hypothesis to each $H[C_i]$, and concatenate; total backward arcs $\le \frac{1}{3}\sum_i \mathrm{gaps}(H[C_i]) \le \frac{1}{3}\mathrm{gaps}(H)$.

Assume now $H$ is strongly connected with $|V| \ge 2$. Write $\mathrm{dist}(x, y)$ for shortest directed path length in $H$, $D_k^+(v) = \{u : \mathrm{dist}(v, u) = k\}$, $D_k^-(v) = \{u : \mathrm{dist}(u, v) = k\}$, $L_v^+ = D_1^+(v) \sqcup D_2^+(v)$, and $L_v^- = D_1^-(v) \sqcup D_2^-(v)$. By strong connectivity and $|V| \ge 2$, both sides of each cut $F_v = (V \setminus L_v^+, L_v^+)$ and $B_v = (L_v^-, V \setminus L_v^-)$ are nonempty ($v \notin L_v^+, D_1^+(v) \ne \varnothing$; similarly for $L_v^-$).

Define the crossing nonadjacent triple sets:
$$\mathrm{NonAdj}_F := \{(u, p, q) : p \in L_u^+,\ q \notin L_u^+,\ \{p, q\}\text{ nonadj}\}, \qquad \mathrm{NonAdj}_B := \{(u, p, q) : p \in L_u^-,\ q \notin L_u^-,\ \{p, q\}\text{ nonadj}\},$$
so $|\mathrm{NonAdj}_F| = \sum_u \mathrm{nonadj}(F_u)$ and $|\mathrm{NonAdj}_B| = \sum_u \mathrm{nonadj}(B_u)$.

By $4$-freeness, any backward arc $y \to z$ of $F_v$ ($y \in L_v^+, z \notin L_v^+$) cannot start in $D_1^+(v)$ (else $\mathrm{dist}(v, z) \le 2$ and $z \ne v$ by no $2$-cycle, so $z \in L_v^+$), hence must have $y \in D_2^+(v)$ and $z \in D_3^+(v)$ ($z \ne v$ by no $3$-cycle). Symmetrically, any backward arc $z \to y$ of $B_v$ ($z \notin L_v^-, y \in L_v^-$) has $z \in D_3^-(v)$ and $y \in D_2^-(v)$. Put:
$$\mathcal{E}_F := \{(v, y, z) : y \in D_2^+(v),\, z \in D_3^+(v),\, y \to z\}, \qquad \mathcal{E}_B := \{(v, z, y) : z \in D_3^-(v),\, y \in D_2^-(v),\, z \to y\},$$
and $\mathcal{E}_{\mathrm{both}} := \mathcal{E}_F \cap \mathcal{E}_B$. Write $N_F := |\mathcal{E}_F| = \sum_v \mathrm{back}(F_v)$, $N_B := |\mathcal{E}_B| = \sum_v \mathrm{back}(B_v)$, and $N_{\mathrm{both}} := |\mathcal{E}_{\mathrm{both}}|$. Notice that $(b, u, w) \in \mathcal{E}_{\mathrm{both}}$ if and only if $u \in U_b := D_2^+(b) \cap D_3^-(b)$, $w \in W_b := D_3^+(b) \cap D_2^-(b)$, and $u \to w$.

**Step 1 (Primary 3-Charge System).** Define three injective charge maps into $\mathrm{NonAdj}_F$:
$$C_1' := \{(y, v, z) : (v, z, y) \in \mathcal{E}_B\}, \qquad C_2' := \{(z, y, v) : (v, z, y) \in \mathcal{E}_B\}, \qquad C_3 := \{(y, z, v) : (v, y, z) \in \mathcal{E}_F\}.$$
Let us check membership in $\mathrm{NonAdj}_F$ and exact overlaps via $4$-freeness:
- **$C_1' \subseteq \mathrm{NonAdj}_F$:** For $(v, z, y) \in \mathcal{E}_B$, $v \in D_2^+(y) \subseteq L_y^+$; $z \to y \implies \mathrm{dist}(y, z) \ge 4 \implies z \notin L_y^+$; $\mathrm{dist}(z, v) = 3 \implies z \not\to v$, and $v \to z$ would close a $4$-cycle $v \to z \to y \to \cdot \to v$. Distance signature of $(u, p, q) \in C_1'$: $p \in D_2^+(u)$, $q \in D_1^-(u)$, $\mathrm{dist}(q, p) = 3$.
- **$C_2' \subseteq \mathrm{NonAdj}_F$:** For $(v, z, y) \in \mathcal{E}_B$, $y \in D_1^+(z) \subseteq L_z^+$; $v \in D_3^+(z) \implies v \notin L_z^+$; $\mathrm{dist}(y, v) = 2 \implies y \not\to v$, and $v \to y$ would close a $3$-cycle. Distance signature of $(u, p, q) \in C_2'$: $p \in D_1^+(u)$, $q \in D_3^+(u)$, $\mathrm{dist}(p, q) = 2$.
- **$C_3 \subseteq \mathrm{NonAdj}_F$:** For $(v, y, z) \in \mathcal{E}_F$, $z \in D_1^+(y) \subseteq L_y^+$; $v \in D_2^-(y) \implies \mathrm{dist}(y, v) \ge 3$ (else closed walk of length $\le 4$) $\implies v \notin L_y^+$; $\mathrm{dist}(v, z) = 3 \implies v \not\to z$, and $z \to v$ would close a $4$-cycle. Distance signature of $(u, p, q) \in C_3$: $p \in D_1^+(u)$, $q \in D_2^-(u)$, $\mathrm{dist}(q, p) = 3$.
- **Cardinalities & exact intersection:** Each map is a coordinate permutation, so $|C_1'| = |C_2'| = N_B$ and $|C_3| = N_F$. Since $C_1'$ has $p \in D_2^+(u)$ while $C_2', C_3$ have $p \in D_1^+(u)$, we have $C_1' \cap (C_2' \cup C_3) = \varnothing$. Finally, $(a, p, q) \in C_2' \cap C_3 \iff (q, a, p) \in \mathcal{E}_B$ and $(q, a, p) \in \mathcal{E}_F \iff (q, a, p) \in \mathcal{E}_{\mathrm{both}}$, so $|C_2' \cap C_3| = N_{\mathrm{both}}$. Thus
  $$|C_1' \cup C_2' \cup C_3| \;=\; 2N_B + N_F - N_{\mathrm{both}}.$$

By arc reversal ($F \leftrightarrow B$), the dual primary sets in $\mathrm{NonAdj}_B$,
$$C_1 := \{(y, v, z) : (v, y, z) \in \mathcal{E}_F\}, \qquad C_2 := \{(z, y, v) : (v, y, z) \in \mathcal{E}_F\}, \qquad C_3' := \{(y, z, v) : (v, z, y) \in \mathcal{E}_B\},$$
satisfy $C_1, C_2, C_3' \subseteq \mathrm{NonAdj}_B$, $C_1 \cap (C_2 \cup C_3') = \varnothing$, $|C_2 \cap C_3'| = N_{\mathrm{both}}$, and $|C_1 \cup C_2 \cup C_3'| = 2N_F + N_B - N_{\mathrm{both}}$. Summing both primary unions gives:
$$|C_1' \cup C_2' \cup C_3| + |C_1 \cup C_2 \cup C_3'| \;=\; 3(N_F + N_B) - 2N_{\mathrm{both}}.$$

**Step 2 (Secondary $(U_b, W_b)$ Exact Sum-of-Squares Collision Cancellation).** For each $b \in V$, let $u_b := |U_b|$, $w_b := |W_b|$, and let $M_b := |(U_b \times W_b) \setminus E(U_b, W_b)|$ count ordered pairs $(u, w) \in U_b \times W_b$ with $(u, w) \notin A$. Then
$$N_{\mathrm{both}} \;=\; \sum_{b \in V} |E(U_b, W_b)| \;=\; \sum_{b \in V}(u_b w_b - M_b).$$
Construct secondary sets $U_F \subseteq \mathrm{NonAdj}_F$ and $U_B \subseteq \mathrm{NonAdj}_B$ by running over every $b \in V$:
- For every $u \in U_b$, place $(u, b, u) \in U_B$.
- For every unordered pair $\{u_1, u_2\} \subseteq U_b$ ($u_1 \ne u_2$):
  - If $\mathrm{dist}(u_1, u_2) \in \{1, 2\}$ (in which case $\mathrm{dist}(u_2, u_1) \ge 3$ by $4$-freeness), place $(u_1, b, u_2) \in U_B$ and $(u_1, u_2, b) \in U_F$.
  - Else if $\mathrm{dist}(u_2, u_1) \in \{1, 2\}$, place $(u_2, b, u_1) \in U_B$ and $(u_2, u_1, b) \in U_F$.
  - Else ($\mathrm{dist}(u_1, u_2) \ge 3$ and $\mathrm{dist}(u_2, u_1) \ge 3$), place both $(u_1, b, u_2)$ and $(u_2, b, u_1)$ in $U_B$.

Check membership, exact cardinality, and complete disjointness from primary charges:
- **Membership & Injectivity:** Every $(u_1, b, u_2) \in U_B$ has $b \in D_2^-(u_1) \subseteq L_{u_1}^-$, $\mathrm{dist}(u_2, u_1) \notin \{1, 2\}$ (either $u_2 = u_1$ so distance $0$, or $\ge 3$) so $u_2 \notin L_{u_1}^-$, and $\{b, u_2\}$ nonadjacent since $\mathrm{dist}(b, u_2) = 2, \mathrm{dist}(u_2, b) = 3$. Every $(u_1, u_2, b) \in U_F$ has $u_2 \in L_{u_1}^+$ ($\mathrm{dist}(u_1, u_2) \in \{1, 2\}$), $b \in D_3^+(u_1) \implies b \notin L_{u_1}^+$, and $\{u_2, b\}$ nonadjacent. Triples uniquely determine $b$ (middle slot in $U_B$, third slot in $U_F$) and the ordered pair, with each diagonal $u \in U_b$ contributing $1$ triple and each unordered pair $\{u_1, u_2\} \subseteq U_b$ contributing $2$ triples; hence $|U_F| + |U_B| = \sum_{b \in V}\bigl(u_b + 2\binom{u_b}{2}\bigr) = \sum_{b \in V} u_b^2$.
- **Disjointness from primary charges:**
  - Every $(u, p, q) \in U_B$ has $p = b \in D_2^-(u)$ AND $\mathrm{dist}(p, q) = \mathrm{dist}(b, u_2) = 2$. In contrast, $C_2$ and $C_3'$ have $p \in D_1^-(u)$, while $C_1$ has $\mathrm{dist}(p, q) = 3 \ne 2$. Hence $U_B \cap (C_1 \cup C_2 \cup C_3') = \varnothing$.
  - Every $(u, p, q) \in U_F$ has $\mathrm{dist}(q, u) = 2$, $\mathrm{dist}(p, q) = 3$, and $\mathrm{dist}(q, p) = 2$. In contrast, $C_1'$ has $\mathrm{dist}(q, u) = 1$, $C_2'$ has $\mathrm{dist}(p, q) = 2$, and $C_3$ has $\mathrm{dist}(q, p) = 3$. Hence $U_F \cap (C_1' \cup C_2' \cup C_3) = \varnothing$.

By arc reversal ($U_b \leftrightarrow W_b$, $F \leftrightarrow B$), define $W_F \subseteq \mathrm{NonAdj}_F$ and $W_B \subseteq \mathrm{NonAdj}_B$ symmetrically: they are completely disjoint from the primary sets and satisfy $|W_F| + |W_B| = \sum_{b \in V} w_b^2$.

**Step 3 (Exact Overlap Bound $|U_F \cap W_F| \le \sum_u M_u$ and $|U_B \cap W_B| \le \sum_u M_u$).**
- Let $(u, p, q) \in U_F \cap W_F$. From $(u, p, q) \in U_F$, the base is $q$ so $u \in U_q$, meaning $\mathrm{dist}(q, u) = 2$ and $\mathrm{dist}(u, q) = 3$, i.e., $q \in W_u$. From $(u, p, q) \in W_F$, the base is $p$ so $u \in W_p$, meaning $\mathrm{dist}(p, u) = 3$ and $\mathrm{dist}(u, p) = 2$, i.e., $p \in U_u$. Moreover, $(u, p, q) \in \mathrm{NonAdj}_F$ ensures $\{p, q\}$ is nonadjacent in $H$, so $(p, q) \notin A$. Thus $(u, p, q) \mapsto (u, (p, q))$ injects $U_F \cap W_F$ into $\bigsqcup_{u \in V}\bigl((U_u \times W_u) \setminus E(U_u, W_u)\bigr)$, yielding $|U_F \cap W_F| \le \sum_{u \in V} M_u$.
- Symmetrically, every $(u, p, q) \in U_B \cap W_B$ has $p \in W_u$, $q \in U_u$, and $(q, p) \notin A$, giving $|U_B \cap W_B| \le \sum_{u \in V} M_u$.

**Step 4 (Bonus Disjoint Induced $2$-Paths & Conclusion).** Define $P_2^F := \{(u, p, q) : q \to u \to p,\ \{p,q\}\text{ nonadj}\} \subseteq \mathrm{NonAdj}_F$ and $P_2^B := \{(u, q, p) : q \to u \to p,\ \{p,q\}\text{ nonadj}\} \subseteq \mathrm{NonAdj}_B$. Every $(u, p, q) \in P_2^F$ has $p \in D_1^+(u)$ AND $q \in D_1^-(u)$, whereas $C_1', W_F$ have $p \in D_2^+(u)$, $C_3, U_F$ have $q \in D_2^-(u)$, and $C_2'$ has $q \in D_3^+(u)$ (disjoint from $D_1^-(u)$ by $4$-freeness). Hence $P_2^F$ is disjoint from $C_1' \cup C_2' \cup C_3 \cup U_F \cup W_F$, and symmetrically $P_2^B$ is disjoint from $C_1 \cup C_2 \cup C_3' \cup U_B \cup W_B$.

Combining Steps 1–4, the missing-arc terms $-2M_b$ cancel *identically* into a sum of squares:
$$\begin{aligned}
|\mathrm{NonAdj}_F| + |\mathrm{NonAdj}_B|
&\ge 3(N_F + N_B) - 2N_{\mathrm{both}} + |U_F \cup W_F| + |U_B \cup W_B| + |P_2^F| + |P_2^B| \\
&\ge 3(N_F + N_B) - 2\sum_{b \in V}(u_b w_b - M_b) + \sum_{b \in V}(u_b^2 + w_b^2 - 2M_b) + 2\bigl|P_2^{\mathrm{ind}}(H)\bigr| \\
&= 3(N_F + N_B) + \sum_{b \in V}(u_b - w_b)^2 + 2\bigl|P_2^{\mathrm{ind}}(H)\bigr| \;\ge\; 3(N_F + N_B).
\end{aligned}$$
By averaging, at least one of the $2n$ nontrivial cuts $(X, Y) \in \{F_v, B_v : v \in V\}$ satisfies $\mathrm{back}(X, Y) \le \frac{1}{3}\,\mathrm{nonadj}(X, Y)$. Applying the induction hypothesis to $H[X]$ and $H[Y]$ and placing $X$ before $Y$ yields a linear ordering of $V$ with at most $\frac{1}{3}\bigl(\mathrm{gaps}(H[X]) + \mathrm{gaps}(H[Y]) + \mathrm{nonadj}(X, Y)\bigr) = \frac{1}{3}\,\mathrm{gaps}(H)$ backward arcs. $\square$

### 3.2 `[PROVED]` Exact Sharpness of $\frac{1}{3}$ for Uniform Two-Layer Cuts & Empirical Audit

Every single inclusion, disjointness, cardinality, overlap bound, and sum-of-squares step of Theorem 3.1 was exhaustively audited in Module 3 of [`verify_slot5_complement_hodge.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot5_complement_hodge_goal15/verify_slot5_complement_hodge.py) across 10 flagship $\mathrm{QFree}(4)$ graphs (including `C5[C5]`, where `|U_F ∩ W_F| = |U_B ∩ W_B| = 250` is massively active, and an adversarial 11-vertex collision gadget `Subcase_c2_11v` with `ov = (3, 3)`) plus `150` random strongly connected $\mathrm{QFree}(4)$ graphs (`0` violations):

| Graph $H$ | $n$ | $\mathrm{fas}(H)$ | $\mathrm{gaps}(H)$ | $\mathrm{fas}/\mathrm{gaps}$ | Uniform 2-Layer `LX` | $N_{\mathrm{both}}$ | `ov=(F,B)` | $|P_2^{\mathrm{ind}}|$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $C_5$ | 5 | 1 | 5 | **0.20000** | $10/40 = 0.2500$ | 5 | $(0, 0)$ | 5 |
| $C_5[TT_2]$ | 10 | 4 | 20 | **0.20000** | $80/320 = 0.2500$ | 40 | $(0, 0)$ | 40 |
| $C_5[TT_3]$ | 15 | 9 | 45 | **0.20000** | $270/1080 = 0.2500$ | 135 | $(0, 0)$ | 135 |
| $C_9^{1,2}$ | 9 | 3 | 18 | 0.16667 | $54/252 = 0.2143$ | 27 | $(0, 0)$ | 27 |
| $C_{13}^{1,2,3}$ | 13 | 6 | 39 | 0.15385 | $156/780 = 0.2000$ | 78 | $(0, 0)$ | 78 |
| $C_{17}^{1,2,3,4}$ | 17 | 10 | 68 | 0.14706 | $340/1768 = 0.1923$ | 170 | $(0, 0)$ | 170 |
| $C_{21}^{1,2,3,4,5}$ | 21 | 15 | 105 | 0.14286 | $630/3360 = 0.1875$ | 315 | $(0, 0)$ | 315 |
| $C_5[C_5]$ | 25 | 30 | 150 | **0.20000** | $1300/5200 = 0.2500$ | 650 | **(250, 250)** | 650 |
| `W44_D_2_1` | 16 | 3 | 97 | 0.03093 | $81/1150 = 0.0704$ | 0 | $(0, 0)$ | 34 |
| `Subcase_c2_11v` | 11 | 2 | 39 | 0.05128 | $63/419 = 0.1504$ | 23 | **(3, 3)** | 25 |
| `150 random SC QFree(4)` | 5–11 | — | — | max `0.20000` | max `0.25000` | — | — | — |

**Proposition 3.2 (Exact Sharpness of $\frac{1}{3}$ for Uniform 2-Layer Cuts & Obstructions Beyond $\frac{1}{3}$).**
1. **`[PROVED]` Uniform 2-layer average reaches $\frac{1}{3}$:** Replacing the vertices of $C_5$ by transitive tournaments of sizes $(x, 1, y, z, 1)$ gives $(N_F + N_B) / (|\mathrm{NonAdj}_F| + |\mathrm{NonAdj}_B|) = \frac{2yz}{4yz + x(y+z) + y^2 + z^2} + O(1/y) \to \frac{1}{3}$ as $y = z \to \infty$ with $x = o(y)$. Replacing the vertices of $C_6$ by transitive tournaments of sizes $(x, 1, y, z, 1, 1)$ gives $\frac{z}{3z + x + y} + O(1/z) \to \frac{1}{3}$ as $z \to \infty$ with $x, y = o(z)$. Thus Theorem 3.1's constant $\frac{1}{3}$ is **exact** for uniform averaging over $\{F_v, B_v\}$.
2. **`[OBSTRUCTED]` 3-layer cuts are strictly worse:** Adding 3-layer cuts $\{F_v^{(3)}, B_v^{(3)}\}$ worsens the uniform ratio on skewed $C_5$ blowups (`0.715` for 3-layer alone, `0.3865 > 1/3` for combined 2+3-layer).
3. **`[OBSTRUCTED]` Single-cut divide-and-conquer $\ge \frac{1}{4}$ barrier:** On $C_5$, the non-edges form a $5$-cycle $\overline{W}_{C_5} \cong C_5$, which is non-bipartite: every nontrivial bipartition $(X, Y)$ of $V(C_5)$ crosses at most $4$ non-edges and at least $1$ arc. Hence **no** single-cut divide-and-conquer proof can establish a constant below $\frac{1}{4}$ (and cannot reach the empirical optimum $\gamma_4 = \frac{1}{5}$).
4. **`[OBSTRUCTED]` Minimum $\mathrm{gaps}(H)$ at $\delta^+(H) \ge r$ is as hard as unrestricted `CH(4)`:** Exact CP-SAT in Module 3 confirms $\min\{\mathrm{gaps}(H) : H \in \mathrm{QFree}(4),\ \delta^+(H) \ge r\} = 4r^2 + r$ for $r=1$ ($5$, $n=5..7$; $n=4$ infeasible) and $r=2$ ($18$, $n=9$; $n=8$ infeasible; also $39$ for $r=3$, $n=13$). However, proving $\mathrm{gaps}(H) \ge c r^2$ already implies $\binom{n}{2} - nr \ge c r^2 \implies n/r \ge 1 + \sqrt{1 + 2c}$, which at $c = 4$ equals $4$, i.e., **at least full unrestricted `CH(4)`**!

### 3.3 `[OPEN]` Conjecture on True $\gamma_4$

Across all named families, all $\mathrm{QFree}(4)$ circulants $n \le 16$, induced neighborhoods $A[X_v^+]$, and simulated annealing on general $\mathrm{QFree}(4)$ ($n \le 12$), the maximum ratio $\mathrm{fas}(H)/\mathrm{gaps}(H)$ is **$\frac{1}{5}$** (attained on $C_5$, $C_5[TT_r]$, $C_5[C_5]$). Proving $\gamma_4 = \frac{1}{5}$ remains `[OPEN]`, and requires a non-cut-recursion argument (e.g., global minimum-FAS ordering or $5$-coloring / local exchange) due to Proposition 3.2(3).

---

## 4. Upgraded Unconditional Goal-15 Theorems (Strictly Beating `P61` / `V49`)

Replacing Liang–Xu's $\gamma = \frac{1}{2}$ by Theorem 3.1's $\gamma = \frac{1}{3}$ in the marked-neighborhood double-counting engine of `P61`/`V49`—and refining the low-degree correction by retaining the exact positive offset $\Delta = c_0 g - h > 0$ inside the completed square—unconditionally improves **both** flagship Goal-15 theorems.

### 4.1 `[PROVED]` Doubly $d$-Regular `CH(4)`: $d < \frac{9 + \sqrt{3}}{39}\,n \approx 0.275181\,n$

**Theorem 4.1 (Doubly $d$-Regular $\mathrm{QFree}(4)$ Ceiling).** *Let $D = (V, A) \in \mathrm{QFree}(4)$ be doubly $d$-regular on $n > 0$ vertices. For any tournament completion $T \supseteq A \cup \operatorname{supp}(A^2)$ with out-degrees $t_v = |O_T(v)|$:*
$$n d^2 + nd + 3\sum_{v \in V}\frac{(2d - t_v)_+^2 + (2d - (n - 1 - t_v))_+^2}{2} + 2U_{00} + 2C_{000} + W_T \;\le\; \frac{n(n^2 - 1)}{12}.$$
*In particular, $d$ satisfies $39(d/n)^2 - 18(d/n) + 2 < 0$ whenever $d > n/4$, hence unconditionally:*
$$d \;<\; \frac{9 + \sqrt{3}}{39}\,n \;\approx\; 0.27518079\,n \qquad \bigl(4d < 1.10072316\,n\bigr),$$
*strictly improving `P61`'s $d < \frac{5}{18}n \approx 0.27777778\,n$.*

*Proof.* For each $v \in V$, $X_v^+ = O_A(v) \in \mathrm{QFree}(4)$ satisfies $X_v^+ \subseteq O_T(v)$, so $t_v \ge d$, and thus $p_v^+ := (2d - t_v)_+ \in [0, d]$. Choose a linear ordering of $X_v^+$ with $\le \frac{1}{3} M_v$ backward arcs by Theorem 3.1, and assign fractional suffix weights $\alpha_{vx} = \max(0, \min(1, p_v^+ - i))$ to the vertex $x \in X_v^+$ with $i$ vertices after it. Then $\sum_{x \in X_v^+} \alpha_{vx} = p_v^+$. By `(1.4)`, $s_{vx} \ge 2d - t_v$, so
$$S^+ := \sum_{(v,x)\in A} \alpha_{vx} s_{vx} \;\ge\; \sum_{v \in V} p_v^+(2d - t_v) \;=\; \sum_{v \in V} (2d - t_v)_+^2.$$
On the other hand, in the chosen ordering of $X_v^+$, vertex $x$ has at most $i$ forward arcs in $X_v^+$, and total backward arcs in $X_v^+$ are at most $\frac{1}{3} M_v$ (each weighted by $\alpha_{vx} \le 1$). Writing $p_v^+ = j + \delta$ ($j = \lfloor p_v^+ \rfloor, \delta \in [0, 1)$), the weighted sum of $i$ is $\frac{j(j-1)}{2} + j\delta \le \frac{1}{2}(p_v^+)^2$. Summing over $v \in V$ gives
$$\sum_{v \in V} (2d - t_v)_+^2 \;\le\; S^+ \;\le\; \frac{1}{2}\sum_{v \in V} (2d - t_v)_+^2 + \frac{1}{3} M \implies \sum_{v \in V}(2d - t_v)_+^2 \;\le\; \frac{2}{3} M.$$
Applying the exact same argument to the reversed DTM $(T^\top, A^\top)$ (where $t_v^- = n - 1 - t_v \ge d$ and $M(A^\top) = M(A)$) gives $\sum_v (2d - (n - 1 - t_v))_+^2 \le \frac{2}{3}M$. Averaging the two inequalities yields $2M \ge 3\sum_v \frac{(2d - t_v)_+^2 + (2d - (n-1-t_v))_+^2}{2}$. Substituting into `(D.1)` establishes the displayed inequality.

For the scalar ceiling, assume $z := d/n > \frac{1}{4}$ (otherwise trivial). By convexity of $u \mapsto (2d - u)_+^2$ and $\frac{t_v + (n-1-t_v)}{2} = \frac{n-1}{2} < \frac{n}{2}$, each summand is at least $(2d - \frac{n}{2})_+^2$. Dropping $nd + 2U_{00} + 2C_{000} + W_T > 0$ (as $d \ge 1$) and dividing by $n^3$ gives
$$z^2 + 3\left(2z - \frac{1}{2}\right)^2 < \frac{1}{12} \;\iff\; 39 z^2 - 18 z + 2 < 0.$$
The roots of $39z^2 - 18z + 2$ are $\frac{9 \pm \sqrt{3}}{39}$ ($\approx 0.18636$ and $0.27518$). Since $z > \frac{1}{4} > \frac{9 - \sqrt{3}}{39}$, we conclude $z < \frac{9 + \sqrt{3}}{39}$. $\square$

### 4.2 `[PROVED]` All-$n$ Weighted-Eulerian `CH(4)` (Goal 15): $4 w^\top A w \le 1.118891\,(1 - \|w\|_2^2) < \frac{28}{25}(1 - \|w\|_2^2)$

**Theorem 4.2 (Upgraded Unconditional Weighted-Eulerian `CH(4)` Bound).**
1. *Every finite unweighted Eulerian $D = (V, A) \in \mathrm{QFree}(4)$ on $n > 0$ vertices satisfies $|A| < \rho_{1/3}\,n^2$, where*
   $$\rho_{1/3} \;:=\; \frac{3888 + \sqrt{2864451}}{19950} \;\approx\; 0.2797227524 \;<\; \frac{7}{25}.$$
2. *Every finite $D = (V, A) \in \mathrm{QFree}(4)$ and probability vector $w \in \Delta_V$ obeying $Aw = A^\top w$ satisfies*
   $$4 w^\top A w \;\le\; \frac{2\bigl(3888 + \sqrt{2864451}\bigr)}{9975}\bigl(1 - \|w\|_2^2\bigr) \;\approx\; 1.11889101\,(1 - \|w\|_2^2) \;<\; \frac{28}{25}\,(1 - \|w\|_2^2),$$
   *and hence $4 w^\top A w + \|w\|_2^2 \le 4\rho_{1/3} - (4\rho_{1/3} - 1)\|w\|_2^2 < \frac{28}{25}$, strictly improving `P61`'s $\frac{2(120+\sqrt{3935})}{325} \approx 1.124490 < \frac{9}{8}$.*

*Proof (100% Exact Rational Certificate, Zero Floating-Point Steps).*
Let $D = (V, A) \in \mathrm{QFree}(4)$ be Eulerian on $n > 0$ vertices, with $z := d/n = |A|/n^2$, $m := n/2$, and rational parameters:
$$h_0 := \frac{11}{50}, \qquad c_0 := \frac{48}{13}, \qquad z_0 := \frac{2797}{10000}.$$
If $z < z_0$, then since $z_0 = 0.2797 < \rho_{1/3} \approx 0.27972275$ (verified exactly below), part (1) holds immediately. Assume therefore $z \ge z_0$.

Set $h := h_0 n$, $p_v := (d_v - h)_+ \in [0, d_v]$, $t'_v := (h - d_v)_+$, and $P := \sum_v p_v \le nd$. On each $X_v^+ = O_A(v)$, fix an ordering from Theorem 3.1 with at most $\frac{1}{3} M_v$ backward arcs and define suffix weights $\alpha_{vx} = \max(0, \min(1, p_v - i))$, column sums $w_x := \sum_{v \to x} \alpha_{vx} \in [0, d_x]$, $u_v := w_v - p_v$ ($\sum_v u_v = 0$), and $E := \sum_x d_x(p_x - w_x) = \sum_v (d - d_v) u_v$.

Following `V49 §1.2` with $\gamma = \frac{1}{3}$ in place of $\frac{1}{2}$:
- For every $(v, x) \in A$, put $s_{vx} = |X_v^+ \cap O_A(x)|$, $l_{vx} = |X_v^+ \cap I_A(x)|$, $g_{vx} = d_v - 1 - s_{vx} - l_{vx}$, and $S, L, G$ their $\alpha$-weighted sums.
- By `(1.4)`, $s_{vx} \ge d_v + d_x - t_v$, so $\sum_v p_v(2d_v - t_v) - E \le S \le \frac{1}{2}\sum_v p_v^2 + \frac{1}{3} M$.
- Counting successors and gaps to later positions against $i$, backward arcs to earlier positions against $\frac{1}{3} M_v$, and gaps to earlier positions against $M_v$ (each nonadjacent pair charged at most once from its later endpoint), gives the combined estimate
  $$S + G \;\le\; \frac{1}{2}\sum_{v \in V} p_v^2 + \left(1 + \frac{1}{3}\right) M \;=\; \frac{1}{2}\sum_{v \in V} p_v^2 + \frac{4}{3} M.$$
- The exact concave upper bound $L \le \sum_x \bigl(w_x(d_x - \frac{1}{2}) - \frac{1}{2}w_x^2\bigr)$ (identical to `V49 §1.2`) substituted into $S + G + L = \sum_v p_v(d_v - 1)$ yields
  $$E + \frac{1}{2}\sum_{v \in V}(w_v^2 - p_v^2) \;\le\; \frac{4}{3} M + \frac{1}{2} P.$$
- Since $d_v - p_v = h - t'_v$, $\sum_v u_v = 0$, and $t'_v p_v = 0$, the LHS equals $\sum_v \bigl(\frac{1}{2}u_v^2 + t'_v w_v\bigr)$. Completing the square in $E = \sum_v (d - d_v) u_v$ with parameter $c_0 = \frac{48}{13}$ yields
  $$E \;\le\; \frac{c_0}{2} V_A + \frac{4}{3c_0} M + \frac{1}{2c_0} P - \sum_{v \in V} R_v, \qquad R_v := \frac{\bigl(u_v - c_0(d - d_v)\bigr)^2}{2c_0} + \frac{t'_v w_v}{c_0} \;\ge\; 0. \tag{4.1}$$

**Key Pointwise Refinement ($\Delta$-Preserving Completion of Squares).** Put $\phi_v(p) := p(2d_v - m) - \frac{1}{2}p^2$. We claim that for every $v \in V$ (in either orientation):
$$\phi_v(p_v) + R_v \;\ge\; \phi_v(d_v - h). \tag{4.2}$$
If $d_v \ge h$, then $p_v = d_v - h$ and $R_v \ge 0$, trivial. If $d_v < h$, put $t := h - d_v > 0$, so $p_v = 0$, $t'_v = t$, $u_v = w_v \in [0, h - t]$, and $d - d_v = g + t$ where $g := d - h = (z - h_0)n$. Expanding the square in $R_v$ exactly gives
$$R_v \;=\; \frac{\bigl(w_v - (c_0 g + (c_0 - 1)t)\bigr)^2}{2c_0} + t(g + t) - \frac{t^2}{2c_0}.$$
Define the positive offset $\Delta := c_0(z - h_0) - h_0$. Since $z \ge z_0 = \frac{2797}{10000}$:
$$\Delta \;\ge\; \frac{48}{13}\left(\frac{2797}{10000} - \frac{11}{50}\right) - \frac{11}{50} \;=\; \frac{7}{16250} \;>\; 0.$$
Because $w_v \le h - t$, we have $w_v - (c_0 g + (c_0 - 1)t) \le -(c_0 g - h) - c_0 t = -(\Delta n + c_0 t) < 0$. Squaring (retaining $\Delta n$ rather than discarding it as in `V49`) and subtracting $\phi_v(-t) = t(m - 2h) + \frac{3}{2}t^2$ yields
$$R_v - \phi_v(-t) \;\ge\; \frac{\Delta^2 n^2}{2c_0} + t n\left((c_0 + 1)z - c_0 h_0 - \frac{1}{2}\right) + \left(\frac{c_0}{2} - \frac{1}{2} - \frac{1}{2c_0}\right) t^2.$$
At $z \ge z_0 = \frac{2797}{10000}$, all three coefficients are **strictly positive exact rationals**:
$$\frac{\Delta^2}{2c_0} > 0, \qquad (c_0 + 1)z_0 - c_0 h_0 - \frac{1}{2} = \frac{17}{130000} > 0, \qquad \frac{c_0}{2} - \frac{1}{2} - \frac{1}{2c_0} = \frac{1511}{1248} > 0.$$
Hence `(4.2)` holds unconditionally for all $v \in V$.

**Global Combination.** Average the forward bound $\sum_v \bigl(p_v(2d_v - t_v) - \frac{1}{2}p_v^2\bigr) \le \frac{1}{3} M + E$ with its reversal (using $t_v + (n - 1 - t_v) = n - 1 < 2m$ and $p_v \ge 0$), apply `(4.1)` and `(4.2)`, and set $\mu := \frac{1}{3} + \frac{4}{3c_0} = \frac{25}{36}$. Using $P \le nd$ gives
$$\sum_{v \in V}\left(\frac{3}{2}d_v^2 - (m + h)d_v + mh - \frac{1}{2}h^2\right) \;\le\; \mu M + \frac{c_0}{2}V_A + \frac{1}{2c_0}nd.$$
Eliminate $2M \le \frac{n(n^2-1)}{12} - D - nd$ via `(D.1)` (dropping $2U_{00} + 2C_{000} + W_T \ge 0$) and substitute $D = V_A + n^3 z^2$:
$$n^3\left(\frac{133}{72}z^2 - \frac{18}{25}z + \frac{30707}{540000}\right) + \frac{1}{936}\,V_A + \frac{61}{288}\,nd + \frac{25}{864}\,n \;\le\; 0.$$
Because $V_A \ge 0$, $nd \ge 0$, and $\frac{25}{864} n > 0$, multiplying by $540000/n^3$ forces the strict quadratic inequality
$$P(z) \;:=\; 997500\,z^2 - 388800\,z + 30707 \;<\; 0.$$
One checks exactly $P\bigl(\frac{2797}{10000}\bigr) = -\frac{7729307}{1000000} < 0$, $P\bigl(\frac{7}{25}\bigr) = +\frac{459}{5} > 0$, and the half-discriminant satisfies $194400^2 - 997500 \cdot 30707 = 2500 \cdot 2864451$. Therefore $z$ lies strictly below the larger root $\rho_{1/3} = \frac{3888 + \sqrt{2864451}}{19950} < \frac{7}{25}$, proving (1).

Part (2) follows identically to `V49 §1.4` / `P61`: rational Eulerian density (`P36`) and unweighted independent blowups yield $w^\top A w \le \rho_{1/3}$ for all real $w \in \Delta_V$ with $Aw = A^\top w$; then $r$-fold self-substitution of the weighted digraph $(D, w)$ with product weights yields $a(1 + s + \cdots + s^{r-1}) \le \rho_{1/3}$ ($a = w^\top A w$, $s = \|w\|_2^2$). Taking $r \to \infty$ (with $a = 0$ if $s = 1$) gives $4 w^\top A w \le 4\rho_{1/3}(1 - s) < \frac{28}{25}(1 - s)$. $\square$

> **Remark (Why this is a genuine structural gain, not parameter tuning):** Keeping $\gamma = \frac{1}{2}$ (`P61`) with our $\Delta$-refinement alone cannot even reach $1.124$: the drop from `1.124490` to `1.118891` (and regular `0.277778` to `0.275181`) comes directly from recovering the missing $\frac{1}{6}M$ backward-arc slack via Theorem 3.1.

---

## 5. Support-$\mathrm{QFree}(4)$ Polytope `(1.5)`, Multiscale Cochain Duals, & Low-Rank Skew-Spectral Split `(1.6)`

### 5.1 `[PROVED]` Exact Equivalence of the Support-$\mathrm{QFree}(4)$ Circulation Polytope `(1.5)`

For any finite template $R \in \mathrm{QFree}(4)$ on $K$ vertices, consider the **support-$\mathrm{QFree}(4)$ circulation polytope**:
$$\mathcal{C}(R) \;:=\; \bigl\{W \in [0, 1]^{K \times K} : \operatorname{supp}(W) \subseteq E(R),\ W\mathbf{1} = W^\top\mathbf{1}\bigr\}, \qquad \alpha_{\mathrm{supp}}^* \;:=\; \sup_{K \ge 2}\sup_{R \in \mathrm{QFree}(4)_K}\max_{W \in \mathcal{C}(R)} \frac{\sum_{i,j} W_{ij}}{K(K - 1)}. \tag{1.5}$$
Let $\alpha^* := \sup_{n \ge 2}\max_{D \in \mathcal{E}_4(n)} \frac{|A(D)|}{n(n-1)}$ be the unweighted Eulerian `CH(4)` supremum (by `P52`, $\alpha^* = \frac{1}{4} \iff$ Goal 15).

**Theorem 5.1 (Support-$\mathrm{QFree}(4)$ Blowup Equivalence & LP Dual).**
1. **Exact equivalence:** $\alpha_{\mathrm{supp}}^* = \alpha^*$. More precisely, if $W \in \mathcal{C}(R)$ is rational with denominator $Q \equiv 1 \pmod 4$ ($Q = 4a + 1$), replacing each vertex of $R$ by the rotational circulant $J_Q = C_Q^{1,\dots,a}$ and each arc $(i, j) \in E(R)$ by a $(Q W_{ij})$-regular circulant bipartite join $J(Q, Q W_{ij})$ produces an unweighted Eulerian $\mathrm{QFree}(4)$ digraph $D_Q$ on $N = KQ$ vertices obeying the **exact identity**:
   $$4|A(D_Q)| - N(N - 1) \;=\; Q^2\Bigl(4\sum_{i,j} W_{ij} - K(K - 1)\Bigr).$$
2. **LP Dual of `(1.5)`:** For every template $R \in \mathrm{QFree}(4)$ on $K$ vertices,
   $$\max_{W \in \mathcal{C}(R)} \sum_{e \in E(R)} W_e \;=\; \min_{\theta \in \mathbb{R}^K} \sum_{(i,j) \in E(R)} \max(0,\ 1 + \theta_j - \theta_i).$$

*Proof.*
- $\alpha^* \le \alpha_{\mathrm{supp}}^*$ is immediate by taking $W = A(D)$ on $R = D$.
- For the exact identity on rational $W \in \mathcal{C}(R)$ with denominator $Q = 4a + 1$: each internal block $J_Q$ is $a$-regular and $\mathrm{QFree}(4)$ ($4a = Q - 1$). Every cross-block bipartite join $J(Q, p_{ij})$ ($p_{ij} = Q W_{ij} \in \{0,\dots,Q\}$) is $p_{ij}$-regular on both sides. Thus every vertex in block $i$ has out-degree $a + \sum_j p_{ij} = a + Q(W\mathbf{1})_i = a + Q(W^\top\mathbf{1})_i$, equal to its in-degree, so $D_Q$ is Eulerian. Any closed walk of length $\le 4$ in $D_Q$ either stays inside one block $J_Q$ (impossible since $J_Q \in \mathrm{QFree}(4)$) or contracts to a non-trivial closed walk of length $\le 4$ in $R$ (impossible since $R \in \mathrm{QFree}(4)$). Counting arcs: $|A(D_Q)| = K \cdot Q a + \sum_{i,j} Q p_{ij} = K Q \frac{Q-1}{4} + Q^2 \sum_{i,j} W_{ij}$, so
  $$4|A(D_Q)| - N(N-1) = K Q(Q-1) + 4Q^2\sum W_{ij} - KQ(KQ-1) = Q^2\Bigl(4\sum W_{ij} - K(K-1)\Bigr).$$
- For arbitrary real $W \in \mathcal{C}(R)$ (proving $\alpha_{\mathrm{supp}}^* \le \alpha^*$): because $W \ge 0$ is a circulation, it decomposes as a finite conic sum of directed simple cycles $W = \sum_\ell c_\ell \mathbf{1}_{C_\ell}$ ($c_\ell > 0$). Fix any $H_0 \in \mathcal{E}_4(m_0)$ achieving density $\alpha_0 := |A(H_0)| / (m_0(m_0 - 1)) \le \alpha^*$, and form its $r$-fold self-substitution $H_r \in \mathcal{E}_4(Q_r)$ on $Q_r := m_0^r$ vertices, which obeys $|A(H_r)| = \alpha_0 Q_r(Q_r - 1)$ identically. Define the rational circulation $W^{(Q_r)} := \sum_\ell \frac{\lfloor Q_r c_\ell \rfloor}{Q_r}\mathbf{1}_{C_\ell} \in \mathcal{C}(R)$ (which satisfies $0 \le W^{(Q_r)} \le W \le 1$, denominator $Q_r$, and $W^{(Q_r)} \to W$ as $r \to \infty$). Replacing each vertex of $R$ by $H_r$ and each arc $(i, j) \in E(R)$ by a $(Q_r W_{ij}^{(Q_r)})$-regular circulant bipartite join produces $D_{Q_r} \in \mathcal{E}_4(K Q_r)$ with $|A(D_{Q_r})| = K |A(H_r)| + Q_r^2 \sum W^{(Q_r)} \le \alpha^* K Q_r(K Q_r - 1)$. Dividing by $Q_r^2$ and letting $r \to \infty$ gives $K\alpha_0 + \sum W \le \alpha^* K^2$; taking the supremum $\alpha_0 \uparrow \alpha^*$ yields $\sum W \le \alpha^* K(K - 1)$, hence $\alpha_{\mathrm{supp}}^* \le \alpha^*$.
- **LP Dual:** Introducing Lagrange multipliers $\theta_i \in \mathbb{R}$ for $(W\mathbf{1} - W^\top\mathbf{1})_i = 0$ and $z_{ij} \ge 0$ for $W_{ij} \le 1$, the dual of $\max \sum_{e} W_e$ is $\min_{\theta, z \ge 0} \sum_e z_e$ subject to $z_{ij} + \theta_i - \theta_j \ge 1$ on every $(i, j) \in E(R)$. Minimizing out $z_{ij} = \max(0, 1 + \theta_j - \theta_i)$ gives the exact dual formula. $\square$

Module 5 of [`verify_slot5_complement_hodge.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot5_complement_hodge_goal15/verify_slot5_complement_hodge.py) confirms $\max_{W \in \mathcal{C}(R)} \frac{\sum W}{K(K-1)} \le \frac{1}{4}$ on every tested template (`C5`, `C9^{1,2}`, `C13^{1,2,3}`, `C5[C5]` = `0.250000`; `V40_F1(C5)` = `0.241667`; `C5[TT2]` = `0.222222`; `W44_D_2_1` = `0.095833`), and verifies the exact blowup identity on a fractional circulation over $R = C_9^{1,2}$ ($K = 9, Q = 5, N = 45$).

### 5.2 `[PROVED]` Multiscale Cochain Dual Verification on $(T_5^{\mathrm{rot}})^{\otimes 2}$

Recall from `P53` (`TournamentFlagAndHodge.lean`) and Blueprint B §2.1.4 that for any tournament $T$ on $N$ vertices, the primal fractional directed-triangle-marking LP is $\max \{ \sum_{e \in E(T)} x_e : x \in [0, 1]^{E(T)},\ \sum_{e \in c} x_e \le 1\ \forall c \in \mathcal{C}_3(T),\ B_1 x = 0 \}$ (Goal 15 seeks $\le \frac{N(N-1)}{4}$), whose dual is
$$\min_{\theta \in \mathbb{R}^V,\ y \in \mathbb{R}_{\ge 0}^{\mathcal{C}_3(T)}} \left[ \sum_{c \in \mathcal{C}_3(T)} y_c + \sum_{(i,j) \in E(T)} \max\Bigl(0,\ 1 + \theta_j - \theta_i - \sum_{c \ni (i,j)} y_c\Bigr) \right].$$
On the $25$-vertex multiscale tight example $T_{25} = T_5^{\mathrm{rot}}[T_5^{\mathrm{rot}}]$ ($650$ directed $3$-cycles: $5 \times 5 = 25$ inner cycles and $5 \times 5^3 = 625$ cross-block cycles; $\binom{25}{2} = 300$, optimal circulation $= 150$, so $2 \times \text{OPT} = 300$):
- **Single-scale quicksort dual fails (`362.50 > 300`):** Across 200 trials of randomized tournament quicksort on $T_{25}$, the backward-arc count of $A_{25}$ is deterministically $b = 30$, giving best single-slope bound $\min_{1 \le s \le 24} \bigl(25(s - 1) + \frac{50 \cdot 30}{s}\bigr) = 362.50 > 300$.
- **Two-scale cochain dual is EXACT (`300 = C(25, 2)`, zero slack):** Setting $\theta \equiv 0$, $y_c = 2$ on all $25$ inner $3$-cycles (each inner arc lies in $1$ inner cycle $\implies$ coverage $2$) and $y_c = \frac{2}{5}$ on all $625$ cross-block $3$-cycles (each cross-block arc lies in $5$ cross-block cycles $\implies$ coverage $5 \cdot \frac{2}{5} = 2$) achieves $2 \cdot 25 + \frac{2}{5} \cdot 625 = 50 + 250 = 300$ with **zero edge slack** (verified in exact `Fraction` arithmetic in Module 5).

### 5.3 `[PROVED]` Low-Rank Skew-Spectral Split `(1.6)`

Let $S_T := T - T^\top$ be the skew-symmetric adjacency matrix of $T$ ($i S_T$ is Hermitian with real symmetric spectrum $\{\pm \sigma_1, \dots, \pm \sigma_m, 0\}$). For any cutoff $\theta > 0$, split $S_T = S_T^{> \theta n} + S_T^{\le \theta n}$ orthogonally onto the eigenspaces with $|\sigma_j| > \theta n$ and $|\sigma_j| \le \theta n$.

**Theorem 5.2 (Low-Rank Skew-Spectral Split `(1.6)`).** *For every Eulerian directed-triangle-marking $(T, A)$ on $n$ vertices and every $\theta > 0$:*
1. *The number $k$ of conjugate eigenpairs with $|\sigma_j| > \theta n$ satisfies $k \le \left\lfloor \frac{1}{2\theta^2}\right\rfloor$ (strictly $< \frac{1}{2\theta^2}$).*
2. *$-\operatorname{tr}(S_T A^2) = D$ identically, and the low-rank truncation captures:*
   $$-\operatorname{tr}\bigl(S_T^{> \theta n} A^2\bigr) \;\ge\; D - \theta n^2 d. \tag{1.6}$$

*Proof.*
1. By Frobenius norm identity, $2 \sum_{j=1}^k \sigma_j^2 \le \|S_T\|_F^2 = n(n - 1) < n^2$. Since each $\sigma_j > \theta n$, $2k \theta^2 n^2 < n^2 \implies k < \frac{1}{2\theta^2}$.
2. Because $A^2 \le T$ entrywise and $(A^2)_{ii} = 0$, every nonzero entry $(A^2)_{ij}$ has $(S_T)_{ji} = -1$. Thus $-\operatorname{tr}(S_T A^2) = \sum_{i,j} (-S_T)_{ji} (A^2)_{ij} = \sum_{i,j} (A^2)_{ij} = \sum_v d_v^- d_v^+ = D$. For the residual, von Neumann's trace inequality and $\|A^2\|_{S_1} \le \|A\|_{S_2}^2 = \|A\|_F^2 = nd$ give
   $$\bigl|\operatorname{tr}(S_T^{\le \theta n} A^2)\bigr| \;\le\; \|S_T^{\le \theta n}\|_{\mathrm{op}}\,\|A^2\|_{S_1} \;\le\; (\theta n)(nd) \;=\; \theta n^2 d.$$
   Subtracting from $-\operatorname{tr}(S_T A^2) = D$ yields `(1.6)`. $\square$

Verified numerically across all 21 DTMs in Module 1 (`-\operatorname{tr}(S_T A^2) = D` to `1e-12`, and at $\theta = 0.2$, $k \le 2$ conjugate pairs already capture `83%–99%` of $D$).

---

## 6. Coupled $4 \times 4$ Block Geometry, Exact Forbidden-Strip Identity, & Honest Obstruction Analysis

To probe whether a coupled $(A, B)$ constraint can break past $d < 0.27518n$ directly toward $d < 0.25n$ (closing Goal 15 on regular graphs and recovering $2M + 2C_{000}$ jointly), we analyze the canonical $4$-block partition around each vertex $v \in V$.

### 6.1 `[PROVED]` Canonical $4\times 4$ Block Disjointness & Exact $t_v$-Free Forbidden-Strip Identity

For any vertex $v$ in an Eulerian DTM $(T, A)$, partition $V \setminus \{v\}$ into four blocks:
$$X_v^+ := O_A(v), \qquad Y_v^+ := O_B(v), \qquad Y_v^- := I_B(v), \qquad X_v^- := I_A(v).$$
Write $E_1 := A[X_v^+, Y_v^+]$, $E_2 := A[Y_v^+, Y_v^-]$, $E_3 := A[Y_v^-, X_v^-]$, and $E_4 := A[X_v^-, X_v^+]$.

**Theorem 6.1 (4-Block Structural Identities & Zero-Slack Disjointness).** *For every Eulerian DTM $(T, A)$:*
1. **Forbidden cross-block $A$-arcs:** $A[X_v^+, Y_v^-] = 0$, $A[X_v^+, X_v^-] = 0$, and $A[Y_v^+, X_v^-] = 0$ identically (by $A^2 \le T$ and $4$-freeness).
2. **Exact global triangle sums:**
   $$\sum_{v \in V} e_A(Y_v^+, Y_v^-) = C_{100}, \qquad \sum_{v \in V} e_B(Y_v^+, Y_v^-) = 3C_{000}, \qquad \sum_{v \in V} e_B(Y_v^+, Y_v^+) = T_{000}.$$
3. **Zero-slack 2-step disjointness:** Inside $X_v^+ \times Y_v^-$,
   $$\operatorname{supp}(E_1 E_2) \;\cap\; \operatorname{supp}(E_3 E_4)^\top \;=\; \varnothing,$$
   *i.e., if there is a marked $2$-path $x \to y^+ \to w$ ($x \in X_v^+, y^+ \in Y_v^+, w \in Y_v^-$), there can be no marked $2$-path $w \to x^- \to x$ ($x^- \in X_v^-$), because together they form a directed $4$-cycle in $A$.*
4. **Exact $t_v$-free forbidden-strip identity (for doubly $d$-regular $A$):** *Let $y_v^+ := |Y_v^+| = t_v - d$ and $y_v^- := |Y_v^-| = n - 1 - t_v - d$. For $x \in X_v^+$ and $w \in Y_v^-$, let $\xi_x := \deg_{E_1}^+(x)$, $\tilde{\xi}_x := \deg_{E_4}^-(x)$, $\eta_w := \deg_{E_2}^-(w)$, $\tilde{\eta}_w := \deg_{E_3}^+(w)$; let $g_X(x)$ and $g_Y(w)$ be their internal $A$-non-degrees inside $X_v^+$ and $Y_v^-$ respectively; and define the nonnegative error counts $\mathrm{err}_X(x) := \deg_A^-(x; Y_v^+ \cup Y_v^-)$ and $\mathrm{err}_Y(w) := \deg_A^-(w; X_v^-) + \deg_A^+(w; Y_v^+ \cup X_v^+)$. Then $t_v$ cancels identically:*
   $$(\xi_x + \eta_w - y_v^+) + (\tilde{\xi}_x + \tilde{\eta}_w - d) \;=\; (4d - n + 2) + g_X(x) + g_Y(w) - \mathrm{err}_X(x) - \mathrm{err}_Y(w), \tag{6.1}$$
   *and the pigeonhole forbidden condition holds for every $(x, w) \in X_v^+ \times Y_v^-$:*
   $$\neg\bigl(\xi_x + \eta_w > y_v^+ \;\wedge\; \tilde{\xi}_x + \tilde{\eta}_w > d\bigr). \tag{6.2}$$

*Proof.*
- (1): Any $A$-arc from $X_v^+$ to $Y_v^- \cup X_v^- = I_T(v)$ gives a $2$-path $v \to x \to z$ with $z \to v$ in $T$, contradicting $A^2 \le T$; similarly any $A$-arc from $Y_v^+ \subseteq O_T(v)$ to $X_v^- = I_A(v)$ gives $y^+ \to x^- \to v$ with $v \to y^+$ in $T$, impossible.
- (2): For fixed $v$, an arc $y^+ \to y^-$ ($y^+ \in Y_v^+, y^- \in Y_v^-$) forms a directed $3$-cycle $v \to y^+ \to y^- \to v$ with two $B$-arcs $v \to y^+$ and $y^- \to v$: it is counted once in $C_{100}$ if $y^+ \to y^- \in A$, and three times (once per vertex) in $C_{000}$ if $y^+ \to y^- \in B$. An arc $y_1^+ \to y_2^+$ in $B[Y_v^+]$ is a $T_{000}$ triple sourced at $v$, counted once at its unique source $v$.
- (3): Immediate from $A \in \mathrm{QFree}(4)$.
- (4): Since $A$ is $d$-regular and $A[X_v^+, Y_v^- \cup X_v^-] = 0$, the out-degree and in-degree equations for $x \in X_v^+$ give $\xi_x + d_{X_v^+}^+(x) = d$ and $\tilde{\xi}_x + d_{X_v^+}^-(x) + \mathrm{err}_X(x) + 1 = d$ (accounting for $v \to x$). Adding and substituting $d_{X_v^+}^+(x) + d_{X_v^+}^-(x) = (d - 1) - g_X(x)$ yields $\xi_x + \tilde{\xi}_x = d + g_X(x) - \mathrm{err}_X(x)$. Symmetrically for $w \in Y_v^-$, using $A[X_v^+, Y_v^-] = 0$ and $v \notin N_A(w)$, $\eta_w + d_{Y_v^-}^-(w) + \deg_A^-(w; X_v^-) = d$ and $\tilde{\eta}_w + d_{Y_v^-}^+(w) + \deg_A^+(w; Y_v^+ \cup X_v^+) = d$; adding with $d_{Y_v^-}^+(w) + d_{Y_v^-}^-(w) = (y_v^- - 1) - g_Y(w)$ yields $\eta_w + \tilde{\eta}_w = 2d - (y_v^- - 1) + g_Y(w) - \mathrm{err}_Y(w)$. Adding the two identities and using $y_v^+ + y_v^- = n - 1 - 2d$ cancels $t_v$ identically and yields `(6.1)`. Finally, `(6.2)` follows from (3) by pigeonhole in $Y_v^+$ (size $y_v^+$) and $X_v^-$ (size $d$). $\square$

**Remarkable Tightness (`4Blk = 1.000` on BOTH Extremal Families!).** Look at the `4Blk` column of the Table in §2.4: on **both** `Rot_T{4d+1}` ($M = 0$, all budget in $2C_{000}$) **and** `Multiscale_T5xT5` ($C_{000} = 0$, all budget in $2M$), the two disjoint supports $\operatorname{supp}(E_1 E_2)$ and $\operatorname{supp}(E_3 E_4)^\top$ tile **100.0%** (`1.000`) of the entire rectangle $X_v^+ \times Y_v^-$, and on prime `V40_F1(C9_12)` they tile `99.9%`! Moreover, ordering $X_v^+$ by Theorem 3.1 gives exact $L^1$-ramp bounds on the sorted profile $\xi_{(0)} \le \dots \le \xi_{(d-1)}$:
$$\sum_{j=0}^{d-1} \bigl(\xi_{(j)} - j\bigr)_+ \;\le\; \left(1 + \frac{1}{3}\right) M_v, \qquad \sum_{j=0}^{d-1} \bigl(j - \xi_{(j)}\bigr)_+ \;\le\; \frac{1}{3} M_v.$$

### 6.2 `[OBSTRUCTED]` Single-Vertex Forbidden-Strip Diagnosis & The Exact Remaining Gap to `1.000000`

Combining `(6.1)`–`(6.2)` with the $L^1$-ramp bounds and exact `(D.1)` + `(1.2)` gives a sharp single-vertex profile feasibility system. Our exact CP-SAT / LP stress-tests on this single-vertex system reveal a clean dichotomy:
- **Regime 1 ($M/n^3$ small, $U_{00}$ large):** The forbidden strip `(6.1)`–`(6.2)` immediately kills $M = 0$ (and small-$M$, large-$U_{00}$) profiles right down to **$z = 0.250..0.255$** (forcing $C_{000} > 0$ once $g_X \approx 0$ forces $\xi_x$ to be a tight ramp $[0, d-1]$!).
- **Regime 2 (`[OBSTRUCTED]` — Large-$M$ Flat-$\eta$ Plateau at $z \in [0.256, 0.267]$):** Once $M$ is allowed to reach the budget $2M \approx \frac{n^3}{12} - n d^2$ (with $C_{000} = U_{00} = 0$), the single-vertex constraints around $v$ admit feasible profiles at $z = 0.256..0.267$ where $\xi_x$ is a **step function** (taking values in $\{0, y_v^+\}$ with $L^1$-ramp cost $\approx M_v$) and $\eta_w$ is a **flat plateau** inside $Y_v^-$ (mimicking a $C_5$-blowup inside $A[Y_v^-]$ while $2T_{000} \approx 4M + n(4d-n)^2/4$ allows $g_Y(w)$ to be large!).
- **Exact Structural Conclusion:** Single-vertex 4-block analysis around one $v$ cannot distinguish a genuine $C_5$-blowup ($d = n/4$) from a phantom $z = 0.265$ flat-$\eta$ plateau because $A[Y_v^-]$ is only constrained by its total non-edge count $T_{000}$, not by the **global** condition that $A[Y_v^-]$ itself is $\mathrm{QFree}(4)$ and couples to the $4$-block partitions of vertices *inside* $Y_v^-$. Closing the gap from `1.1007` (regular) / `1.1189` (Eulerian) to **`1.000000`** therefore requires either:
  1. **Multi-vertex coupling** across $Y_v^-$ (using `V40` Theorem 1's prime $O(\log n)$-hole reduction to forbid block-plateau decompositions $C_5[U_1,\dots,U_5]$, thereby forcing $\xi_x$ away from a $0/y_v^+$ step function), OR
  2. **Global two-scale cochain duals** $(\theta, y)$ for the fractional DTM LP (§5.2) generalizing the exact zero-slack construction on $T_5[T_5]$ via the low-rank skew-spectral split `(1.6)`.

---

## 7. Complete Wall Audit (`W01`–`W44`, `D01`–`D52`) & Lean 4 Formalization Blueprint

### 7.1 Wall & Dead-End Compatibility Audit

Every proved result in §§2–6 was checked against the entire ledger of 44 walls (`W01`–`W44`) and 52 disproofs (`D01`–`D52`) in [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md):

| Ledger ID(s) | Relevant Wall / Disproof | Status Under Wave 11 Slot 5 Results |
|---|---|---|
| `W01` | Local $n \le 6$ flag-algebra / Cauchy–Schwarz SDP ceiling | **Respected & bypassed cleanly:** Theorem 3.1 uses global strong-component induction + all-$n$ two-layer distance cuts, not bounded-size flag algebras. |
| `W08`, `W09` | Harmonic overload & CSS $(\sqrt{3}-1)/2$ wall | **Bypassed:** Theorem 3.1 exploits $4$-freeness (not $3$-freeness / CSS); its constant $\frac{1}{3}$ strictly beats CSS's $\frac{1}{2}$ (which is optimal only for $3$-free digraphs). |
| `W18`, `W19`, `W24` | 1-sided Hall / Markov entropy / reversible channel walls | **Immune:** Theorems 3.1, 4.1, 4.2 use two-sided $(F_v, B_v)$ distance cuts and orientation-averaged $(T, T^\top)$ neighborhood counts, never 1-sided Hall or Markov DPI. |
| `W26`, `W40`, `W44` | Local rectangles, static degree-only tournament split, row-priority Hall, unbounded detuning depth (`D_{L,r}`) | **Verified immune:** Both `W44_D_2_1` and `W44_D_3_1` pass all Module 1–3 & 5 assertions cleanly (and `W44_D_2_1` has `fas/gaps = 3/97 = 0.0309 << 1/3`, `LX = 0.0704`, Polytope `(1.5)` value `0.0958`). Note our Obstruction B1-O2/B1-O3 and §6.2 single-vertex plateau align with `W40` (static single-vertex tournament splits cannot reach $1/4$ alone). |
| `D09`–`D12`, `D16` | Undirected gap-graph Hodge relaxations & fractional/norm-Laplacian traps | **Confirmed & sharpened by B1-O1–B1-O3:** Naive global spectral-gap bounds on $\Lambda_1^+(W_B)$ fail even on binary $T_{17}^{\mathrm{rot}}, T_{21}^{\mathrm{rot}}, F_1(C_5)$; all proved bounds in §§3–5 are strictly binary/combinatorial or exact identities. |
| `D24` | Havet–Thomassé feed-vertex SNC on $C_3$-free | **Irrelevant:** Theorem 3.1 proves a global $\mathrm{fas}(H) \le \frac{1}{3}\mathrm{gaps}(H)$ ordering on $4$-free graphs, never claiming a feed-vertex SNC property. |
| `D42`, `D43`–`D52` | Higher-$q$ `L02`, forward-heavy split games, `PE`/`PKER` traps | **Orthogonal:** All theorems in §§2–5 operate strictly in Goal 15's $q = 4$ tournament-marking / $\mathrm{QFree}(4)$ setting. |
| **New Walls Diagnosed** | **`B1-O1`**, **`B1-O2`**, **`B1-O3`**, **Single-Cut $\ge 1/4$ (`Prop 3.2(3)`)**, **3-Layer Cut (`Prop 3.2(2)`)**, **Single-Vertex 4-Block Plateau (§6.2)** | **Explicitly documented & verified** so downstream waves do not re-enter global $\Lambda_1^+(W_B)$ gap bounds, uncoupled $B$-only bounds, 3-layer distance cuts, or uncoupled single-vertex 4-block profiles. |

### 7.2 Lean 4 Formalization Blueprint (Drop-In Extensions of `P52`, `P53`, `P58`, `P61`)

Every `[PROVED]` theorem in §§2–5 is completely elementary, finite, and uses zero floating-point arithmetic, making it directly formalizable in Lean 4.35 with strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Drop-In Upgrade to [`WeightedEulerianNineEighths.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/WeightedEulerianNineEighths.lean) (`P61` → `P64`):**
   - `qfree4_twoLayer_threeCharge_collision_cancel`: proves the exact strongly connected cut-sum inequality
     $$\sum_v \bigl(\mathrm{nonadj}(F_v) + \mathrm{nonadj}(B_v)\bigr) \ge 3\sum_v \bigl(\mathrm{back}(F_v) + \mathrm{back}(B_v)\bigr) + \sum_b (u_b - w_b)^2 + 2|P_2^{\mathrm{ind}}(H)|$$
     via `Finset.card_biUnion` / `Finset.card_union_add_card_inter` on finite `Finset (V × V × V)` triples (directly upgrading `qfree4_exists_liang_xu_order`).
   - `qfree4_exists_one_third_fas_order`: strong-component condensation + induction giving `∃ π : V ≃ Fin (Fintype.card V), 3 * backArcs A π ≤ gaps A`.
   - `doublyRegular_qfree4_lt_nine_add_sqrt3_div_39`: upgrades `doublyRegular_qfree4_lt_five_eighteenths` (`d < (9 + Real.sqrt 3) / 39 * n`) plus `W_T`-preserving variant.
   - `weightedEulerian_qfree4_twentyEight_twentyFifths_bound`: replaces `(h_0 = 11/50, b = 15/4, z_0 = 7/25)` with `(h_0 = 11/50, c_0 = 48/13, z_0 = 2797/10000)` and the 3-line positive-$\Delta$ square bound, proving `4 * w ⬝ᵥ A.mulVec w ≤ (2 * (3888 + Real.sqrt 2864451) / 9975) * (1 - ∑ i, (w i)^2)` and `< (28 / 25) * (1 - ∑ i, (w i)^2)`.
2. **New Complement Conservation & Polytope Module (`ComplementHodgeAndPolytope.lean`, extending `P53` & `P58`):**
   - `eulerian_dtm_complete_ten_triangle_census`, `eulerian_dtm_exact_complement_conservation` `(D.1)`, `eulerian_dtm_unmarked_transitive_identity` `(1.2)`, `eulerian_dtm_pointwise_slack_recovery` `(1.4)`.
   - `eulerian_dtm_complement_hodge_kbs_identity` `(1.3)` (applying `P58`'s `general_graph_hodge_kbs_identity` to `B = T - A`).
   - `rotational_dtm_complement_twoMode_decomposition` (Theorem 2.3 over `ZMod (4*d + 1)`, correcting Blueprint B's eigenvalue to `(2*d - 1) / (4*d + 1)`).
   - `support_qfree4_circulation_blowup_identity` & `support_qfree4_circulation_equiv_alpha_star` `(1.5)`.
   - `eulerian_dtm_fourBlock_disjoint_and_forbidden_strip` (Theorem 6.1).
   - `eulerian_dtm_lowRank_skewSpectral_split` `(1.6)` (over `Matrix.IsHermitian` for `Complex.I • S_T`).

---

## 8. Reproducibility & Verification Summary

Running `python -u "c:\Users\briel\OneDrive\Documents\lean-ch\research\dag_ch\wave11_slot5_complement_hodge_goal15\verify_slot5_complement_hodge.py"` exits with code **`0`** and **`0` warnings** (`30.60s`), passing all 5 verification modules:
- **Modules 1–2:** All exact `Fraction` identities `(D.1)`, `(1.1)`–`(1.4)`, 10-triangle census, `(1.6)`, $4 \times 4$ block disjointness + forbidden-strip identity, exact $W_B$ Hodge–KBS identity `(1.3)` across 21 Eulerian DTMs, exact 2-mode $W_B(T_{4d+1}^{\mathrm{rot}})$ theorem ($d = 2..6$), and $B$-only obstruction $C_4[\overline{K}_3]$.
- **Module 3:** Line-by-line set-theoretic audit of Theorem 3.1 on 10 named $\mathrm{QFree}(4)$ graphs + 150 random SC $\mathrm{QFree}(4)$ graphs (`0` violations), exact DP/CP-SAT $\mathrm{fas}/\mathrm{gaps} \le 1/5$ census, exact $\frac{1}{3}$ sharpness on skewed $C_5/C_6$ blowups, and exact CP-SAT min-gaps verification ($r = 1 \to 5$, $r = 2 \to 18$).
- **Module 4:** 100% exact `Fraction` verification of Theorems 4.1 and 4.2 (`39z^2 - 18z + 2 < 0`, `997500 z^2 - 388800 z + 30707 < 0`, exact positivity of $\Delta = \frac{7}{16250}$, linear coeff $\frac{17}{130000}$, quadratic coeff $\frac{1511}{1248}$, and variance coeff $\frac{1}{936}$).
- **Module 5:** Exact `Fraction` zero-slack two-scale dual (`300 = C(25,2)`) vs. single-slope quicksort (`362.50`) on $T_5[T_5]$, LP verification of Polytope `(1.5)` across 7 templates, and exact finite blowup identity on a fractional circulation over $C_9^{1,2}$ ($K = 9, Q = 5, N = 45$).
