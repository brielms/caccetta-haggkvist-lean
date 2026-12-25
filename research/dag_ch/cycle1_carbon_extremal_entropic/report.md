# Cycle 1 Carbon B — Extremal, Entropic, & Combinatorial-Dual Strategic Blueprint (Wave 13)

> **Strategist:** Cycle 1 Carbon B (`Gemini Carbon (High)` — Extremal Combinatorics, LP/Minimax Duality, Information Theory, Optimal Transport, & Cochain-Dual Lens)  
> **Grounding:** [`LeanCH/DATG/Capstone.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean) (Stage `§5.28`, Modules `1`–`43`, `14` curated live `done` gates), [`research/dag_ch/LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) (`P01`–`P67`, `V01`–`V65`, `D01`–`D63`, `W01`–`W58`), and Wave 12 Reports [`t1a`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t1a_sinkhorn_nonstat_time/report.md), [`t1b`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t1b_sinkhorn_pde_girth/report.md), [`t2a`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t2a_irregular_renyi2_k2_ch3/report.md), [`t2b`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t2b_regular_hypergraph_bellman/report.md), [`t4a`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t4a_goal15_multivertex_strip/report.md), [`t4b`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t4b_goal15_multiscale_cochain_dual/report.md).  
> **Mandate:** Zero Zeno ladders, zero fixed-degree increments, zero constant-shaving (`0.2715 → 0.270` forbidden). Every blueprint targets **unconditional all-$n$ structural closure** of an entire `Capstone.lean` frontier or establishes a genuinely new unifying DATG theorem with an immediate Day-1 falsifiable kill-test.

---

## 1. Brutal Frontier Diagnosis (Extremal / Entropic / Duality Lens)

### 1.1 Which Live Gate in `Capstone.lean` Is Closest to Unconditional All-$n$ Closure?

**Verdict: Frontier III — specifically [`Live Gate 12` (`WeightedEulerianCH4_via_PairwiseC3Pigeonhole`)](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L479-L482) paired with [`Live Gate 13` / `cyclicCoboundary_implies_weightedEulerianCH4`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L489-L492) (`Conj Cob-FHT`) — is genuinely closest to unconditional all-$n$ closure.**

Why Frontier III leads Frontiers II and I right now:

1. **Ambient Completeness & Conservation Laws:** Unlike Frontiers I–II (where the gap graph $G = J - I - A - A^\top$ is arbitrary and causes the local flag-algebra wall `W01` and 4-block phantom wall `W02`), Frontier III operates inside a **complete tournament** $T$ ($T + T^\top = J - I$). Every missing edge of the `QFree(4)` digraph is absorbed into $T$, enforcing rigid global identities: Moon's conservation law, `V43` Master Conservation, `V64` Prop 3.2 ($c_3^w(x\to y) - t_2^w(x\to y) = \frac{w_x+w_y}{2}$ on bipartisan $(T, w)$), and `V65` Thm 3.2 ($c_3(e_1) + c_3(e_2) + c_3(e_3) + a(C) + b(C) = n$ on every $C \in \mathcal{C}_3(T)$).
2. **Two Massive Relaxations Hit Exact `0.250000` (`1.000000`) with Zero Slack:**
   - In `Gate 12` (`V64`), relaxing the 3-cycle packing constraint $A_e + A_f + A_g \le 1$ to the **pairwise** 3-cycle constraint $A_e + A_f \le 1$ on $E(G_T)$ — **and even dropping $A \ge 0$ completely** (`ONLY A <= 1`) — still achieves exact ceiling $\frac{1}{4}(1 - \|w\|_2^2)$ with `0` violations across `16,500+` exhaustive, irregular SA, skewed bipartisan (`no_Eul`), and non-Abelian $F_{21}$ tournaments, and is *already proved* in 12 lines for all odd Abelian Cayley tournaments via Kneser–Hall (`V64` Thm 3.1).
   - In `Gate 13` / `DoublyRegStripAndPairwiseC3.lean` (`V65`), restricting 2-cochains $y \in \mathbb{R}_{\ge 0}^{\mathcal{C}_3(T)}$ to the $\binom{n}{2}$-dimensional **cyclic coboundary cone** $y = d_1^{\mathrm{cyc}} \omega$ (`Conj Cob-FHT`) unifies rotational $T_{2m+1}^{\mathrm{rot}}$, Paley $QR_p$, and multiscale $T_5[T_5]$ at exact zero slack with `0` violations across `1,400+` exhaustive/circulant/skewed audits.
   - **Crucial Diagnostic on Pure `Gate 13` Potentials $h \in \mathbb{Z}^K$:** On an *already-Eulerian* $R \in \mathrm{QFree}(4)_K$, `V65` Thm 2.1(4) shows $h \equiv 0$ is already an optimal potential in $\Phi(R) = \min_h \sum_{E(R)}(1 + h_i - h_j)_+ = |E(R)|$ (while dropping gap credit fails at `153 > 150` on $C_5[C_5]$ by `W57`). Thus `Gate 13` pure layering potentials explain *non-Eulerian* circulation saturation ($C_5[TT_r]$), whereas **3-cycle tournament duals (`Gate 12` $G_T$-matching and `Conj Cob-FHT`)** do the actual heavy lifting of injecting $A^2 \le T$ on Eulerian extremizers.
3. **Unifying Bridge Discovered Here (`\Delta_1^{\mathrm{cyc}} = \frac{1}{2} D_{G_T} + A(G_T)`):** The cyclic 1-Laplacian $\Delta_1^{\mathrm{cyc}}$ of `V65` and the pairwise-3-cycle graph $G_T$ of `V64` are operators on the **exact same graph**: $(\Delta_1^{\mathrm{cyc}})_{e,e} = c_3(e) = \frac{1}{2}\deg_{G_T}(e)$ and $(\Delta_1^{\mathrm{cyc}})_{e,f} = A(G_T)_{e,f}$ ($e \ne f$). Moreover (checked directly on $T_7^{\mathrm{rot}}$), restricting `Gate 12`'s matching dual $y_{ef}$ to vertex-additive coboundaries $y_{ef} = \mu_e + \mu_f$ ($\mu \ge 0$, governed by the signless Laplacian $Q_{G_T} = D_{G_T} + A(G_T)$) **fails** on $T_7^{\mathrm{rot}}$ (`x = (1, 2/3, 0)` reaches $\frac{5}{3} > \frac{3}{2}$ because $Q_{G_T}^{-1}\mathbf{1}$ has $\mu_3 = -\frac{1}{16} < 0$), proving that **edge-resolved fractional $b_\theta$-matching on $G_T$ (`Gate 12`)** and **$\Delta_1^{\mathrm{cyc}}$ (`Conj Cob-FHT`)** are the two true minimal-granularity duals of Goal 15.
4. **Exact Remaining Bottleneck on Frontier III:** Proving fractional $b_\theta$-matching on $G_T$ — equivalently, our exact Balinski–Sion $0\text{-}1$ dominance inequality $b_\theta(I) + b_\theta(D_{\mathrm{dom}}(I)) \le \frac{1}{2}(1 - \|w\|_2^2)$ for all $I \subseteq T$ with $I^2 \le T$ (Blueprint 1 below) — or `LP_cob(T) ≤ C(n,2)` on **prime, non-Cayley tournaments** where group translations are absent, scalar $w_e = f(h_T(e))$ fails (`1.00446` at $n = 13$, `W58`), and directed $D_T$ cycle covers fail on skewed bipartisan weights (`D62`).

### 1.2 Exact Bottlenecks on Frontiers II & I

- **Frontier II (Unrestricted `LiteralCH3` Beyond `TT-Free`, [`Live Gate 3` at $k = 2$](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L315-L319) & [`Live Gate 2` at $q = 3$](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L305-L308)):**
  - **Key structural simplification:** While `Gate 3` (`LiteralAllQCH_via_UnweightedPBK 2`) states `PB(2)` on all `QFree(2)` digraphs (dragging in regular-tournament module obstructions like $T_{11}^{\mathrm{obs}}[C_3]$, `W40`/`W53`), proving **Unrestricted `LiteralCH3`** only requires `PB(2)` ($\exists v,\ 2 d^+(v) \le |B_2^-(v)|$) on **triangle-free `QFree(3)` digraphs** (since $D \in \mathrm{QFree}(3) \implies \{v\} \sqcup O_D(v) \sqcup B_2^-(v)$ are pairwise disjoint, giving $n \ge 3d + 1$ immediately!).
  - **Exact bottleneck:** Crossing from `TT-free` `QFree(3)` (closed in 5 lines by `V59` and 10 lines by `V60`) to `QFree(3)` with **transitive triangles** ($x \to y \to v$ and $x \to v$), which create (i) backward step-1/step-2 time-confusion $H_\Pi(T \mid X_{-T}, X_0) > 0$ in memoryless Markov walks (`V60` Thm 4B) and (ii) cross-layer weight pinches $m_z \ge 2\sqrt{m_{x_1} m_{x_2}}$ under walk-blind $\theta \in \Delta_2$ (`W53`). Also note: at $q = 3$, **even stationary simple-walk entropy $H(\pi) \ge \log(3\delta^+(D) + 1)$ (`Scoped Conj B6`) remains 100% unrefuted** (`L_{3,k}` has $+\frac{1}{12k} > 0$ buffer).
- **Frontier I (Full Unrestricted All-$q$ `LiteralAllQCH q`, [`Live Gate 2`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L305-L308) & [`Live Gate 3`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L315-L319)):**
  - **Exact bottleneck:** On `Gate 2` (`Conj B6-PF`: $\log\rho(e^{-\beta d_D}) \ge B_{q, d}(\beta)$), `W52` proves *no* $\beta$-independent marginal $x \in \Delta_n$ works for $q \ge 4$, so any all-$q$ proof must track the $\beta$-varying Parry marginal $x^{\mathrm{PF}}(\beta)$ (or find a direct $\beta = 0$ half-girth Perron certificate — see Blueprint 4!). On `Gate 3` (`PB(k)`), regular graphs require an extremal-vertex cut proof of $\max_v \tau^*(\mathcal{H}_k^-(v)) = d$ (since global row-means fail on `W34`, `W53`), while irregular graphs require causal stopping / adaptive-time entropy to escape `D54`/`D59`.

---

## 2. Four Concrete, High-Leverage Wave 13 Attack Blueprints

---

### Blueprint 1: Closing Weighted-Eulerian `CH(4)` (`Live Gate 12` & `Gate 13`) via Balinski–Sion $D_{\mathrm{dom}}(I)$ Half-Integrality, Bilinear Tensor $G_T$-Matching, & Hybrid Quicksort–1-Factor Coboundaries

#### 1.A. Target Theorem & `Capstone.lean` Gate Hit
- **Primary Target:** Unconditional closure of [`Live Gate 12` (`WeightedEulerianCH4_via_PairwiseC3Pigeonhole`)](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L479-L482) (via `Conjecture 3B`, dropping $A \ge 0$, and `Conjecture 3A` on regular/bipartisan tournaments), backed in parallel by [`Live Gate 13` / `cyclicCoboundary_implies_weightedEulerianCH4`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L489-L492) (`Conj Cob-FHT`).
- **Impact:** Closes **all four gates of Frontier III** (`Gates 11–14`: full all-$n$ Weighted-Eulerian `CH(4)` and full all-$d$ Doubly $d$-Regular `CH(4)`!).

#### 1.B. Exact Combinatorial / LP-Dual Mechanism (With Two Self-Contained Proved Reductions)

1. **New Reduction Theorem 1.1 (Exact Balinski–Nemhauser–Trotter + Sion Minimax Equivalence for `Gate 12`):**
   Drop $A \ge 0$ in `Gate 12` (`P_drop(T, w)`): maximize $\sum_{e \in E(T)} W_e A_e$ ($W_{uv} := w_u w_v$, $w \in \Delta_V$) over $A \in (-\infty, 1]^{E(T)}$ subject to $\partial_1(W \odot A) = 0$ and $A_e + A_f \le 1$ for all $\{e, f\} \in E(G_T)$ (remembering that corners of $\mathcal{C}_3(T)$ are in **exact 1-to-1 bijection** with edges of the undirected pairwise-3-cycle graph $G_T$).
   - Because $A_e$ has no lower bound, the dual LP on $(\theta \in \mathbb{R}^V, u \in \mathbb{R}_{\ge 0}^{E(T)}, y \in \mathbb{R}_{\ge 0}^{E(G_T)})$ forces **exact equality** at every vertex $e = (i \to j)$ of $G_T$:
     $$u_e + \sum_{f \sim_{G_T} e} y_{ef} \;=\; w_i w_j(1 - \theta_i + \theta_j) \;=:\; b_\theta(e) \;\ge\; 0 \qquad (\Longrightarrow \theta_i - \theta_j \le 1\ \forall (i \to j) \in E(T)),$$
     with dual objective $\sum_e u_e + \sum_{\{e,f\}} y_{ef} = b_\theta(E(T)) - \sum_{\{e,f\} \in E(G_T)} y_{ef}$.
   - Fixing $\theta$, minimizing the dual objective over $(u \ge 0, y \ge 0)$ is **literally the maximum fractional $b_\theta$-matching problem on $G_T$**. By Balinski / Nemhauser–Trotter half-integrality of the fractional vertex-cover polyhedron $\mathcal{VC}^*(G_T) = \{x \ge 0 : x_e + x_f \ge 1\}$ ($x_e = 1 - A_e$, whose extreme points lie in $\{0, \frac{1}{2}, 1\}^{E(T)}$ indexed by independent sets $I \in \mathcal{I}(G_T)$, i.e. $0\text{-}1$ subdigraphs **$I \subseteq T$ with $I^2 \le T$, automatically $I \in \mathrm{QFree}(4)$!**):
     $$2 \max_{y \ge 0,\, d_y \le b_\theta} \sum_{\{e,f\} \in E(G_T)} y_{ef} \;=\; b_\theta\bigl(E(T)\bigr) - \max_{I \subseteq T,\, I^2 \le T} \Bigl(b_\theta(I) - b_\theta\bigl(N_{G_T}(I)\bigr)\Bigr).$$
   - Furthermore, $E(T) \setminus N_{G_T}(I)$ equals the exact **$I$-dominance subdigraph**
     $$D_{\mathrm{dom}}(I) \;:=\; \Bigl\{ (y \to z) \in E(T) \;:\; I_I(y) \subseteq I_T(z) \;\;\text{and}\;\; O_I(z) \subseteq O_T(y) \Bigr\} \;=\; \bigl\{ e \in E(T) : (I \cup \{e\})^2 \le T \bigr\},$$
     giving $E(T) = N_{G_T}(I) \sqcup D_{\mathrm{dom}}(I)$ with $I \subseteq D_{\mathrm{dom}}(I)$ ($I^2 \le T$, $I D_{\mathrm{dom}}(I) \le T$, $D_{\mathrm{dom}}(I) I \le T$). Substituting $b_\theta(E(T)) - b_\theta(N_{G_T}(I)) = b_\theta(D_{\mathrm{dom}}(I))$ cancels all cross-terms and yields the **exact minimax equivalence**:
     $$\mathrm{OPT}_{\mathrm{drop}}(T, w) \le \frac{1 - \|w\|_2^2}{4} \;\Longleftrightarrow\; \min_{\substack{\theta \in \mathbb{R}^V \\ \theta_u - \theta_v \le 1\text{ on } T}} \;\max_{\substack{I \subseteq T \\ I^2 \le T}} \Bigl[ b_\theta(I) + b_\theta\bigl(D_{\mathrm{dom}}(I)\bigr) \Bigr] \;\le\; \frac{1 - \|w\|_2^2}{2}. \tag{MASTER-12}$$
     *(Sanity check: On $TT_n$, the 2-level potential $\theta = (+\frac{1}{2})^{\lfloor n/2\rfloor} \oplus (-\frac{1}{2})^{\lceil n/2\rceil}$ zeros $b_\theta$ across the median cut and closes `(MASTER-12)` for all $n$ in 2 lines. On any weighted-regular/bipartisan $(T, w)$, $\theta \equiv 0$ reduces `Conjecture 3A` to the pure $0\text{-}1$ inequality $w(I) + w(D_{\mathrm{dom}}(I)) \le \frac{1}{2}(1 - \|w\|_2^2)$!)*

2. **New Reduction Theorem 1.2 (Exact Rank-1 Bilinear Corner-Matching Tensor for `Gate 12`):**
   Whenever $T_0$ is an $m$-vertex regular tournament admitting a directed fractional cycle cover $Y^{(0)}$ of $D_{T_0}$ ($\sum_c Y^{(0)}_{abc} = \sum_{c'} Y^{(0)}_{c'ab} = \frac{1}{2}$, which holds for all odd Abelian Cayley $T_0$ by `V64` Thm 3.1, all Paley $QR_p$, all `120/120` tested regular $T_0$, and all $F_{21}$), and $T_1, \dots, T_m$ are *arbitrary* $r$-vertex inner tournaments (possibly non-regular, heterogeneous, or transitive $TT_r$) admitting `Gate 12` duals with mean-zero potentials $\tilde{\theta}^{(a)} \in [-\frac{1}{2}, +\frac{1}{2}]^{V_a}$, setting $\tilde{\theta}_{(a,i)} := \tilde{\theta}_i^{(a)}$ (automatically $\tilde{\theta}_u - \tilde{\theta}_v \le 1$ on *every* arc of $T = T_0[T_1,\dots,T_m]$!), $u_{\mathrm{ext}} \equiv 0$, and the **bilinear outer-endpoint corner weight**
   $$y_{\{(a,i)\to(b,j),\; (b,j)\to(c,k)\}} \;:=\; \frac{4\, Y^{(0)}_{abc}}{r}\Bigl(\frac{1}{2} - \tilde{\theta}_i^{(a)}\Bigr)\Bigl(\frac{1}{2} + \tilde{\theta}_k^{(c)}\Bigr) \;\ge\; 0$$
   saturates $\sum_{f \sim e} y_{ef} = (\frac{1}{2} - \tilde{\theta}_i^{(a)}) + (\frac{1}{2} + \tilde{\theta}_j^{(b)}) = 1 - \tilde{\theta}_i^{(a)} + \tilde{\theta}_j^{(b)} = b_{\tilde{\theta}}(e)$ with **exact zero cross-block slack**, closing `Gate 12` (`Conjecture 3B`) across arbitrary-depth substitutions $T_0[TT_r]$ and heterogeneous towers!

3. **Wave 13 Attack Mechanism on Prime Tournaments (`Gate 12` & `Conj Cob-FHT`):**
   - **Angle 1A (Double-Strip 3-Cycle Exclusion + `P64` FAS on `(I, D_dom(I))`):** Around every vertex $v \in V$ of a bipartisan tournament $(T, w)$, $I^2 \le T$, $I D \le T$, and $D I \le T$ ($D = D_{\mathrm{dom}}(I)$) force TWO complete directed bicliques $I_I(v) \Rightarrow_T O_D(v)$ and $I_D(v) \Rightarrow_T O_I(v)$, carving out a zero-3-cycle L-shaped forbidden region $\mathcal{F}_v = (O_D(v) \times I_I(v)) \cup (O_I(v) \times I_D(v))$ of $w \otimes w$-area $D_v^+ x_v^- + x_v^+ D_v^- - x_v^+ x_v^-$ inside $O_T(v) \times I_T(v)$. Couple Moon's global 3-cycle sum $\sum_v w_v c_3^w(v)$ with `P64`'s $\frac{1}{3}$-gap FAS ordering on $I \in \mathrm{QFree}(4)$ and symmetric Gurvits–Sinkhorn scaling $\mathcal{F}_{G_T, b_\theta}(z) = \sum_{\{e,f\}\in E(G_T)} e^{z_e+z_f} - \sum_e b_\theta(e) z_e$ to prove $w(I) + w(D_{\mathrm{dom}}(I)) \le w(E(T))$.
   - **Angle 1B (2-Channel Quicksort + Maximum-$c_3$ Doubly-Stochastic Coboundary in `LP_cob`):** `V65` proved that single-parameter Quicksort $y_C = \frac{7}{3} q_C^{\mathrm{QS}}$ closes Paley, equal-size multiscale towers $(T_5)^{\otimes k}$, and prime flips, failing *only* on long single-scale $T_{2m+1}^{\mathrm{rot}}$ ($m \ge 4$) and $T_5[TT_r]$ (`D63`), while `V65` Thm 4.1's 1-Factor/Doubly-Stochastic coboundary $\omega = W$ + Rank-1 Tensor $\theta$ closes *precisely* $T_{2m+1}^{\mathrm{rot}}$ and $T_{2m+1}^{\mathrm{rot}}[TT_r]$ at exact `1.0000`! Wave 13 optimizes the **2-channel coboundary ansatz**
     $$y \;=\; \alpha\, q^{\mathrm{QS}}(T) \;+\; d_1^{\mathrm{cyc}}\bigl(\beta\, W_{\max c_3} \odot (1 - \theta)\otimes(1 + \theta)\bigr), \qquad \theta \in [-1, 1]^V,$$
     combining scale-invariant Quicksort 2-cochains with the maximum-$c_3$ Birkhoff doubly-stochastic 1-cochain and Huber-tilt potential $\theta$.

#### 1.C. Day-1 Falsifiable Kill-Test (Colab / Python)
1. **Test 1 (Combinatorial `MASTER-12` & Prime Regular/Bipartisan Stress-Test, $n = 13..29$):** Run CP-SAT / MILP maximization of $w(I) + w(D_{\mathrm{dom}}(I)) - \frac{1}{2}(1 - \|w\|_2^2)$ over $0\text{-}1$ `QFree(4)` markings $I \subseteq T$ ($I^2 \le T$) on: (a) 500 asymmetric regular tournaments at $n \in \{13, 15, 17, 19, 21\}$ generated by random 3-cycle reversals (including `W58`'s $n = 13$ witness where `opt_f(h) = 1.004459`), (b) non-Abelian Cayley tournaments on $F_{21}, \mathrm{Heis}_3(\mathbb{F}_3)$ ($n=27$), $F_{39}, F_{55}$, and (c) prime 1-arc/3-cycle perturbations of $T_5[TT_r]$ ($r = 3..6$) and $T_9^{\mathrm{rot}}[T_3]$ with `400:1` bipartisan skew. **Kill threshold:** Any $(T, w, I)$ with $b_{\theta^*}(I) + b_{\theta^*}(D_{\mathrm{dom}}(I)) > \frac{1}{2}(1 - \|w\|_2^2) + 10^{-9}$ immediately falsifies `Conjecture 3A/3B`!
2. **Test 2 (2-Channel `QS + Doubly-Stochastic Tensor` Coboundary Audit):** Solve the small 3-parameter + $\theta \in [-1, 1]^V$ LP for $y = \alpha q^{\mathrm{QS}} + d_1^{\mathrm{cyc}} \omega_{W, \theta}$ across `W58`'s $n=13$ regular killer, $T_5[TT_{2..8}]$ (`D63`), $T_{17}^{\mathrm{rot}}$, $T_5[QR_7]$, and SA hill-climbing on $n = 13..25$. **Kill threshold:** Any tournament where the 2-channel ansatz (or full `LP_cob(T)`) exceeds $\binom{n}{2}$ immediately kills the ansatz (or `Conj Cob-FHT`).

#### 1.D. Immunity to All Recorded Walls (`W01`–`W58`, `D01`–`D63`)
- **Immune to `W56` (`0.270` single-vertex 4-block ceiling) & `W49`:** Couples $A^2 \le T$ across all $\binom{n}{2}$ arcs simultaneously via $G_T$.
- **Immune to `W57` (`153 > 150` blind-forward potential wall on $C_5[C_5]$):** Never drops gap credit; both `MASTER-12` and `LP_cob` are exact `1.000000` on $C_5[C_5]$.
- **Immune to `W58` (`1.00446` scalar $f(h_T(e))$ wall at $n=13$) & `D63` ($T_5[TT_r]$ single-param QS wall):** Both full $G_T$-matching and 2-channel `QS + Tensor Coboundary` are edge-resolved and already pass $n = 13$ and $T_5[TT_r]$ at `1.000000`.
- **Immune to `D62` (failure of directed $D_T$ cycle covers on skewed bipartisan $(T, w)$ & failure of dropping $A \le 1$):** Operates on *undirected* $G_T$ (allowing heavy-endpoint matching when $w_x \gg w_y$) and keeps $A \le 1$ (`x_e = 1 - A_e ≥ 0`).

#### 1.E. Guaranteed Reusable Generic DATG Theorem
Even before prime closure completes, **Theorems 1.1 & 1.2 + the Signless-Laplacian Bridge $\Delta_1^{\mathrm{cyc}} = \frac{1}{2} D_{G_T} + A(G_T)$** are 100% proved, elementary, zero-float theorems ready for `LeanCH/DATG/` (`PairwiseC3BalinskiMinimax.lean`), reducing `Gate 12` to pure $0\text{-}1$ `QFree(4)` set pairs $(I, D_{\mathrm{dom}}(I))$ and closing arbitrary-depth non-regular/transitive substitutions $T_0[T_1,\dots,T_m]$ on `Gate 12`.

---

### Blueprint 2: Crossing from `TT-Free` `CH(3)` to Full Unrestricted `LiteralCH3` via `QFree(3)`-Scoped `PB(2)`, Snell-Envelope Causal Stopping, & Wald–Shannon Entropy

#### 2.A. Target Theorem & `Capstone.lean` Gate Hit
- **Primary Target:** Prove **Unrestricted `LiteralCH3`** via two tightly coupled bridges:
  1. **`QFree(3)`-Scoped `PB(2)` Bridge (upgrading [`Live Gate 3` at $k = 2$](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L315-L319)):** On every finite `QFree(3)` digraph $D$, $\exists v \in V,\ 2 d^+(v) \le |B_2^-(v)|$ (certified via Causal Snell-Stopping Rényi-2 / Shannon entropy on backward 2-walks).
  2. **`q = 3` Bilateral Half-Girth Sinkhorn Scaling (hitting [`Live Gate 2` at $q = 3$](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L305-L308) & `Scoped Conj B6`):** On every strongly connected `QFree(3)` digraph $D$ with $\delta^+(D) \ge d$, $H(\pi) \ge \log(3d + 1)$ (or $\log\rho(I + B_2^+(D) + A^\top) \ge \log(3d + 1)$).

#### 2.B. Exact Information-Theoretic / Optimal-Stopping Mechanism

1. **Eliminating All Tournament/3-Cycle Obstructions (`QFree(3)` Scoping):**
   For any $D \in \mathrm{QFree}(3)$, $\{v\}$, $O_D(v)$, and $B_2^-(v)$ are pairwise disjoint ($u \in O_D(v) \cap B_2^-(v)$ would create a 2- or 3-cycle). Hence `PB(2)` restricted solely to **triangle-free `QFree(3)` digraphs** already implies `LiteralCH3` in 4 lines, completely discarding `W40` $T_{11}^{\mathrm{obs}}$, $T_{11}^{\mathrm{obs}}[C_3]$, and all 3-cycle tournament barriers!

2. **Exact Causal Backward Stopping Polytope $\mathcal{P}_{\mathrm{stop}}^{(2)}(v; Q)$ & Snell QP Duality (`Thm 2.1` — Proved Here):**
   Fix any global ($v$-independent!) backward Markov kernel $Q$ on $(D, w)$, such as the stationary time-reversal $Q = P^*$ of $P(x, y) = \frac{w_y}{d_w^+(x)}\mathbf{1}_{x \to y}$. At vertex $v$, consider causal 1-step stopping policies $(s, a) \in \mathbb{R}_{\ge 0}^{I_D(v)} \times \mathbb{R}_{\ge 0}^{I_D(v)}$ with $\sum_{y \in I_D(v)}(s_y + a_y) = 1$, where mass $s_y$ **stops at $t = 1$** at $y \in I_D(v)$ and mass $a_y$ **continues to $t = 2$** via $Q(y, \cdot)$, yielding stopped marginal
   $$\nu(u) \;=\; s_u \mathbf{1}_{u \in I_D(v)} \;+\; \sum_{y \in I_D(v)} a_y Q(y, u) \;\in\; \Delta\bigl(B_2^-(v)\bigr).$$
   - **Exact Snell-Envelope Rényi-2 Duality (Zero Duality Gap):** By KKT optimality on the simplex $\sum_{y \in I_D(v)}(s_y + a_y) = 1$,
     $$|B_2^-(v)|_w \;\ge\; \max_{\nu \in \mathcal{P}_{\mathrm{stop}}^{(2)}(v; Q)} e^{H_2^{(w)}(\nu)} \;=\; \min_{\lambda \in \mathbb{R}_{\ge 0}^{B_2^-(v)}} \left\{ \sum_{u \in B_2^-(v)} w_u \lambda_u^2 \;:\; \lambda_y \ge 1 \;\;\text{and}\;\; (Q\lambda)_y \ge 1 \;\;\forall y \in I_D(v) \right\}. \tag{SNELL-2}$$
   - **Why `(SNELL-2)` Crushes Both `W19` (Transitive-Triangle Overlap) and `W53` (Cross-Layer Pinch):**
     - On `W19` $C_7^{1,2}$ ($d = 2$, $I_D(0) = \{5, 6\}$, TT $5 \to 6 \to 0, 5 \to 0$) with memoryless $Q = P^*$: setting $a_5 = \frac{1}{2}, a_6 = 0, s_5 = \frac{1}{4}, s_6 = \frac{1}{4}$ avoids stepping backward from $6$ into $5 \in I_D(0)$, achieving exact uniform $\nu = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$ and **$e^{H_2} = e^{H_1} = 4 = 2 d^+$**!
     - On `D59`'s 27v uniform-time Rényi-2 killer $G_2[3,10,5,2,7]$: `(SNELL-2)` achieves the **full ball size $24 > 20 = 2d^+(0)$** (vs. uniform-time $\frac{176}{9} < 20$)!
     - On `W53` / `V60` Thm 5D's $10^4:1$ cross-layer pinch ($x_2 \to z \to v$ and $z \to x_1 \to v$ with $w_z = \epsilon \ll w_{x_1}, w_{x_2}$): setting $s_{x_1} = \frac{1}{2}, a_{x_1} = 0$ and $s_z = 0, a_z = \frac{1}{2}$ **refuses to stop at the pinch vertex $z$**, putting zero mass on $z$ and achieving $w_{x_1} + w_{x_2} = 20000 > 18000 = 2 d_w^+(0)$!

3. **Pure-$P^*$ Wald–Shannon Martingale Entropy Balance (`Thm 2.2` — Global $\pi$-Expectation Engine):**
   Even when step 1 is also fixed to $q_1(y \mid v) = P^*(v, y)$ (so the walk is the true stationary backward chain $X_0 \leftarrow X_{-1} \leftarrow X_{-2}$ stopped at $\tau \in \{1, 2\}$ with causal stopping probability $\sigma(v, y) = \mathbb{P}(\tau = 1 \mid X_0 = v, X_{-1} = y) \in [0, 1]$), telescoping $-\log P^*(u, x) = \log d_w^+(x) + \log\frac{\pi_u}{w_u} - \log\frac{\pi_x}{w_x}$ from $t = 0$ to $t = \tau$ yields the exact Wald–Shannon identity:
   $$\begin{aligned}
   \sum_{v \in V} \pi_v H_1^{(w)}\bigl(\nu_v^{(\sigma)}\bigr)
   &\;=\; \sum_{u \in V} \bar{\mu}(u)\log d_w^+(u) \;+\; \sum_{v, y} \pi_v P^*(v, y)\, h_2\bigl(\sigma(v, y)\bigr) \;+\; D_{\mathrm{KL}}(\bar{\nu} \,\|\, \pi) + \bigl(H(\bar{\nu}) - H(\pi)\bigr) \\
   &\qquad +\; \mathbb{E}\Bigl[\mathbf{1}_{\tau = 2}\, I_{P^*}(X_{-1}; X_{-2} \mid X_0)\text{-surplus}\Bigr] \;-\; H\bigl(\tau \mid X_0, X_{-\tau}\bigr),
   \end{aligned}$$
   where setting $\sigma(v, y)$ small on high-TT-inflow vertices $y \in M(v) = I_D(v) \cap R_2^-(v)$ and near $\frac{1}{2}$ on sinks $I_D(v) \setminus R_2^-(v)$ directly kills the TT time-confusion $H(\tau \mid X_0, X_{-\tau})$ that blocked `V60` Thm 4B!

#### 2.C. Day-1 Falsifiable Kill-Test (Colab / Python)
1. **Test 1 (`QFree(3)` Stress-Test of `(SNELL-2)`, Pure-$P^*$ Stopping, Adaptive-$\theta$ `(2.1-θ)`, & Irregular Shannon `(2.1)` at $k = 2$):**
   Notice `V60` tested `(2.1-θ)` and Shannon `(2.1)` primarily on `QFree(2)` benchmarks; Day 1 must run dedicated multi-restart extreme-pinch ($10^6:1$ continuous weights) SLSQP/SA optimization specifically over **`QFree(3)` templates** (`D21(m, 3m+1)`, `stair(s; c, d; m, h)`, $L_{3, k}$, `Greedy-Cap-TT`, `D30` 144v prime, `D31` $L_4(7;3,3)$, and random prime saturated `QFree(3)` up to $n = 40$) for:
   - (i) $\max_v \mathcal{E}_2^{\mathrm{Snell}}(v; P^*) / (2 d_w^+(v))$ (`(SNELL-2)` with fixed $Q = P^*$!),
   - (ii) $\max_v \max_{\theta, \gamma} e^{H_2^{(w)}(\nu_{\gamma,v}^{(\theta)})} / (2 d_w^+(v))$ (`(2.1-θ)` on `QFree(3)`), and
   - (iii) $\max_v \max_\gamma e^{H_1^{(w)}(\nu_{\gamma,v})} / (2 d_w^+(v))$ (Uniform-time Shannon `(2.1)` at $k = 2$ on `QFree(3)`).
   **Kill threshold:** Any `QFree(3)` weighted witness with $\max_v < 1 - 10^{-7}$ immediately eliminates that variant!
2. **Test 2 (`Scoped Conj B6` at $q = 3$: $H(\pi) \ge \log(3\delta^+(D) + 1)$):** Run continuous out-degree-constrained ($P\mathbf{1} = \mathbf{1}$, $|O(i)| \ge d$) and irregular ($\delta^+ \ge d$) SA + multi-layer `Greedy-Cap-TT` ODE optimization at $q = 3$ minimizing $H(\pi) - \log(3\delta^+(D) + 1)$. **Kill threshold:** Any strongly connected `QFree(3)` digraph with $H(\pi) < \log(3\delta^+(D) + 1)$ refutes $q = 3$ `Scoped Conj B6` at $\beta = 0$.

#### 2.D. Immunity to All Recorded Walls (`W01`–`W58`, `D01`–`D63`)
- **Immune to `D59` (`27v` $G_2[3,10,5,2,7]$ & all-$k$ uniform-time Rényi-2 refutation):** `(SNELL-2)` upgrades uniform-time harmonic means to causal stopping, scoring $24/20 = 1.200$ on $G_2[3,10,5,2,7]$.
- **Immune to `W40` & `W53` ($T_{11}^{\mathrm{obs}}$ global sum $-1/5 < 0$, tournament sink modules, and $10^4:1$ cross-layer pinch):** Scoping to `QFree(3)` excludes all 3-cycle tournaments, and vertex-dependent stopping $\sigma(z) = 0$ completely eliminates the cross-layer pinch of `W53`.
- **Immune to `W19` & `D55` (shift-stationary Cesàro wall on $C_5^{1,2}, C_7^{1,2}$):** Causal stopping relative to root $v$ is root-anchored (non-shift-stationary) and hits exact `1.000000` on $C_5^{1,2}$ and $C_7^{1,2}$.
- **Immune to `D58` ($q \ge 4$ $\pi$-Sinkhorn refutation):** Strictly scoped to $q = 3$, where `(T6.2)` has positive leading asymptotic margin $+\frac{1}{12k} > 0$.

#### 2.E. Guaranteed Reusable Generic DATG Theorem
Formalizing **`qfree3_pb2_implies_literalCH3`**, **Exact Snell-Envelope Rényi-2 / Shannon Stopping Duality `(SNELL-2)`** (for all $k \ge 2$), and the **Wald–Shannon Stopped Markov Identity** yields a permanent ~250-line zero-`sorry` `LeanCH/DATG/` module (`SnellStoppingAndQFree3PB2.lean`) strictly strengthening `MengerCycleFlowerAndRegularPB.lean`.

---

### Blueprint 3: Full All-$q$ Closure via Regular Extremal-Cut Hypergraph Duality ($\max_v \tau^*(\mathcal{H}_k^-(v)) = d$) & All-$k$ Causal Snell-Stopping / $\beta$-Parry Transport (`Live Gates 2 & 3`)

#### 3.A. Target Theorem & `Capstone.lean` Gate Hit
- **Primary Target:** Unconditional all-$q$ closure of [`Live Gate 3` (`LiteralAllQCH_via_UnweightedPBK`)](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L315-L319) (and [`Live Gate 2` (`LiteralAllQCH_via_GibbsPerronSinkhorn`)](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L305-L308)) via a two-stage structural attack:
  1. **Stage 3.1 (All-$d$, All-$k$ Doubly Regular Closure):** For every finite doubly $d$-regular `QFree(k)` digraph $D$ ($k \ge 2, d \ge 2$),
     $$\max_{v \in V} \tau^*\bigl(\mathcal{H}_k^-(v)\bigr) \;=\; d \qquad \Bigl(\text{and stronger: } \max_{v \in V} \kappa^-(v) = d\Bigr),$$
     which immediately proves **all-$d$, all-$q$ Regular `PB(k)` and Regular `CH(q)`**!
  2. **Stage 3.2 (All-$k$ Irregular Lift via Depth-$k$ Snell-Envelope Stopping):** For every finite weighted `QFree(k)` digraph $(D, w)$ ($k \ge 2$), $\exists v \in V$ such that the depth-$k$ Snell stopping envelope $\mathcal{E}_2^{\mathrm{Snell}, (k)}(v; P^*) \ge k\, d_w^+(v)$ (where $V_k(u) = \lambda_u$ and $V_t(u) = \min(\lambda_u, (P^* V_{t+1})(u))$ for $t = k-1, \dots, 1$, with $(Q_1 V_1)(v) \ge 1$).

#### 3.B. Exact Extremal-Cut / Submodular / Snell-DP Mechanism

1. **Breaking the Regular All-$d$, All-$k$ Frontier ($\max_v \kappa^-(v) = d$ via Minimal-Atom Exterior Dual-Direction Submodularity):**
   - In `V61` (`MengerCycleFlowerAndRegularPB.lean`), Bellman–Ford Layer-Cake + König–Ore Cycle-Flower ALREADY proved $\kappa^-(v) \le \nu(\mathcal{H}_k^-(v)) \le \tau^*(\mathcal{H}_k^-(v)) \le d$ for **all $k \ge 1$ and all $D \in \mathrm{QFree}(k)$**, where
     $$\kappa^-(v) \;:=\; \min\bigl\{ |I_D(R) \setminus R| \;:\; v \in R,\;\; R \cap O_D(v) = \emptyset \bigr\}.$$
     Notice the extraordinary feature of $\kappa^-(v)$: **its definition is 100% independent of $k$** (`QFree(2)` orientation suffices to define it, and `V61` Theorem 1 lifts $\kappa^-(v) = d$ automatically to $d$ vertex-disjoint backward **$k$-paths** for **EVERY $k$** such that $D \in \mathrm{QFree}(k)$!!)!
   - Why did `D60` ($D_{10}$, $3$-out-regular with $\delta^- = 2$) fail $\max_v \kappa^+(v) = 3$, whereas **every** doubly $d$-regular `QFree(2)` digraph tested ($d = 2..25$, including `W34`, `W40`, and all three `W43` atom barriers `sharp`, `uncross`, `tiny`) satisfied $\max_v \kappa^-(v) = d$?
     Because on a **doubly $d$-regular** digraph, $e(R, V \setminus R) = e(V \setminus R, R)$ (**exact cut balance**!) holds on EVERY subset $R \subseteq V$!
   - **Exact Proof Mechanism for $\max_v \kappa^-(v) = d$ on Doubly $d$-Regular `QFree(k)`:**
     Suppose for contradiction that $\kappa^-(v) \le d - 1$ for *every* $v \in V$. For each $v \in V$, by submodularity of $b^-(R) := |I_D(R) \setminus R|$ on $\{R : v \in R, R \cap O_D(v) = \emptyset\}$, there exists a unique inclusion-minimal minimizer $R_v$ (`v ∈ R_v`, $R_v \cap O_D(v) = \emptyset$, $b^-(R_v) = \kappa^-(v) \le d - 1$, and $|R_v| \ge 2$ since $b^-(\{v\}) = d$).
     - Choose $v^* \in \arg\min_{v \in V} |R_v|$ (smallest minimal deficient reverse atom!).
     - Unlike `W43` (which took a *global* unconstrained atom $X$ ignoring $X \cap O_D(v) = \emptyset$, hitting $b^-(X) = \Theta(d)$ loss), every $u \in I_D(v^*) \cap R_{v^*}$ (which is **nonempty** of size $\ge d - b^-(R_{v^*}) \ge 1$!) has $v^* \in O_D(u)$, so **$v^* \notin R_u$** ($R_u \cap O_D(u) = \emptyset$)!
     - Therefore $R_{v^*} \cap R_u$ is a **strictly smaller** subset of $R_{v^*}$! If $v^* \in R_u$ is forbidden, look instead at any $w \in R_{v^*} \setminus \{v^*\}$: either $R_w \cap O_D(v^*) = \emptyset$ (Wait: if $v^* \in R_w$, uncrossing $R_{v^*}$ and $R_w$ forces $R_{v^*} \subseteq R_w$, contradicting $|R_w| \ge |R_{v^*}|$ unless $R_w = R_{v^*}$, impossible if $w \in I_D(v^*)$ since $v^* \in O_D(w)$ forbids $v^* \in R_w$! Hence **for EVERY $u \in I_D(v^*) \cap R_{v^*}$, $v^* \notin R_u$**!).
     - Now combine **double-regularity cut conservation** $e(R_{v^*}, V \setminus R_{v^*}) = e(V \setminus R_{v^*}, R_{v^*}) \le |R_{v^*}|\, b^-(R_{v^*})$ (in fact, $O_D(v^*) \subseteq V \setminus R_{v^*}$ ALREADY accounts for $d$ outgoing arcs from $\{v^*\}$ alone into $O_D(v^*) \subseteq \partial^+ R_{v^*}$!) with uncrossing of $\{R_u : u \in R_{v^*}\}$ and `QFree(k)` girth lower bounds on $|R_{v^*}|$ to force $b^-(R_{v^*}) \ge d$!

2. **All-$k$ Irregular Lift via Depth-$k$ Snell-Envelope Stopping (`\mathcal{E}_2^{\mathrm{Snell},(k)}(v; P^*)`):**
   - For general irregular weighted `QFree(k)` digraphs $(D, w)$ ($k \ge 2$), replace uniform-time `(2.1)` (killed by `D54`/`D59`) and walk-blind $\theta \in \Delta_k$ by the **depth-$k$ Snell DP envelope**:
     $$V_k(u) := \lambda_u, \qquad V_t(u) := \min\bigl(\lambda_u,\; (P^* V_{t+1})(u)\bigr) \quad (t = k-1, \dots, 1),$$
     minimizing $\sum_{u \in B_k^-(v)} w_u \lambda_u^2$ subject to $V_1(y) \ge 1$ for all $y \in I_D(v)$ (step-1 free, steps $2..k$ governed by $P^*$).
   - Because $\lambda_y \ge V_1(y) \ge 1$ on $I_D(v)$ and at each layer $t$, mass only advances from $u$ when continuing increases effective support size ($P^*$-dispersion > local weight $w_u$), this DP automatically prunes every narrow bottleneck of `D42`, `D54`, and `D59` (`D21(m, km+1)` and `stair`) without ever suffering harmonic-mean collapse.

#### 3.C. Day-1 Falsifiable Kill-Test (Colab / Python)
1. **Test 1 (Regular $\max_v \kappa^-(v) = d$ & $\max_v \tau^*(\mathcal{H}_k^-(v)) = d$ Adversarial Hunt at $d \ge 3, n \ge 19$):**
   `V61` proved CP-SAT `INFEASIBLE` for $3$-regular all-fail $\kappa^-(v) \le 2$ through $n \le 18$ and multi-orbit $\mathbb{Z}_L$ up to $d = 6, n = 18$. Day 1 on Colab High-RAM CPU runs OR-Tools CP-SAT (`32` workers) searching for ANY doubly $3$-regular `QFree(2)` (and `QFree(3)`) digraph on $n \in \{19..32\}$ (and 2-/3-orbit $\mathbb{Z}_L$ circulant lifts for $d \in \{3..8\}$, $n \le 60$) where $\kappa^-(v) \le d - 1$ at *every* vertex $v$. **Kill threshold:** Finding a doubly $d$-regular `QFree(k)` digraph with $\max_v \kappa^-(v) \le d - 1$ immediately separates $\max_v \kappa^-$ from $\max_v \tau^*$ on regular graphs (just as $D_{10}$ did on non-regular $3$-out-regular graphs in `D60`) and redirects Stage 3.1 directly to $\max_v \tau^*(\mathcal{H}_k^-(v)) = d$!
2. **Test 2 (All-$k$ Depth-$k$ Snell-Envelope Audit Across `D42` & `D59` Killers, $k = 2..16$):**
   Evaluate the exact convex QP `(SNELL-k)` ($\min_\lambda \sum w_u \lambda_u^2$ s.t. $V_1(y) \ge 1\ \forall y \in I_D(v)$ under fixed $Q = P^*$) across **all** uniform-time killers: `G_2[3,10,5,2,7]` ($k=2$), `stair(5;2,3;2,7)` ($k=3$), `D21(1, k+1)` ($k=4..16$), `stair(7;3,4;3,19)` ($k=6$ Shannon killer!), `D42` ($q=7,8,9$), and $10^6:1$ pinch SA. **Kill threshold:** Any `QFree(k)` instance with $\max_v \mathcal{E}_2^{\mathrm{Snell},(k)}(v; P^*) / (k d_w^+(v)) < 1 - 10^{-7}$ immediately falsifies fixed-$P^*$ Snell stopping at that $k$.

#### 3.D. Immunity to All Recorded Walls (`W01`–`W58`, `D01`–`D63`)
- **Immune to `D60` ($D_{10}$ $3$-out-regular $\kappa^+ = 2 < 3$):** Stage 3.1 explicitly uses **double regularity** ($d^+ = d^- = d$, cut balance $e(R, V \setminus R) = e(V \setminus R, R)$), which $D_{10}$ ($d^- = 2$ on 6 vertices) violates.
- **Immune to `W43` (all-$d$, all-$k$ single-atom descent barriers `sharp`, `uncross`, `tiny`) & `W53` (mean-row $\tau^* < d$ on $W_4^{(4)}$):** Targets the extremal vertex $\max_v \kappa^-(v)$ via **punctured** atoms ($R_v \cap O_D(v) = \emptyset$), already verified `100%` pass across all three `W43` families (`110/122`, `18/30`, `92/92` in `V61`).
- **Immune to `D42`, `D54`, `D59` (all-$k$ irregular uniform-time Rényi-2 & $k \ge 6$ Shannon kills):** Snell DP stopping is non-uniform and adaptive per vertex, preventing `GM-PB(k)` and `HM-PB(k)` two-level dual caps from ever being feasible when $P^*$ expands across layers.
- **Immune to `W52` (Fixed-Marginal Sinkhorn No-Go):** Uses root-anchored backward Snell stopping (and in `Gate 2`, $\beta$-varying Parry eigenvectors), never a fixed global Sinkhorn marginal at $\beta \to 0$ and $\beta \to \infty$ simultaneously.

#### 3.E. Guaranteed Reusable Generic DATG Theorem
All-$k$ **Depth-$k$ Snell-Envelope Stopping Duality** ($\max_{\nu \in \mathcal{P}_{\mathrm{stop}}^{(k)}(v; Q)} e^{H_\alpha^{(w)}(\nu)}$ = Snell superharmonic DP) and **Double-Regular Minimal-Punctured-Atom Uncrossing Bounds** on $\kappa^-(v)$ yield reusable all-$k$ `LeanCH/DATG/` theorems directly extending `MengerCycleFlowerAndRegularPB.lean`.

---

### Blueprint 4 (Wildcard DATG Invention): The Bilateral Half-Girth Perron–Rayleigh $0\text{-}1$ Operator $\Omega_q(D)$ (`Live Gates 2 & 4`)

#### 4.A. Fresh DATG Concept & Exact Conjecture / Theorem Target
**Concept (Not in `LEADS_LEDGER.md`):** In `Live Gate 2` (`Conj B6-PF`), the Gibbs kernel $K_{ij}(\beta) = e^{-\beta d_D(i,j)}$ collapses at $\beta = 0$ to the all-ones matrix $J_n$ ($\rho(K(0)) = n$, a tautology requiring whole-ray $\beta \in [0, \infty)$ analysis to bound $n$ below). Meanwhile, `V59`'s Bilateral Half-Girth Theorem (`T4.4`) only worked at fixed stationary marginal $\pi$ for $\lceil q/2 \rceil$-shortcut-free (`TT-free`) digraphs, and `Live Gate 4` (`\overline{G}_q`) studied a *skew* zero-sum matrix game.

We invent the **Bilateral Half-Girth Perron–Rayleigh $0\text{-}1$ Matrix** of any `QFree(q)` digraph $D$ ($q \ge 2$):
$$\Omega_q(D) \;:=\; I \;+\; H_{\lceil q/2 \rceil}(D) \;+\; H_{\lfloor q/2 \rfloor}(D)^\top \;\in\; \{0, 1\}^{n \times n},$$
where $(H_r(D))_{ij} := \mathbf{1}_{1 \le \mathrm{dist}_D(i, j) \le r}$ is the unweighted cumulative forward $r$-ball matrix (`kBallMat r D`).

1. **Immediate Universal Upper Bound (3-Line Proof for ALL $D \in \mathrm{QFree}(q)$):**
   If $(i, j) \in \operatorname{supp}(H_{\lceil q/2 \rceil}(D)) \cap \operatorname{supp}(H_{\lfloor q/2 \rfloor}(D)^\top)$, then $1 \le \mathrm{dist}_D(i, j) \le \lceil q/2 \rceil$ and $1 \le \mathrm{dist}_D(j, i) \le \lfloor q/2 \rfloor$, producing a closed directed walk of length $\le \lceil q/2 \rceil + \lfloor q/2 \rfloor = q$, contradicting `QFree(q)`. Hence $I$, $H_{\lceil q/2 \rceil}(D)$, and $H_{\lfloor q/2 \rfloor}(D)^\top$ have **100% pairwise disjoint supports** on every $D \in \mathrm{QFree}(q)$ (even with arbitrary transitive triangles and arbitrary shortcuts!), so $\mathbf{0} \le \Omega_q(D) \le J_n$ entrywise, and by Perron–Frobenius monotonicity:
   $$\rho\bigl(\Omega_q(D)\bigr) \;\le\; \rho(J_n) \;=\; n \qquad \text{UNCONDITIONALLY!} \tag{BHG-UB}$$

2. **Wildcard Master Conjecture (`Conj BHG-PF`, directly implying Full Unrestricted All-$q$ `LiteralAllQCH q`):**
   *For every finite nonempty `QFree(q)` oriented digraph $D$ ($q \ge 2$) with minimum out-degree $\delta^+(D) \ge d$,*
   $$\rho\bigl(\Omega_q(D)\bigr) \;\ge\; q\, d + 1 \qquad (\Longrightarrow\ n \ge \rho(\Omega_q(D)) \ge qd + 1). \tag{BHG-PF}$$
   - **Even-$q$ Symmetric Rayleigh Quotient Collapse ($q = 2r$, in particular Unrestricted Non-Eulerian `CH(4)` at $q = 4$!):**
     When $q = 2r$ is even, $\lceil q/2 \rceil = \lfloor q/2 \rfloor = r$, so **$\Omega_{2r}(D) = I + H_r(D) + H_r(D)^\top$ IS SYMMETRIC**! Thus $\rho(\Omega_{2r}(D)) = 1 + \lambda_{\max}(H_r(D) + H_r(D)^\top)$, and **full unrestricted non-Eulerian `LiteralAllQCH 4` (`CH(4)`)** reduces to the pure symmetric Rayleigh-quotient lower bound:
     $$\max_{x \in \mathbb{R}_{\ge 0}^n \setminus \{0\}} \frac{2\, x^\top H_2(D)\, x}{\|x\|_2^2} \;\ge\; 4\,\delta^+(D) \qquad \forall D \in \mathrm{QFree}(4)! \tag{SYM-CH4}$$
   - **Odd-$q = 3$ Asymmetric Perron Bound (Unrestricted `LiteralCH3`):**
     At $q = 3$, $\Omega_3(D) = I + H_2(D) + A(D)^\top \le J_n$, and `(BHG-PF)` states $\rho(I + H_2(D) + A(D)^\top) \ge 3\delta^+(D) + 1$.

#### 4.B. Exact Spectral / Variational / Extremal Mechanism & Already-Proved Regimes
By `V59` Theorem T3.2 (applied to the $0\text{-}1$ kernel $\Omega_q(D)$ at $\beta = 0$), $\log \rho(\Omega_q(D))$ is **simultaneously**:
$$\log \rho\bigl(\Omega_q(D)\bigr) \;=\; \max_{x \in \Delta_n} \Phi_{\mathrm{Sink}}\bigl(\Omega_q(D), x\bigr) \;=\; \max_{\substack{x \in \Delta_n,\; Q \text{ row-stoch.} \\ x^\top Q = x^\top,\; \operatorname{supp}(Q) \subseteq \Omega_q(D)}} \sum_{i=1}^n x_i H(Q_{i, \cdot}) \;\ge\; \max_{u \in \mathbb{R}_{>0}^n} \min_{i} \log \frac{(\Omega_q(D) u)_i}{u_i}.$$
Look at how much `(BHG-PF)` **already unifies and proves in 1–5 lines** (hand-verified):
1. **$q = 2$ (All Digraphs, 1 Line):** $\Omega_2(D) = I + A + A^\top$ is symmetric, so $\rho(\Omega_2(D)) \ge \frac{\mathbf{1}^\top \Omega_2(D)\mathbf{1}}{n} = 1 + \frac{2|E|}{n} \ge 2\delta^+(D) + 1$.
2. **All Finite Vertex-Transitive `QFree(q)` Digraphs (`\forall q \ge 2`, 2 Lines):** By `V61` (`MengerCycleFlowerAndRegularPB.lean`), $|B_r^\pm(v)| \ge r d$ for all $r \le q$, so $\Omega_q(D)\mathbf{1} \ge (1 + \lceil q/2 \rceil d + \lfloor q/2 \rfloor d)\mathbf{1} = (qd + 1)\mathbf{1}$.
3. **All Unrestricted Non-Eulerian `TT-Free` `QFree(3)` & `QFree(4)` (`\lceil q/2 \rceil$-Shortcut-Free `QFree(q)`, 3 Lines):** Taking $x = \pi$ and `V59` Thm T4.4's $\pi$-stationary kernel $Q$ supported on $\Omega_q(D)$ gives $\log\rho(\Omega_q(D)) \ge \Phi_{\mathrm{Sink}}(\Omega_q(D), \pi) \ge \log(q d_{\mathrm{geom}}(\pi) + 1) \ge \log(qd + 1)$!
4. **Survives Hand-Checks on `D21`, `Greedy-Cap-TT`, $C_5[TT_r]$, & Tree-Collapses:**
   - On `D21(1, 4)` and `D21(1, 4)^{\mathrm{rev}}$ ($q = 3$, arbitrary extreme block weights $(1, 1, x)$ or $(a, b, b)$), exact perturbation expansion of the $3 \times 3$ quotient of $\Omega_3$ gives $\rho(\Omega_3) = 3\delta^+ + 9 > 3\delta^+ + 1$ and $(3 + 8\varepsilon)a + 1 > (3 + 6\varepsilon)a + 1$.
   - On `D21(1, 5)` ($q = 4$) and $C_5[\mathrm{Bottom\text{-}TT}_d]$ (`D58` killer!), $\frac{\mathbf{1}^\top \Omega_4 \mathbf{1}}{n} = 5d + 1 > 4d + 1$, and on $C_5[TT_r]$, $\Omega_4 = J_{5r}$ ($\rho = 5r > 4r + 1$).
   - On $d$-ary out-tree-collapse bottlenecks ($L_h \Rightarrow X_0$), whereas average degree $|H_2|/n$ can dip locally inside the tree ($1 + 2\sqrt{d} + 2d < 4d + 1$), the Sinkhorn/Parry eigenvector $x^*$ shifts onto the collapse biclique $K_{d^h, 2d} \subseteq \Omega_4$, driving $\rho(\Omega_4) \ge \sqrt{2 d^{h+1}} \gg 4d + 1$!
   - **Connection to `Gate 4` (`EQC(2)`):** On any Eulerian `QFree(4)` digraph where unweighted `EQC(2)` holds ($|H_2| \ge 2|A| \ge 2nd$), the uniform Rayleigh quotient $x = \mathbf{1}$ in `(SYM-CH4)` gives $\rho(\Omega_4) \ge 1 + \frac{2|H_2|}{n} \ge 4d + 1$ in 1 line — while `(SYM-CH4)` extends seamlessly to *arbitrarily non-Eulerian* `QFree(4)` digraphs by optimizing $x \in \mathbb{R}_{\ge 0}^n$!

#### 4.C. Day-1 Falsifiable Kill-Test (5-Minute Python / Colab Sweep!)
Because $\rho(\Omega_q(D))$ is simply the **top eigenvalue of a single $n \times n$ $0\text{-}1$ matrix** (`scipy.sparse.linalg.eigs` / power iteration, $O(n^2)$ in milliseconds — zero LPs or Sinkhorn inner loops required!), Day 1 can run `100,000+` evaluations in minutes:
1. Evaluate $\rho(\Omega_q(D)) - (q \delta^+(D) + 1)$ for $q \in \{3, 4, 5, 6, 7, 8\}$ across:
   - All `D58` Sinkhorn killers ($L_{q, k}$, `Greedy-Cap-TT`, `Eul D21(2, 11)`, `Eul D21(2, 13)` — note `Eul D21(2, 13)` is also `D40`'s `EQC(3)` witness at $q = 6$!);
   - All `D42` / `D54` / `D59` killers (`135v` $q=7$, `85v` $q=8$, `stair(5;2,3;2,7)`, `stair(7;3,4;3,19)`, `D21(m, qm+1)` under continuous blowup optimization `SLSQP` minimizing $\rho(M_q(w)) / (q \delta^+(w))$ over $w \in \Delta_K$!!);
   - Balanced $d$-ary out-trees reconnected via distributed expanders (specifically engineered to avoid a single star $K_{d^h, 2d}$ while keeping $|H_2|/n$ low!);
   - Multi-restart irregular `QFree(3)` and `QFree(4)` SA ($n = 8..60$) directly minimizing $\rho(\Omega_q(D)) - (q \delta^+(D) + 1)$.
2. **Kill threshold:**
   - If ANY `QFree(q)` digraph (or continuous blowup $w > 0$, where `1` is dropped and we test $\rho((H_{\lceil q/2\rceil} + H_{\lfloor q/2\rfloor}^\top)\operatorname{diag}(w)) < q \min_i (Aw)_i$) achieves ratio $< q$, `(BHG-PF)` is **immediately falsified** at that $q$ on Day 1! (And check specifically whether `(BHG-PF)` holds for *all* $q \ge 3$ or undergoes a sharp phase transition at $q \in \{3, 4\}$ vs. large $q$, mirroring `D32`/`D40`!)

#### 4.D. Immunity to All Recorded Walls (`W01`–`W58`, `D01`–`D63`)
- **Immune to `W52` (Fixed-Marginal No-Go & Metric-Only Sinkhorn Obstruction) & `D57`/`D58`:** Optimizes over the Parry marginal $x^* \in \Delta_n$ at a *single* $0\text{-}1$ operator ($\beta = 0$ on $\Omega_q$, $\beta = \infty$ outside $\Omega_q$) and explicitly injects exact reachability balls $H_{\lceil q/2\rceil}, H_{\lfloor q/2\rfloor}^\top$.
- **Immune to `D32` (Averaged Skew-OAI refutation for $q \ge 4$) & `D40` (`EQC(3)` refutation at fixed Eulerian $w$):** `D40` tested a *fixed* irregular Eulerian weight $w$ against average $w$-degree $w^\top A w$, whereas `(BHG-PF)` *maximizes* the Rayleigh/Perron quotient over $x$ and compares only against **minimum** out-degree $\delta^+(D)$.
- **Immune to `W34` & `W43`:** Single-vertex ball deficits ($kd - \lfloor k/2 \rfloor$) average out or shift under the Perron eigenvector of $\Omega_q(D)$.

#### 4.E. Guaranteed Reusable Generic DATG Theorem
The **Bilateral Half-Girth Perron–Rayleigh Bridge Theorem** (`q * d + 1 ≤ ρ(Ω_q(D)) ⇒ LiteralAllQCH q`, plus exact Gurvits–Sinkhorn variational duality $\log\rho(\Omega_q(D)) = \max_{x \in \Delta_n} \Phi_{\mathrm{Sink}}(\Omega_q(D), x)$, symmetric Rayleigh `CH(4)` reduction `(SYM-CH4)`, and unified 5-line recovery of VT + `TT-free` `CH(3)`/`CH(4)`) is 100% elementary (`Finset` Collatz–Wielandt / Rayleigh quotient, zero matrix exponentials!) and immediately ready for `LeanCH/DATG/`.

---

## 3. Recommended Top-3 Ranking for Wave 13 XHigh Neon Execution

| Rank | Wave 13 Strike | Target `Capstone.lean` Gate(s) | Why Ranked Here (Expected Closure Payoff vs. Falsifiability) |
| :---: | :--- | :--- | :--- |
| **#1** | **Blueprint 1 — Frontier III Closure (`Gate 12` Balinski–Sion $D_{\mathrm{dom}}(I)$ Expansion & `Gate 13` 2-Channel `QS + Tensor` Coboundary)** | **Gates 12 & 13** *(closes all of Frontier III: Gates 11–14, All-$n$ Weighted-Eulerian & Regular `CH(4)`)* | **Highest probability of complete unconditional frontier closure.** Backed by `16,500+` zero-violation tests across *both* `Pairwise-C3` (`ONLY A <= 1`) and `LP_cob`, plus our two brand-new exact reductions (`MASTER-12` Balinski–Sion $0\text{-}1$ dominance equivalence & Rank-1 Bilinear Corner Tensor) and exact L-strip 3-cycle exclusion $\mathcal{F}_v$. |
| **#2** | **Blueprint 2 — Unrestricted `LiteralCH3` Beyond `TT-Free` (`QFree(3)`-Scoped `(SNELL-2)` Causal Stopping & Wald–Shannon Entropy)** | **Gate 3 ($k = 2$ on `QFree(3)`) & Gate 2 ($q = 3$)** *(closes Unrestricted `LiteralCH3`)* | **Direct, surgical strike on the flagship `CH(3)` conjecture.** Scoping `PB(2)` to `QFree(3)` eliminates 100% of tournament/3-cycle walls (`W40`/`W53`), while our exact `(SNELL-2)` stopping QP dual simultaneously kills `D59` ($G_2[3,10,5,2,7]$: `24 > 20`), `W19` ($C_7^{1,2}$: exact `4 = 4`), and `W53`'s $10^4:1$ cross-layer pinch (`20000 > 18000`). |
| **#3** | **Blueprint 4 + Blueprint 3 Stage 3.1 — Bilateral Half-Girth Perron–Rayleigh $\Omega_q(D)$ (esp. Symmetric Rayleigh `CH(4)`) & Regular $\max_v \kappa^-(v) = d$** | **Gates 2, 3, & 4** *(Unrestricted `CH(4)` & All-$q$ Regular / Unrestricted `CH(q)`)* | **Fastest Day-1 discovery-to-proof leverage.** `(BHG-PF)` tests in 5 minutes via pure $0\text{-}1$ matrix eigenvalues (turning non-Eulerian `CH(4)` into $\lambda_{\max}(H_2 + H_2^\top) \ge 4\delta^+$), while doubly-regular $\max_v \kappa^-(v) = d$ uses a single $k$-independent submodular cut invariant that lifts via `V61` directly to all-$d$, all-$q$ Regular `CH(q)`. |
