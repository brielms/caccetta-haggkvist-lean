# Cycle 3 Carbon Strategist B Blueprint: `UNIF-TWIN-q` / `Conj BHG-TWIN` All-$q$ Kill-or-Prove Engine & Unrestricted `LiteralCH3` Closure (`(BIP-ESC-2)`, $q=3,\beta=0$ $H(\pi)$, `SVB-3`, & Cyclic `PE`)

> **Role:** Cycle 3 Carbon Strategist B (`Gemini Carbon (High)`)  
> **Date:** 2026-12-25 (Post-Wave 14 `V72`–`V77` Audit; Pre-Wave 15 Dispatch)  
> **Anchors:** [LEADS_LEDGER.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) (`V75`–`V77`, `W64`), [wave14_s4_bhg_twin_operator_allq/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s4_bhg_twin_operator_allq/report.md), [wave14_s5_ch3_bipesc2_shannon_hpi/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s5_ch3_bipesc2_shannon_hpi/report.md), [wave14_s6_ch3_single_vertex_pe_ssg/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s6_ch3_single_vertex_pe_ssg/report.md), [Capstone.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean) (`§5.29` Live Gates 1–15).  
> **Standalone Zero-Float Verifier:** [verify_cycle3_carbon_b.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_uniftwin_and_ch3/verify_cycle3_carbon_b.py) — deterministic, zero external I/O, `np.seterr(all="raise")`, verified via `python -u -B -W error` (**`EXIT=0`, `0` warnings, `16s` runtime**).

---

## 0. Executive Synthesis & Live Cycle 3 Discoveries

Before designing Wave 15 (`W15-B1`, `W15-B2`, `W15-B3`), we subjected Wave 14 Slots 4–6 (`V75`–`V77`) to live algebraic and exact-rational (`Fraction`) stress-testing in [verify_cycle3_carbon_b.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_uniftwin_and_ch3/verify_cycle3_carbon_b.py). That live audit yielded **two new unconditional Lean-ready closure theorems** and **three exact zero-float `Fraction` falsifications of tempting Wave 15 dead-ends** — preventing multi-slot Zeno traps before Wave 15 launches:

| # | Live Cycle 3 Result | Domain | Exact Certified Verdict | Strategic Impact on Wave 15 |
| :--- | :--- | :--- | :--- | :--- |
| **C3-B1.1** | **Unconditional All-$d$ Arbitrary-Cyclic-$Z_j$ Regular-Hub `UNIF-TWIN-4` Theorem** + **`57v` Bare-$\Omega_4$ Killer $D_{57}$** | Mandate B1 (`V75` Thm 5) | **`[PROVED — ALL d >= 5]`** (`2709/2337 = 1.1592 > 1` on $D_{57}$, while bare $\Omega_4$ dies at `2333/2337 < 1` — `7x` smaller than `D66`!) | Eliminates **both** `V75` Thm 5(2)'s acyclic-$Z_j$ hypothesis **and** Thm 5(3)'s $d \le \lfloor(9r_j+1)/2\rfloor$ ceiling via hub-internal twin cancellation $T_{\mathrm{new}}(C_j \times C_j) = d^2 - d - 2\sum_{w \in C_j} h_j(w)$! |
| **C3-B1.2** | **Universal Row Cauchy–Schwarz Multiplicity Wall on $M_{\mathrm{all}} = \gamma(A^2 + (A^2)^\top) + \alpha AA^\top + \beta A^\top A$** | Mandate B1 (Tactic Wall) | **`[REFUTED TACTIC — 43/45 < 1]`** on $C_9^{1,2}$ for **ALL** $(\gamma, \alpha, \beta) \in \mathbb{R}_{>0} \times \mathbb{R}_{\ge 0}^2$ | Blocks relaxing binary $2|H_2(D)|$ to $A^2$ second moments; proves any all-$d$ `UNIF-TWIN-4` proof must keep $2|H_2(D)|$ exact ($0\text{-}1$) or use `MASTER-DNN` ($\mathcal{PSD} + \mathcal{NN}$) on `CIRC-UNIF-q`. |
| **C3-B2.1** | **All-Girth Zero-Float Refutation of Fixed-$\theta = \frac{1}{2}$ `(BIP-ESC-2)` (`QFree(q)`, $\forall q \ge 2$, Weighted & Unweighted!)** | Mandate B2 (`V76` Day-1 Question) | **`[DISPROVED — 9135/9152 < 1]`** on `6v` `QFree(2)` `TwoEar(3,4)`, `12v` girth-6 `QFree(5)` $\mathbb{Z}_2$-cover, `1,154v` **unweighted** `QFree(3)`/`QFree(5)` blowup, & all-$q$ $\mathbb{Z}_m$-covers! | **Directly settles Mandate B2's fixed-$\theta = 1/2$ question in the negative!** Meanwhile, **Full Adaptive-$\theta$ `(BIP-ESC-2)`** ($\ge \frac{2000}{1509} \approx 1.3254$) and **Shannon `(2.1)`** ($1.1501$) survive completely unscathed! |
| **C3-B2.2** | **6-Line Submodular In-Atom Upgrade of `V76` Thm 2 ($\kappa(D) \ge d - 1$ Regular `QFree(3)` Rényi-$\infty$ Closure)** | Mandate B2 (`V76` Thm 1+2) | **`[PROVED — LEAN-READY]`** ($\forall d \ge 2$, arbitrary cyclic $I_D$ & dense TTs!) | Combines `(BHI)` with Hamidoune in-atom submodularity to close `HallPred` & `(BIP-ESC-2)` at Rényi-$\infty$ on all $(d-1)$-strongly-connected $d$-regular `QFree(3)` digraphs. |
| **C3-B3.1** | **Weighted $C_6$ 8-Potential Canonical Ramp Survival vs. Exact `Fraction` $C_7$ 11-Ramp Refutation (`D46` Boundary)** | Mandate B3 (`V77` §5 Proposal) | **`C_6`: `0` viols (`-1.10e-5 <= 0`); `C_7`: `[REFUTED TACTIC — +179,143,317,486 > 0]`** across all 11 single-drop ramps (`s = 11/2`) | Kills `W14-S6` §5's naive proposal to push finite single-drop ramps to $C_L$ ($L \ge 7$) at the exact `D46` $P_6$ height-6 boundary, while confirming non-monotone `Conj Slot7-C1` passes (`+2.08e9 >= 0`)! |

---

## Mandate B1 (`#1` Project Target) — `UNIF-TWIN-q` & `Conj BHG-TWIN` Kill-or-Prove Blueprint

Recall the Twin-Completed Bilateral Half-Girth $0\text{-}1$ Operator (`V75`):
$$\Omega_q^{\mathrm{twin}}(D) \;:=\; \mathbf{1}\Bigl[\, I \;+\; H_{\lceil q/2 \rceil}(D) \;+\; H_{\lfloor q/2 \rfloor}(D)^\top \;+\; A(D)A(D)^\top \;+\; A(D)^\top A(D) \;>\; 0 \,\Bigr] \;\in\; \{0, 1\}^{n \times n},$$
its one-sided variant $\Omega_q^+(D) := \mathbf{1}[I + H_{\lceil q/2 \rceil} + H_{\lfloor q/2 \rfloor}^\top + AA^\top > 0]$, spectral **`Conj BHG-TWIN`** ($\rho(\Omega_q^{\mathrm{twin}}(D)) \ge q\delta^+(D) + 1$), and zero-spectral 2-line pair-counting **`UNIF-TWIN-q`** ($\mathbf{1}^\top \Omega_q^{\mathrm{twin}}(D)\mathbf{1} \ge (q\delta^+(D) + 1)n$), which by `V75` Theorem 1(e) is strictly equivalent (`iff`) to continuous **`CIRC-UNIF-q`**:
$$\forall H \in \mathrm{QFree}(q)\;(\delta^+(H) \ge 1),\;\; \forall w \in \Delta_m:\qquad w^\top \Omega_q^{\mathrm{twin}}(H)\, w \;\ge\; \min_{i \in [m]}\bigl(w_i + q\,(A(H) w)_i\bigr), \tag{CIRC-UNIF-q}$$
or equivalently — removing the non-smooth $\min_i$ kink via $\tilde{w} := w / \tau$ — the **Linear-Constrained Non-Convex Boundary QP**:
$$\inf_{\substack{\tilde{w} \in \mathbb{R}_{\ge 0}^m \\ (I + q A(H))\tilde{w} \ge \mathbf{1}_m}} \frac{\tilde{w}^\top \Omega_q^{\mathrm{twin}}(H)\,\tilde{w}}{\mathbf{1}_m^\top \tilde{w}} \;\ge\; 1. \tag{QP-UNIF-q}$$

### 1.1 Part 1 — Ruthless Skepticism: Why Six Engineered Adversarial Traps Failed, and Where the Sole Surviving Kill-Window Lives

Before trusting `UNIF-TWIN-q`, we attacked `(QP-UNIF-q)` directly (including exact boundary faces $\tilde{w}_i = 0$ missed by `V75`'s interior `exp(z)` parametrization!) across six structural traps:

1. **Why $C_4$-Free / Projective-Plane ($PG(2, p)$) Layered Digraphs Cannot Break `UNIF-TWIN-q`:**
   On a constant-width $d$-regular layered graph $L_1 \to L_2 \to \dots \to L_T$ with $C_4$-free bipartite layers ($\lambda_{\mathrm{out}}, \lambda_{\mathrm{in}} \le 1$, e.g. $PG(2, p)$ incidence layers where $d = p + 1, |L_t| = p^2 + p + 1$), distinct neighborhoods prevent a single $K_{729}$ clique — **but** low codegree forces $|O(I(v)) \cup I(O(v))| = \Theta(d^2) \gg qd$ (`V75` Thm 4(a) gives row average $\ge 1 + d(d - 1) > qd + 1$ as soon as $d \ge q + 2$!). Conversely, maximizing codegree ($K_{d,d}$ bicliques) restores $+2d$ forward walks, $+2d$ backward walks, and $+(d - 1)$ twins $= 5d > 4d + 1$.
2. **Why Exponentially Branching Out-Trees Into Disjoint Sinks (`OutTree -> 4 x C_{4d+1}^{1..d}`) Cannot Break `UNIF-TWIN-4` (or Even `UNIF-MINUS-4`):**
   To starve backward walks $|H_2^-(v)|$ down to $O(1)$ per vertex (as `Tree->C_9` did to kill bare $\Omega_4$ at slope $3.5d < 4d$ in `D66`), layers must branch by factor $d$ ($|L_{t+1}| = d|L_t|$, $d^-(v) = 1$). We constructed an $89$-vertex $4$-out-regular `QFree(4)` out-tree feeding into disjoint quarters of $4$ copies of $C_{17}^{1..4}$ with **identically zero leaf out-twins** ($AA^\top|_{\mathrm{leaves}} = I$). It still scored `1.2036` (`UNIF-TWIN`) and `1.1639` (`UNIF-PLUS`)! *Algebraic reason:* every vertex in a $d$-ary out-tree automatically acquires $d - 1$ **sibling in-twins** in $A^\top A$, adding $+1.0 d$ per tree vertex and lifting `D66`'s asymptotic slope from $3.5d$ to **$4.5d > 4.0d$**!
3. **Why Multi-Sink Non-SC Funneling & Multi-Petal Boundary-Face ($\tilde{w}_i = 0$) Chains Cannot Break `(QP-UNIF-q)`:**
   - If $K$ disjoint sinks $C_{q+1}^{(1..K)}$ each carry $\tilde{w}$-sum $S_j \ge 1$, then $\sum_{j=1}^K S_j^2 \ge \sum_{j=1}^K S_j$. To get $\tilde{w}_z^2 < \tilde{w}_z$, sources $z_1, \dots, z_R$ must have $\tilde{w}_{z_r} = \alpha \in (0, 1)$ and borrow out-degree $(A\tilde{w})_{z_r} \ge \frac{1-\alpha}{q}$ from a shared core. Keeping $z_1, \dots, z_R$ non-adjacent in $AA^\top$ forces pairwise-disjoint out-neighborhoods of total weight $\ge R\frac{1-\alpha}{q}$, which either stay disjoint (forcing $\Theta(R)$ sink weight) or funnel into an $O(1)$ core (forcing $\Theta(R^2)$ out-twin energy in $AA^\top$!).
   - Putting alternating $(\tau, 0, \tau/q)$ boundary weights ($\tilde{w}_i = 0$ on half the vertices!) along $R$ parallel petals $H_{q, R, L}$ sharing a core $C_{q+1}$ fails to drop below $1$ because each 1D petal obeys `V75` Thm 2's exact Linear-Ramp `(MASTER-Q)` identity ($\frac{c_2}{c_1} \ge 1$).
4. **Sharp Quantitative Separation Between Two-Sided $\Omega_q^{\mathrm{twin}}$ and One-Sided $\Omega_q^+$ (`InStar(q, M)`):**
   On `InStar(q, M)` (a zero-weight source $v_0 \to \{u_1, \dots, u_M\}$ of weight $\tau$ each, routing via private zero-weight relays $y_m$ into $C_{q+1}$), $u_1, \dots, u_M$ form an in-twin clique $K_M$ in $A^\top A$ (`CIRC-UNIF-TWIN` grows linearly: `1.54 -> 1.98 -> 3.14` at $q = 3, M = 3, 5, 10$), whereas on **one-sided $\Omega_3^+$** (which lacks $A^\top A$ and $H_2^\top$!), $\{u_1, \dots, u_M\}$ is an **independent set**, plateauing `CIRC-UNIF-PLUS` at `1.363` (stopped only by the 2-step forward reach $u_m \to y_m \to \{b_0, b_1\}$).
5. **The Sole Remaining Kill-Window for Wave 15 Day-1 Falsification (`Test W15-B1.A`):**
   - `V75` Suite 3C (`W64`) proved that linear row-stochastic domination `(MASTER-Q)` **fails** (`7/8 = 0.875 < 1`) on an explicit 8-vertex SC `QFree(4)` digraph $H_8$, where exact boundary-SLSQP `(QP-UNIF-4)` drops to **`1.077372`**.
   - Therefore, if `UNIF-TWIN-q` (or one-sided `UNIF-PLUS-q` at odd $q \in \{3, 5, 7\}$!) is false anywhere, a counterexample **must** live on a **2D branching/reconverging base $H \in \mathrm{QFree}(q)$ ($10 \le m \le 24$) that minimizes `(MASTER-Q)` far below `7/8`** while exploiting boundary zeros $\tilde{w}_i = 0$ in `(QP-UNIF-q)`.
   - **Mandatory Wave 15 Day-1 Guardrail:** `W15-B1` must open by running an **exact Bilinear MIP / Spatial Branch-and-Bound solver** on `(QP-UNIF-q)` ($q \in \{3, 4, 5, 7\}$) over bases $H$ evolved specifically to minimize the `(MASTER-Q)` Farkas LP value $c^*(H)$, simultaneously tracking `UNIF-PLUS-q`, `UNIF-TWIN-q`, and spectral `Conj BHG-TWIN` (plus `V75` Suite 5's 7 surviving Rayleigh vectors `top_eig(A+A^T)`, `sqrt(pi + pi_rev)`, etc., in case `UNIF-TWIN-q` separates from `Conj BHG-TWIN` like `D66`!).

---

### 1.2 Part 2 — All-$\delta^+$, All-$q$ Proof Engine: Shattering the Cyclic-$Z_j$ Wall & Isolating Partial Overlapping Hubs

#### New Proved Theorem C3-B1.1 (Unconditional All-$d$ Arbitrary-Cyclic-$Z_j$ Regular-Hub `UNIF-TWIN-4` Closure) `[PROVED — LEAN-READY]`

In `V75` Theorem 5, all-$d$ ($d \ge 5$) regular-hub closure required **either** acyclic $D[Z_j]$ (`Thm 5(2)`) **or** $d \le \lfloor\frac{9r_j + 1}{2}\rfloor$ (`Thm 5(3)`), because `V75` tried to prove $|H_2(w)| > 2d$ for $w \in C_j$. In Suite 1A of [verify_cycle3_carbon_b.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_uniftwin_and_ch3/verify_cycle3_carbon_b.py), we construct an explicit **57-vertex, $10$-out-regular, strongly connected `QFree(4)` cyclic-$Z_j$ cascade $D_{57}$** (`sizes = [10, 10, 9, 8, 10, 10]`, $C_1 = C_{10}^1$ with $r_1 = 1$, $Z_1 = C_9^{1,2}$) where **every hub vertex $w \in C_1$ has $|H_2(w)| = 19 < 20 = 2d$** ($C_1 \subseteq V_-$!) and bare $\mathbf{1}^\top \Omega_4(D_{57})\mathbf{1} = 2333 < 2337 = 41 \times 57$ (`7x` smaller than `D66`'s `411v` killer!).

Yet **counting the hub-internal new out-twins $T_{\mathrm{new}}(C_j \times C_j)$** cancels the internal 2-ball sizes $2\sum_{w \in C_j} h_j(w)$ **identically**, closing **ALL $d \ge 5$ and ALL $r_j \ge 1$ with arbitrary cyclic $D[Z_j]$ in 8 lines**:

> **Theorem C3-B1.1 (`allDelta_arbitraryCyclicZ_regularHub_CH4`):** Let $D = (V, A)$ be a $d$-out-regular `QFree(4)` digraph ($d \ge 5$) on $n$ vertices such that every $D[Z]$ ($|Z| < d$) satisfies `CH(4)` (automatic by strong induction on $n$ when proving `LiteralAllQCH 4`, and unconditional for $|Z| \le 24$). Let $C_1, \dots, C_m$ be the distinct strongly connected regular hubs ($|C_j| = d$, $D[C_j]$ $r_j$-out-regular with $r_j \ge 1$, complete join $C_j \Rightarrow Z_j$ with $|Z_j| = d - r_j$), let $S_j := \{v \in V : O(v) = C_j\}$ ($k_j := |S_j| \ge 1$), and suppose every deficit vertex $v \in V_- := \{u \in V : |H_2(u)| < 2d\}$ lies in $\bigsqcup_{j=1}^m (S_j \sqcup (C_j \cap V_-))$. Then:
> $$\mathbf{1}^\top\bigl(\Omega_4^{\mathrm{twin}}(D) - (4d + 1)I\bigr)\mathbf{1} \;\ge\; \sum_{j=1}^m \left(\frac{d(d - 3 r_j - 1)}{2} \;-\; r_j(r_j + 1)\right) \;\ge\; \frac{m}{2} \;\ge\; 0,$$
> proving `UNIF-TWIN-4`, `Conj BHG-TWIN`, and $n \ge 4d + 1$ unconditionally for **ALL $d \ge 5$**!

*Proof (8 lines):*
1. By `V75` Thm 5(1), $C_1, \dots, C_m$ are pairwise disjoint (hence $S_1, \dots, S_m$ are pairwise disjoint). Moreover, for $w \in C_j$, $O(w) = O_{C_j}(w) \sqcup Z_j$ has zero arcs from $Z_j \ne \emptyset$ back to $O_{C_j}(w) \ne \emptyset$ (by `QFree(2)`), so $D[O(w)]$ is **not** strongly connected; thus $(\bigsqcup_j S_j) \cap (\bigsqcup_j C_j) = \emptyset$.
2. Because $D[C_j] \in \mathrm{QFree}(4)$ is $r_j$-out-regular ($|C_j| = d < n$), `CH(4)` on $D[C_j]$ forces $d \ge 4 r_j + 1 \ge 5$, so $|Z_j| = d - r_j \ge 3 r_j + 1 \ge 4 > 0$.
3. Every pair $(w, w') \in C_j \times C_j$ shares $Z_j \subseteq O(w) \cap O(w')$, so $\Omega_4^{\mathrm{twin}}(D)|_{C_j \times C_j} = J_d$. Since no arc goes $Z_j \to C_j$ (`QFree(2)`), $H_2(D)|_{C_j \times C_j} = H_2(D[C_j])$; setting $h_j(w) := |H_2(D[C_j])(w)|$, we obtain **exact internal twin count** $T_{\mathrm{new}}(C_j \times C_j) = d^2 - d - 2\sum_{w \in C_j} h_j(w)$.
4. By `CH(4)` on $D[Z_j]$ ($|Z_j| = d - r_j$), pick $z^* \in Z_j$ with $|O(z^*) \cap Z_j| \le \frac{d - r_j - 1}{4}$. Since $O(z^*) \cap C_j = \emptyset$ (`QFree(2)`), $O(z^*) \setminus Z_j \subseteq N_2^+(w) \setminus (C_j \cup Z_j)$ for **every** $w \in C_j$, giving $|H_2(D)(w)| \ge h_j(w) + (d - r_j) + \frac{3d + r_j + 1}{4} = h_j(w) + \frac{7d - 3r_j + 1}{4}$.
5. Summing over $C_j$ cancels $2\sum_{w \in C_j} h_j(w)$ **identically**:
   $$2\sum_{w \in C_j}\bigl(|H_2(D)(w)| - 2d\bigr) + T_{\mathrm{new}}(C_j \times C_j) \;\ge\; 2d\left(\frac{-d - 3r_j + 1}{4}\right) + d(d - 1) \;=\; \frac{d(d - 3r_j - 1)}{2}.$$
6. Adding $S_j$'s contribution $-2 r_j k_j + k_j(k_j - 1) \ge -r_j(r_j + 1)$ and using $d \ge 4 r_j + 1$ (on which $d \mapsto \frac{d(d - 3r_j - 1)}{2}$ is strictly increasing!) gives net balance $\ge \frac{(4r_j + 1)r_j}{2} - r_j(r_j + 1) = r_j^2 - \frac{1}{2}r_j \ge \frac{1}{2} > 0$. $\blacksquare$

---

#### The Exact Remaining Gap Between Theorem C3-B1.1 and ALL $d$-Out-Regular `QFree(4)` — and Two Concrete Closure Engines

What separates Theorem C3-B1.1 from **unconditional all-$d$ non-Eulerian `CH(4)`**? Only **irregular / partially overlapping hubs** $C_v := O(v)$ for $v \in V_-$ ($|N_2^+(v)| = d - r_v$, $r_v \ge 1$). Observe three immediate structural locks that hold for **every** (even irregular!) deficit vertex $v \in V_-$:

1. **Universal Internal Minimum Out-Degree (`MIN-HUB-DEG`):** For every $v \in V_-$ and **every** $x \in O(v)$, $O(x) \subseteq O(v) \sqcup N_2^+(v)$ (`QFree(2)`), so $|O(x) \cap O(v)| = d - |O(x) \cap N_2^+(v)| \ge d - (d - r_v) = r_v \ge 1$. That is, **$\delta^+(D[O(v)]) \ge r_v \ge 1$ unconditionally**!
2. **Universal Quarter-Degree Deficit Cap (`MAX-DEFICIT-d/4`):** By strong `CH(4)` induction on $D[O(v)]$ ($|O(v)| = d < n$), $d \ge 4\,\delta^+(D[O(v)]) + 1 \ge 4 r_v + 1$, so **$r_v \le \lfloor\frac{d - 1}{4}\rfloor$ holds unconditionally for every irregular deficit vertex $v \in V_-$**!
3. **4-Line Irregular-Hub Pigeonhole Twin-Clique Law (`IRREG-HUB-TWIN`):** Inside any irregular hub $C_v = O(v)$ ($|Z_v| = d - r_v$), write $d_v^+(x) := |O(x) \cap O(v)| \ge r_v$. Then $x$ sends $d - d_v^+(x)$ arcs into $Z_v$. Whenever $x, x' \in O(v)$ satisfy
   $$(d - d_v^+(x)) + (d - d_v^+(x')) \;>\; |Z_v| = d - r_v \quad\Longleftrightarrow\quad d_v^+(x) + d_v^+(x') \;<\; d + r_v,$$
   pigeonhole forces $O(x) \cap O(x') \cap Z_v \ne \emptyset$, i.e., **$(AA^\top)_{x, x'} \ge 1$**! Since strong `CH(4)` induction (or Turán/Eulerian subgraph bound) caps the average internal degree of $D[O(v)] \in \mathrm{QFree}(4)$, a massive fraction of $O(v) \times O(v)$ automatically forms an out-twin subgraph in $AA^\top$!

**Why Naive Row Cauchy–Schwarz Fails (`Theorem C3-B1.2`, Certified in Suite 1B):**  
One might try to bypass hub overlap by relaxing $\mathcal{S}_{\mathrm{twin+2}} = \operatorname{supp}_{\notin I \cup A \cup A^\top}(M_{\mathrm{all}})$ for $M_{\mathrm{all}} := \gamma(A^2 + (A^2)^\top) + \alpha AA^\top + \beta A^\top A$ via row Cauchy–Schwarz $\sum_u (\sum_v M_{uv})^2 / \sum_v M_{uv}^2$. **Do NOT try this in Wave 15:** on $C_9^{1,2}$ ($d = 2, n = 9$), $(AA^\top)|_{\mathrm{mask}} = (A^\top A)|_{\mathrm{mask}} = 0$ identically while $(A^2 + (A^2)^\top)|_{\mathrm{mask}}$ has entries $(2, 1, 2, 1)$, capping row Cauchy–Schwarz at **$\frac{5 + 36/10}{9} = \frac{43}{45} < 1$** for **ALL** $(\gamma, \alpha, \beta)$!

**The Two Valid All-$d$ / All-$q$ Proof Engines for `W15-B1`:**
- **Engine B1-A (Fractional Local-Multiplicity Discharging Keeping $2|H_2(D)|$ Exact $0\text{-}1$):** Never apply Cauchy–Schwarz to $A^2$; keep $2\sum_{u \in V}(|H_2(u)| - 2d)$ **exact** and lower-bound $T_{\mathrm{new}}(D)$ via inverse-codegree fractional attribution:
  $$T_{\mathrm{new}}(D) \;\ge\; \sum_{z \in V}\; \sum_{\substack{u \ne v \in I(z) \\ (u, v) \notin I \cup H_2 \cup H_2^\top}} \frac{1}{|O(u) \cap O(v)|},$$
  discharging each deficit vertex $v \in V_-$ ($-2r_v$) evenly across its hub $O(v)$ and out-twins sharing $O(v)$ via `(IRREG-HUB-TWIN)`.
- **Engine B1-B (Doubly-Nonnegative `MASTER-DNN` Duality on `CIRC-UNIF-q` for All-$q$):** `W64` proved linear `(MASTER-Q)` ($\operatorname{Sym}(\Omega_q^{\mathrm{twin}} - Q(I + qA)) \in \mathcal{NN}$ for row-stochastic $Q$) fails at `7/8 < 1` on $H_8$ because it ignores rank-1 quadratic positivity $w w^\top \succeq 0$. Upgrade `(MASTER-Q)` to **`(MASTER-DNN)`**: find a row-stochastic (or affine-row-sum) $Q \in \mathbb{R}^{m \times m}$ ($Q\mathbf{1} = \mathbf{1}$, allowing signed $Q$ or $Q \ge 0$!) and a **PSD + Nonnegative decomposition**
  $$\operatorname{Sym}\!\Bigl(\Omega_q^{\mathrm{twin}}(H) - Q\bigl(I + q A(H)\bigr)\Bigr) \;=\; P + N, \qquad P \succeq 0,\;\; N \in \mathbb{R}_{\ge 0}^{m \times m}. \tag{MASTER-DNN}$$
  Whenever `(MASTER-DNN)` holds, **every** $w \in \Delta_m$ satisfies
  $$w^\top \Omega_q^{\mathrm{twin}}(H)\,w \;=\; \sum_{i=1}^m (Q^\top w)_i\bigl(w_i + q(Aw)_i\bigr) + \underbrace{w^\top P w}_{\ge 0} + \underbrace{w^\top N w}_{\ge 0} \;\ge\; \min_i\bigl(w_i + q(Aw)_i\bigr)$$
  (provided $Q^\top w \ge 0$, automatic when $Q \ge 0$)! Checking whether `(MASTER-DNN)` closes $H_8$ (`7/8 -> 1.0000`) and all `QFree(3, 4, 5)` bases is a **10-line Day-1 SDP test** in `W15-B1`!

---

## Mandate B2 — Frontier II Unrestricted `LiteralCH3` Beyond `TT-Free`: `(BIP-ESC-2)`, Hamidoune In-Atoms, & $q=3,\beta=0$ $H(\pi)$

Note that in Stage `§5.29` of [Capstone.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L465-L473), **Live Gate 7 (`LiteralCH3_via_PrimeQFree3PB2`)** already reduces Unrestricted `LiteralCH3` to weighted `PB(2)` on **prime, non-`TT-free` `QFree(3)`** digraphs!

### 2.1 Settling the Fixed-$\theta = \frac{1}{2}$ Question: Exact Zero-Float All-Girth Refutation (`Theorem C3-B2.1`)

Wave 14 Slot 5 (`V76`) observed that fixed-$\theta = \frac{1}{2}$ `(BIP-ESC-2)` ($\max_v \max\{w(I_D(v)), w(R_2^-(v)), V_{\mathrm{esc}}^{(2)}(v; \frac{1}{2})\} \ge 2 d_w^+(v)$) scored $\ge 1.0000$ across all 13 benchmarks, and Mandate B2 asked whether fixed-$\theta = \frac{1}{2}$ `(BIP-ESC-2)` can be proved or killed. **We refute fixed-$\theta = \frac{1}{2}$ `(BIP-ESC-2)` across EVERY girth class `QFree(q)` ($q \ge 2$), both weighted and unweighted!**

> **Theorem C3-B2.1 (Universal All-Girth Refutation of Fixed-$\theta = \frac{1}{2}$ `(BIP-ESC-2)`):**
> 1. Let $H_6 := \mathrm{TwoEar}(3, 4)$ be the 6-vertex strongly connected `QFree(2)` `TT-free` digraph with arcs `{(0,1), (1,2), (2,0), (2,3), (3,4), (4,5), (5,0)}`, and assign integer weights $w = (63, 202, 88, 42, 125, 57)$ ($\sum w_i = 577$, $< 5:1$ dynamic range!). Then **every** vertex $v \in \{0, \dots, 5\}$ strictly violates all three clauses of fixed-$\theta = \frac{1}{2}$ `(BIP-ESC-2)` simultaneously:
>    $$\max_{v \in V(H_6)} \frac{\max\bigl\{w(I(v)),\; w(R_2^-(v)),\; V_{\mathrm{esc}}^{(2)}(v; \tfrac{1}{2})\bigr\}}{2\, d_w^+(v)} \;=\; \mathbf{\frac{9135}{9152}} \;\approx\; 0.99814248 \;<\; 1!$$
> 2. For **every** integer $m \ge 2$, let $\widetilde{H}_{6m}$ be the $m$-sheet unramified $\mathbb{Z}_m$-cyclic cover of $H_6$ twisting arcs $(2 \to 0)$ and $(5 \to 0)$ by $+1 \bmod m$, with lifted integer weights $\tilde{w}_{(v, c)} := w_v$. Then $\widetilde{H}_{6m}$ is strongly connected, `TT-free`, has **exact directed girth $3m$** (so $\widetilde{H}_{12} \in \mathrm{QFree}(5) \subset \mathrm{QFree}(3)$ on `12` vertices; $\widetilde{H}_{18} \in \mathrm{QFree}(8)$ on `18` vertices!), and preserves every local 2-step in-ball isomorphically — achieving the exact same maximum **$\frac{9135}{9152} < 1$**!
> 3. Replacing each vertex $(v, c)$ of $\widetilde{H}_{12}$ by an independent set $\overline{K}_{w_v}$ yields an explicit **`1,154`-vertex unweighted strongly connected `QFree(3)` (and `QFree(5)`) digraph** certified in Suite 2A-iii to have $\max_v \mathcal{E}_{\mathrm{bip}}^{(2, 1/2)}(v) / (2 d^+(v)) = \frac{9135}{9152} < 1$!
> 4. **Meanwhile, Full Adaptive-$\theta$ `(BIP-ESC-2)` ($\ge \frac{2000}{1509} \approx 1.325381 > 1$) and Uniform-Time Shannon `(2.1)` ($1.150109 > 1$) pass with massive margin on every $\widetilde{H}_{6m}$!**

*Strategic Takeaway:* **Adaptive $\theta \in (0, 1)$ in `V76` Theorem 1B is strictly load-bearing on irregular digraphs!** Wave 15 must NEVER fix $\theta = \frac{1}{2}$ on irregular `QFree(3)` digraphs; instead it must exploit the full $\theta$-envelope $\max_{\theta \in [0, 1]} \sum_j \frac{w(U_j)w(L_j)}{\theta^2 w(L_j) + (1-\theta)^2 w(U_j)}$ (or Shannon $\alpha = 1$: $\sum_j (w(U_j)/\theta)^\theta (w(L_j)/(1-\theta))^{1-\theta}$!).

---

### 2.2 Synthesizing `V76` Theorems 1, 2, & 5: Hamidoune In-Atom Submodularity & Pushing `2.7500 -> 3.0000`

1. **Exact Submodular In-Atom Upgrade of `V76` Theorem 2 (`Theorem C3-B2.2` — Closing $\kappa(D) \ge d - 1$ Regular `QFree(3)` at Rényi-$\infty$):**
   On any weighted oriented (`QFree(2)`) digraph $(D, w)$, $g(Y) := w(\partial^-(Y)) = w(Y \cup I_D(Y)) - w(Y)$ is **submodular** on all $A, B \subseteq V$:
   $$w\bigl(\partial^-(A \cap B)\bigr) + w\bigl(\partial^-(A \cup B)\bigr) \;\le\; w\bigl(\partial^-(A)\bigr) + w\bigl(\partial^-(B)\bigr). \tag{CUT-SUBMOD}$$
   Now let $D$ be any unweighted $d$-regular `QFree(3)` digraph ($n \ge 3d + 1$, or even $n \ge 3d$) with strong vertex-connectivity $\kappa(D) = d - 1$ (`V76` Thm 2 handled $\kappa(D) = d$). Passing to $D$ or $D^{\mathrm{rev}}$ (`HallPred` on $D^{\mathrm{rev}}$ gives $|B_2^+(v)| \ge 2d \implies n \ge 3d + 1$, and we can choose the minimum-cardinality strict in-atom $A^*$ of size $|A^*| \le \frac{n - (d - 1)}{2}$ if the min-cut is an in-cut):
   - Since $|\partial^-(A^*)| = d - 1$, every $u \in A^*$ has $\ge 1$ in-neighbor inside $A^*$, so $\delta^-(D[A^*]) \ge 1$; by `QFree(3)`, $|A^*| \ge 4$.
   - By `QFree(2)` averaging inside $D[A^*]$, pick $v^* \in A^*$ with $|I_D(v^*) \cap A^*| \le \lfloor\frac{|A^*| - 1}{2}\rfloor < |A^*| - 1$. Then for **every** $X \subseteq I_D(v^*)$, setting $Y := \{v^*\} \cup X$, we have $\{v^*\} \subseteq A^* \cap Y \subsetneq A^*$ strictly!
   - By strict minimality of $|A^*|$ among $(d-1)$-fragments, $|\partial^-(A^* \cap Y)| \ge d$. If Hall failed for $X$ at $v^*$, `(BHI)` gives $|\partial^-(Y)| \le d - 1$, so `(CUT-SUBMOD)` forces $|\partial^-(A^* \cup Y)| \le (d - 1) + (d - 1) - d = d - 2 < \kappa(D)$, forcing $(A^* \cup Y) \cup \partial^-(A^* \cup Y) = V$!
   - Yet $|(A^* \cup Y) \cup \partial^-(A^* \cup Y)| \le |A^*| + |X| + (d - 2) \le |A^*| + 2d - 2 < n$ whenever $|A^*| \le n - 2d + 1$ (which holds automatically when $|A^*| \le \frac{n - d + 1}{2}$ and $n \ge 3d - 1$!), contradiction! $\blacksquare$

2. **How `W15-B2` Closes Irregular `(BIP-ESC-2)` & Lifts `V76` Thm 5C from `11/4 = 2.7500` to `3.0000`:**
   - **Route B2-I (Stationary-Flux Averaging of `(BHI)` + Canonical Hall Blocks Across ALL $v \in V$):** On an irregular weighted `QFree(3)` digraph $(D, w)$, `W64` (`V76` Thm 5D) showed a single vertex $v^* = \arg\max \psi_u$ can have $|B_2^-(v^*)|_w / d_w^+(v^*) \approx 1.01 \ll 2$. Instead, weight vertices by the **stationary arc-flux dual** $y_v := \frac{\pi_v}{d_w^+(v)}$ (which satisfies $\sum_v y_v d_w^+(v) = \sum_v y_v d_w^-(v) = 1$, i.e. **$y$ makes $(D, w)$ balanced in expectation**, generalizing `V76` Thm 3B's orbit-neutral sawtooth dual $y_{(r,x)} = \frac{1}{L s_r}$!). Under $y_v$, `(BHI)` couples local Hall deficiencies $w(U_j(v)) - w(L_j(v))$ directly against global cut submodularity and adaptive $\theta_v^* = \frac{w(U_1(v))}{w(U_1(v)) + w(L_1(v))}$.
   - **Route B2-II (Enforcing the 3-Layer `QFree(3)` Non-Edge Constraint in `V76` Thm 5C: `2.7500 -> 3.0000`):** `V76` Thm 5C proved $|V|_w \ge w_{v^*} + \frac{11}{4}\delta_w^+$ (`2.7500`) on cyclic locally-`TT-free` $I_D(v^*)$ without using **any** 3-cycle exclusion between $I_D(v^*)$, $O_D(v^*)$, and $S_D^-(v^*)$! At the local `2.75` extremizer ($I_D(v^*) \cong C_4$ of weight $d$, $w(S_D^-(v^*)) = \frac{3}{4}d$, $O_D(v^*)$ of weight $d$), **every** $z \in O_D(v^*)$ must send $d_w^+(z) \ge d$ out-weight into $O_D(v^*) \sqcup S_D^-(v^*) \sqcup R$ while avoiding $I_D(v^*)$ (2-cycles/3-cycles) **and** every $x \in O_D(z) \cap S_D^-(v^*)$ is forbidden by `QFree(3)` from pointing to any $y \in I_D(v^*) \cap I_D(z)$? Wait: even stronger — for **any** $z \in O_D(v^*)$ and $x \in O_D(z) \cap S_D^-(v^*)$, $v^* \to z \to x \to y \to v^*$ is a 4-cycle (allowed), **WAIT**: if $y \in I_D(v^*)$ points to $z \in O_D(v^*)$ ($y \to z$, transitive triangle with $v^*$) AND $z \to x \in S_D^-(v^*)$ AND $x \to y$, then **$y \to z \to x \to y$ IS A DIRECTED 3-CYCLE**! Coupling $e_w(I_D(v^*), O_D(v^*))$ with $e_w(O_D(v^*), S_D^-(v^*))$ and $e_w(S_D^-(v^*), I_D(v^*))$ via Turán/Cauchy–Schwarz on the 3-partite triangle-free graph $(I_D(v^*), O_D(v^*), S_D^-(v^*))$ forces nonzero remainder $w(R) > 0$ whenever $w(S_D^-(v^*)) < d$!

3. **Global Mechanism & Non-Sawtooth Stress-Test for $q = 3, \beta = 0$ $H(\pi) \ge \log(3\delta^+ + 1)$:**
   - Because $H(\pi(D))$ is **not** monotone under deleting excess out-arcs, we tested asymmetric out-degree leaks on tight $C_{3d+1}^{1..d}$ (`Suite 2B`: adding $u_{N_0} \to \{0..d-1\}$ fed by high-degree vertices of out-degree $d + 1..d + 3$ while $\delta^+(D) = d$); `H(\pi) - \log(3d + 1)` remained strictly positive (`min = +0.014173 > 0`).
   - **True Global Proof Mechanism:** By Csiszár / Donsker–Varadhan variational duality against a positive reference weight $s \in \Delta_V$,
     $$H(\pi) - \log(3d + 1) \;=\; \sum_{v \in V} \pi_v \log\frac{1}{(3d + 1) s_v} \;-\; D_{\mathrm{KL}}(\pi \,\|\, s).$$
     Choosing $s_v$ via the **resolvent / bilateral neighborhood density** $s_v \propto \bigl((I + A + A^\top + \dots) y\bigr)_v$ (where `P68` already gives $\sum_v \pi_v \log d^-(v) \ge \sum_v \pi_v \log d^+(v)$ and `V59` closed all `TT-free` `QFree(3)` via bilateral half-girth!) reduces $H(\pi) \ge \log(3d + 1)$ to bounding $D_{\mathrm{KL}}(\pi \| s)$ by the excess out-ball size above $3d + 1$ when transitive triangles exist. `W15-B2` must first run a dedicated **non-regular funnel-into-core SA kill-test** (`n = 3d + 2..3d + 12`, core of size $3d + 1$ at out-degree $d$, $k$ funnel vertices at out-degree $2d..3d$) before committing to Donsker–Varadhan proof engineering.

---

## Mandate B3 — Frontier II Gates: `SVB-3` on `QFree(2)`, Cyclic `PE` Post-`W50`, & `M_avg^(3)`

*(Note on `Capstone.lean` numbering: `LEADS_LEDGER.md` Gates `7, 8, 9` correspond in Stage `§5.29` `Capstone.lean` to **Live Gate 8** [`ParabolicEnvelope`], **Live Gate 9** [`Mavg3`], and **Live Gate 10** [`SingleVertexBalance`], alongside `Live Gate 4` [`StrictSubsetGrowthK`].)*

### 3.1 Why `M(3/2) 1 = 2 e_r` and `(SVB-RELAX)` Fail Even on `QFree(2)` — and the Sink-Tilted Markov Kernel Proof Path

1. **Exact Equivalence with `L23` (`E_{3/2}` on `QFree(2)`):**
   In `ClosureReductions.lean`, reducing $v(M(3/2)) \le 0$ to excluding `M(3/2) 1 = 2 e_r` (`R_G(i) := 4 d_i^+ - 2 d_i^- - n_2^+(i) - n_2^-(i) = 4\cdot\mathbf{1}_{i=r}`) uses **only** skew-symmetry of $M(3/2)$ and hereditary closure — **never `QFree(3)`**! Thus `(SVB-3)` having `0` witnesses on `QFree(2)` is **100% equivalent** to $v(M(3/2)) \le 0$ holding on **all oriented (`QFree(2)`) digraphs** (`L23` at $\lambda = 3/2$, which survived `665,074` Colab LPs across `QFree(2,3,4)` with `0` violations!).
2. **Pinpointing & Closing the Exact Union-Overlap Gap in `V77` Theorem 1C (`markov_tt_density_floor_m32`):**
   Look at why `V77` Thm 1C gave $\sum_u \frac{\pi_u}{d^+(u)}(\bar{\tau}^+(u) + \bar{\tau}^-(u) - R_G(u)) \ge 3\sum_v \pi_v D_{\mathrm{KL}}(P^*(v, \cdot) \| \mathrm{Unif}_{I(v)}) \ge 0$ instead of an outright contradiction $R_G \le 0$:
   - `V77` lower-bounded the **set union** $n_2^+(u) = \bigl|\bigcup_{v \in O(u)} (O(v) \setminus O(u))\bigr|$ by the **uniform average** $\frac{1}{d^+(u)}\sum_{v \in O(u)} \bigl(d^+(v) - |O(u) \cap O(v)|\bigr)$.
   - Whenever transitive triangles exist inside $G[O(u)]$ ($\bar{\tau}^+(u) > 0$), $G[O(u)]$ has low-out-degree ("local sink") vertices $v \in O(u)$ with small $\tau^+(u, v) := |O(u) \cap O(v)|$!
   - **The Sink-Tilted Markov Kernel Upgrade for `W15-B3`:** Replace the uniform random walk $P(u, v) = \frac{1}{d^+(u)}$ by an **exponentially / linearly sink-tilted Markov kernel** $Q_\beta(u, v) := \frac{e^{-\beta \tau^+(u, v)}}{Z_\beta(u)} A_{uv}$ ($\beta > 0$, concentrating stationary transition mass onto the local sinks of $G[O(u)]$ where $\tau^+(u, v) \approx 0$!). Let $\pi^{(\beta)}$ be the stationary distribution of $Q_\beta$. Repeating `V77` Thm 1C's 4-term log-sum telescopic cancellation under $(Q_\beta, \pi^{(\beta)})$ replaces $\bar{\tau}^+(u)$ by the **tilted overlap** $\bar{\tau}_\beta^+(u) \ll \bar{\tau}^+(u)$ at the cost of only $D_{\mathrm{KL}}(Q_\beta(u, \cdot) \| \mathrm{Unif}_{O(u)}) \le \log d^+(u)$, directly pitting the $3\sum_v \pi_v^{(\beta)} D_{\mathrm{KL}}(Q_\beta^* \| \mathrm{Unif}_{I(v)})$ surplus + pairwise union bound $\max_{v \in O(u)}(d^+(v) - \tau^+(u,v))$ against the tilted overlap!
   - **Mandatory Day-1 Kill-Test (`Test W15-B3.A`):** Before proving `(SVB-RELAX)` impossible on `QFree(2)`, run a dedicated **3-cycle-dense irregular tournament-core + handle CP-SAT & 4-orbit $\mathbb{Z}_L$-lift search up to $n = 64$** specifically maximizing $\min_i R_G(i)$ on `QFree(2)` (where $\tau^+(u, v)$ is maximally dense) to confirm `(SVB-RELAX)` has `0` `QFree(2)` witnesses even on dense 3-cycle blowups!

---

### 3.2 Cyclic `PE` Post-`W50`: Exact $C_6 \to C_7$ Single-Ramp Boundary (`Theorem C3-B3.1`) & Non-Monotone Closure Path

1. **Theorem C3-B3.1 (Killing the Naive $C_L$ Single-Ramp Proposal at $L = 7$ — Suite 3A & 3B):**
   `W14-S6` Section 5 proposed extending its 3-potential $C_4, C_5$ proofs (`Thm 2B(i)-(ii)`) to weighted $C_L$ ($L \ge 6$) via $w_{L-1} = \min w$ rotation + single-drop canonical ramp potentials $\gamma \in \{1, s, s^2\}^L$. We tested this live in Suite 3:
   - **At $L = 6$ ($C_6$):** Rotating $w_5 = \min_i w_i$, the **8-potential single-drop canonical ramp family** ($\mathbf{1}_6$, the $4$ prefix-$1$/step-$s$/suffix-$s^2$ ramps dropping across $5 \to 0$, and the $3$ ramps dropping across $4 \to 5$; note 5 potentials fail!) achieves **`0` violations** across `1,000` $10^6:1$ trials and `30` multi-start Nelder–Mead runs (`max min_Phi = -1.10e-5 <= 0`).
   - **At $L = 7$ ($C_7$):** **REFUTED IN EXACT `Fraction` ARITHMETIC!** On $C_7$ at $s = \frac{11}{2}$ with exact integer weights
     $$w \;=\; \bigl(149837,\; 434397,\; 1318,\; 20,\; 252406,\; 10444,\; 20\bigr) \qquad (w_6 = 20 = \min_i w_i),$$
     **ALL 11** single-drop canonical ramp potentials strictly fail ($\min_{\gamma \in \mathcal{F}_{11}} \Phi_{11/2}(\gamma; C_7, w) = \mathbf{+179,143,317,486 > 0}$)!
   - **Exact Structural Explanation (`D46` Lock):** Setting $w_{L-1} \to 0^+$ opens $C_L$ into the directed path $P_{L-1}$, and `D46` (`O1`) proved that **every** monotone single-ramp potential fails on $P_6$ (height $6 \iff L - 1 = 6 \iff \mathbf{L = 7}$)! Indeed, on our exact $C_7$ witness above, true `PE` passes via a **2-oscillation non-monotone box potential** ($\Phi_{11/2}(\gamma^*; C_7, w) = -\frac{13,977,397,935,945}{8} < 0$), and **`Conj Slot7-C1`** passes with margin **`+2,075,950,051.16 > 0`**!

2. **The Two Valid Non-Monotone Cyclic `PE` / `M_avg^(3)` Closure Engines for `W15-B3`:**
   - **Engine B3-I (All-$n$ Proof of `Conj Slot7-C1` on ALL Weighted `TT-Free` Cyclic Digraphs $\implies$ Full `PE` on All $C_L$ & Bipartite/TT-Free `QFree(4)`):**
     On any weighted `TT-free` digraph $(D, w)$ and $s > 1$, every directed 2-path $u \to x \to v$ lands in $N_2(D)$ (zero mask loss!), contributing $w_u w_v$ to $E_{N_2} = \sum_{(u,v) \in N_2} w_u w_v$ and $\frac{s-1}{2} w_u w_v$ to both $w_u L_u$ and $w_v L_v$. Proving `Conj Slot7-C1` ($\sum_{(u,v) \in N_2} w_u w_v \ge \sum_{x \to y} w_x w_y p_x q_y$ where $p_x = \min(1, \frac{L_x}{s d_x^+})$, $q_y = \min(1, \frac{s d_y^+}{L_y})$) closes Full `PE` ($\theta \in [-2, 2]$) across **all** weighted `TT-free` cyclic `QFree(4)` digraphs (including **all** $C_L$ for $L \ge 4$ at once, bypassing `D46` completely!).
   - **Engine B3-II (FAS-Constrained `StrongQuadSionPE` + `V77` Thm 2A Zero-$N_2$-Loss Restoration on Non-`TT-Free` Cyclic `QFree(3)`):**
     On general cyclic `QFree(3)` (with TTs), open $D$ along a minimal median-order FAS $F$ (`D_0 = D \setminus F`). By `V77` Thm 2A, $N_2(D_0) \subseteq N_2^{\mathrm{fwd}}(D)$ with **zero loss**, and every $(u, v) \in F$ has backward span $\pi(u) - \pi(v) \ge 3$ (`P15`) and generates restored backward 2-paths $N_2^{\mathrm{bwd}}(D)$ via $O_{D_0}(v)$ and $I_{D_0}(u)$. Apply `StrongQuadSionPE` (`P49`) over the **FAS-coupled potential polytope** $\mathcal{K}_F(s) := \{\gamma \in [1, s^2]^V : \text{bounded jump across } F\}$, trading $(u, v) \in F$ directly against its median-order forward excess and $N_2^{\mathrm{bwd}}(D)$ restoration!

---

## Wave 15 Falsifiable Slot Proposals (`W15-B1`, `W15-B2`, `W15-B3`)

Every slot below obeys **strict Day-1 falsifiability**, **zero fixed-degree Zeno climbing**, and **zero constant-shaving**.

---

### Slot `W15-B1` (`#1` Highest-Leverage Slot) — `UNIF-TWIN-q` / `Conj BHG-TWIN` Global Bilinear-MIP Audit, `MASTER-DNN` Duality, & All-$\delta^+$ Non-Eulerian `CH(4)`

- **Target Live Gate:** Repaired Frontier I All-$q$ Wildcard Gate `LiteralAllQCH_via_TwinCompletedBHG` (`UNIF-TWIN-q` & `Conj BHG-TWIN`, closing `LiteralAllQCH 4` first and all-$q$ `LiteralAllQCH q`).
- **Day-1 Brutal Kill-Tests (Mandatory Before Proof Engineering!):**
  1. **`Test B1-Day1-A` (Exact Global Bilinear-MIP / Spatial-BnB Attack on `(QP-UNIF-q)` for $q \in \{3, 4, 5, 7\}$):** Evolve `QFree(q)` bases $H$ ($8 \le m \le 20$, both SC and multi-sink non-SC) specifically **minimizing the `(MASTER-Q)` Farkas LP value $c^*(H)$** (pushing below $H_8$'s `0.875`), and on the worst 200 bases solve `(QP-UNIF-q)` (`\min \{\tilde{w}^\top \Omega \tilde{w} / \mathbf{1}^\top \tilde{w} : (I+qA)\tilde{w} \ge \mathbf{1}, \tilde{w} \ge 0\}`) **globally** via Gurobi/SCIP/HiGHS-MIP active-set KKT enumeration (testing both two-sided $\Omega_q^{\mathrm{twin}}$ and one-sided $\Omega_q^+$, plus spectral `Conj BHG-TWIN`).
  2. **`Test B1-Day1-B` (`MASTER-DNN` Doubly-Nonnegative SDP Feasibility Audit):** Test via CVXPY/SCS/MOSEK exact rational extraction whether `(MASTER-DNN)` ($\operatorname{Sym}(\Omega_q^{\mathrm{twin}}(H) - Q(I + qA(H))) = P + N$ with $Q \ge 0, Q\mathbf{1} = \mathbf{1}, P \succeq 0, N \ge 0$) holds with **`0` gap (`c = 1.0000`)** on `W64`'s $H_8$ and all 200 worst `(MASTER-Q)` bases for $q \in \{3, 4, 5, 6\}$!
- **Decision Gate & Exact Theorem Targets:**
  - **If `Test B1-Day1-A` kills `UNIF-TWIN-q` while `Conj BHG-TWIN` survives:** Certify the exact rational counterexample (`D73`) and immediately pivot to spectral `Conj BHG-TWIN` using the surviving `V75` Suite 5 Rayleigh vectors (`sqrt(pi + pi_rev)`, `top_eig(A + A^T)`).
  - **If `UNIF-TWIN-q` survives `Test B1-Day1-A` (`0` violations):**
    1. **Formalize/Prove Theorem C3-B1.1** (`allDelta_arbitraryCyclicZ_regularHub_CH4`, 8 lines, zero upper bound on $d$, arbitrary cyclic $D[Z_j]$).
    2. **Prove All-$\delta^+$ Irregular-Hub `UNIF-TWIN-4` (`LiteralAllQCH 4` for ALL non-Eulerian `QFree(4)`!)** by combining `(MIN-HUB-DEG)` ($\delta^+(D[O(v)]) \ge r_v$), `(MAX-DEFICIT-d/4)` ($r_v \le \lfloor(d-1)/4\rfloor$), and `(IRREG-HUB-TWIN)` ($d_v^+(x) + d_v^+(x') < d + r_v \implies (AA^\top)_{x,x'} \ge 1$) under Engine B1-A's inverse-codegree fractional attribution $T_{\mathrm{new}}(D) \ge \sum_{z} \sum_{u \ne v \in I(z) \cap T_{\mathrm{new}}} \frac{1}{|O(u)\cap O(v)|}$.
    3. **If `Test B1-Day1-B` passes `100%`:** Prove the **Farkas Dual of `(MASTER-DNN)`** ($\forall X \in \mathcal{PSD} \cap \mathcal{NN}$ with $X \ne 0$, $\langle X, \Omega_q^{\mathrm{twin}}(H)\rangle \ge \sum_i \min_j (X(I + qA^\top))_{ij}$), establishing an all-$q$ copositive proof architecture for `UNIF-TWIN-q`!
- **Explicit Anti-Zeno Guardrails:**
  - **FORBIDDEN:** Fixed-degree climbing (`\delta^+ = 6`, `\delta^+ = 7`, ...)! Every proof target must be **all-$d$ ($d \ge 5$)**.
  - **FORBIDDEN:** Relaxing binary $2|H_2(D)|$ via row Cauchy–Schwarz on $A^2 + AA^\top + A^\top A$ (blocked by `Theorem C3-B1.2` at `43/45 < 1` on $C_9^{1,2}$!).

---

### Slot `W15-B2` — Unrestricted `LiteralCH3` Beyond `TT-Free`: Adaptive `(BIP-ESC-2)` Stationary-Flux Coupling, `3.0000` 3-Partite `QFree(3)` Lift, & $q=3,\beta=0$ $H(\pi)$

- **Target Live Gate:** `Capstone.lean` `§5.29` **Live Gate 7 (`LiteralCH3_via_PrimeQFree3PB2`)** (weighted `PB(2)` on prime, non-`TT-free` `QFree(3)` digraphs via Adaptive-$\theta$ `(BIP-ESC-2)` / Uniform-Time Shannon `(2.1)` / $q=3,\beta=0$ $H(\pi)$).
- **Day-1 Brutal Kill-Tests:**
  1. **`Test B2-Day1-A` (Prime Non-`TT-Free` Opposing-$\theta^*$ & Multi-Atom Stress-Test on Adaptive `(BIP-ESC-2)` & Shannon `(2.1)`):** Attack Adaptive-$\theta$ `(BIP-ESC-2)` and $k=2$ Uniform-Time Shannon `(2.1)` on prime surgical perturbations of **glued opposing-$\theta^*$ `TwoEar` + `TT_m` hybrids** under $10^6:1$ weights (`n = 12..60`), where fixed-$\theta = \frac{1}{2}$ already fails (`9135/9152 < 1`, `Thm C3-B2.1`). Also test whether the **stationary-flux average** $\sum_{v \in V} \frac{\pi_v}{d_w^+(v)} \mathcal{E}_{\mathrm{bip}}^{(2)}(v; D, w) \ge 2$ holds universally on `QFree(3)` (or separates from existential $\max_v$, as `W53` did on `QFree(2)` $T_{11}^{\mathrm{obs}}$!).
  2. **`Test B2-Day1-B` (Non-Sawtooth High-Out-Degree Funnel-Into-Core Attack on $q = 3, \beta = 0$ $H(\pi) \ge \log(3\delta^+ + 1)$):** Run targeted SA over irregular SC `QFree(3)` digraphs ($n = 3d + 2..3d + 15$, $d \in \{3..12\}$) built from a near-tight $(3d+1)$-core of out-degree $d$ plus $1..14$ high-out-degree ($2d..3d$) funnel vertices skewing $\pi$ inside the core.
- **Exact Theorem Targets & Proof Sketches:**
  1. **Formalize/Prove Theorem C3-B2.1 & Theorem C3-B2.2:** Certify the `9135/9152 < 1` all-girth fixed-$\theta = \frac{1}{2}$ `(BIP-ESC-2)` separation (`D73`/`W65`), and prove the 6-line submodular Hamidoune in-atom Rényi-$\infty$ closure for all $\kappa(D) \ge d - 1$ $d$-regular `QFree(3)` digraphs, extending by iterated atom peeling ($A_1^* \subset A_2^* \subset \dots$) to all $d$-regular / weighted-Eulerian cyclic-$I_D$ `QFree(3)` digraphs!
  2. **Close the 3-Layer `QFree(3)` Gap Past `2.7500` Toward `3.0000` (or Prove Stationary-Flux Adaptive `(BIP-ESC-2)` on Prime `QFree(3)`):**
     - If `Test B2-Day1-A` confirms $\sum_v \frac{\pi_v}{d_w^+(v)} \mathcal{E}_{\mathrm{bip}}^{(2)}(v; D, w) \ge 2$ on all `QFree(3)` (`0` violations, unlike `QFree(2)` `W53`!): prove it via `V76` Thm 1B's closed-form $V_{\mathrm{esc}}^{(2)}(v; \theta_v) + (\text{BHI})$ summed against $y_v = \pi_v / d_w^+(v)$ (where $\sum_v y_v(d_w^-(v) - d_w^+(v)) = 0$ cancels global degree asymmetry!).
     - Simultaneously, upgrade `V76` Thm 5C by enforcing **3-partite triangle-freeness** ($y \to z \to x \to y$ forbidden on $I_D(v^*) \times O_D(v^*) \times S_D^-(v^*)$): by Mantel/Motzkin–Straus on the 3-partite graph, high arc density $e_w(S_D^-(v^*), I_D(v^*))$ (needed to make $q_y \approx 1$ in `Thm 5C`) forces sparse $e_w(O_D(v^*), S_D^-(v^*))$, pushing $O_D(z)$ into $R = V \setminus (\{v^*\} \cup O_D(v^*) \cup B_2^-(v^*))$ and lifting $w(R) > 0$!
  3. **Donsker–Varadhan Variational Lower Bound for $q = 3, \beta = 0$ $H(\pi)$** (contingent on `Test B2-Day1-B` survival): Choose reference distribution $s_v \propto ((I + A + A^\top + \alpha N_2^+) y)_v$ in $H(\pi) = -\sum_v \pi_v \log s_v - D_{\mathrm{KL}}(\pi \| s)$ to absorb the `W19` transitive-triangle single-step deficit into the $> 3d + 1$ neighborhood expansion.
- **Explicit Anti-Zeno Guardrails:**
  - **FORBIDDEN:** Fixing $\theta = \frac{1}{2}$ on irregular digraphs (`Thm C3-B2.1` disproved it!).
  - **FORBIDDEN:** Constant-shaving `2.7500 -> 2.77 -> 2.79` via numerical calculus tweaks on $v^*$ alone without using the global `QFree(3)` exclusion across $(I_D, O_D, S_D^-)$ or multi-vertex flux coupling! Either close a structural class to full **`3.0000`** (`LiteralCH3`) or prove the stationary-flux `(BIP-ESC-2)` inequality.

---

### Slot `W15-B3` — Frontier II Gates (`SVB-3` on `QFree(2)` via Sink-Tilted Markov Kernel + All-$n$ `TT-Free` `Conj Slot7-C1` & FAS-Coupled Cyclic `QFree(3)` `PE`)

- **Target Live Gates:** `Capstone.lean` `§5.29` **Live Gate 10 (`LiteralCH3_via_SingleVertexBalance`)**, **Live Gate 8 (`LiteralCH3_and_CH4_via_ParabolicEnvelope`)**, and **Live Gate 9 (`LiteralCH3_via_Mavg3`)**.
- **Day-1 Brutal Kill-Tests:**
  1. **`Test B3-Day1-A` (Dense-3-Cycle `QFree(2)` Kill-Hunt on `(SVB-RELAX)` & `M(3/2)` up to $n = 64$):** Run targeted CP-SAT + 4-/5-orbit $\mathbb{Z}_L$-circulant lift + irregular tournament-blowup SA on **`QFree(2)`** (with dense 3-cycles!) maximizing $\min_{i \in V} R_G(i)$ ($R_G(i) = 4 d_i^+ - 2 d_i^- - n_2^+(i) - n_2^-(i)$). *Falsifiable fork:* Either discover the first `QFree(2)` witness to `(SVB-RELAX)` (proving 3-cycle-freeness `QFree(3)` IS load-bearing for `Live Gate 10`!), OR certify `0` hits across dense 3-cycle regimes and test whether the **Sink-Tilted Markov Kernel Inequality** ($\exists \beta > 0$ making the tilted `Thm 1C` RHS strictly exceed tilted $\bar{\tau}_\beta^+ + \bar{\tau}_\beta^-$) holds on `100%` of strongly connected `QFree(2)` digraphs!
  2. **`Test B3-Day1-B` (Adversarial `10^6:1` QP/Nelder–Mead Attack on `Conj Slot7-C1` Across `TT-Free` Cyclic `QFree(2..4)` up to $n = 40$):** Stress-test $E_{N_2} \ge \sum_{u \to v} w_u w_v p_u q_v$ on irregular bipartite/3-partite/4-partite cyclic `TT-free` graphs (`TwoEar`, `D59` $G_2$, $C_7..C_{19}$ with chords) across $s \in [1 + 10^{-4}, 10^4]$.
- **Exact Theorem Targets & Proof Sketches:**
  1. **Sink-Tilted Markov Kernel Upgrade of `V77` Thm 1C for `Live Gate 10` (`SVB-3` / `(SVB-RELAX)`):**
     Let $Q_\beta(u, v) := \frac{e^{-\beta |O(u) \cap O(v)|}}{Z_\beta(u)} A_{uv}$ with stationary distribution $\pi^{(\beta)}$ and time-reversal $Q_\beta^*$. Prove the exact generalized `Thm 1C` identity for **arbitrary** Markov kernel $Q$ supported on $A$:
     $$\sum_{u \in V} \frac{\pi_u^Q}{d^+(u)}\bigl(\bar{\tau}_Q^+(u) + \bar{\tau}_{Q^*}^-(u) - R_G(u)\bigr) \;\ge\; 3\sum_{v \in V} \pi_v^Q D_{\mathrm{KL}}\!\bigl(Q^*(v, \cdot) \,\big\|\, \mathrm{Unif}_{I(v)}\bigr) \;-\; 4\sum_{u \in V} \pi_u^Q D_{\mathrm{KL}}\!\bigl(Q(u, \cdot) \,\big\|\, \mathrm{Unif}_{O(u)}\bigr)$$
     (derivable by the exact same 4-term $\log$-telescoping as `V77` Thm 1C!), and optimize the tilt $Q(u, v)$ toward the topological sinks of $G[O(u)]$ (or combine with the second-order union lower bound $n_2^+(u) \ge \max_{S \subseteq O(u)} \bigl(\sum_{v \in S} |O(v)\setminus O(u)| - \sum_{\{v, v'\} \subseteq S} |O(v)\cap O(v')\setminus O(u)|\bigr)$) to force an outright contradiction on `(SVB-RELAX)`!
  2. **Unconditional All-$n$ Proof of `Conj Slot7-C1` ($\implies$ Full `PE` on ALL Weighted `TT-Free` Cyclic Digraphs & ALL Weighted $C_L$, $\forall L \ge 4$!):**
     On any `TT-free` digraph $(D, w)$, write $a_{uxv} := w_u w_v$ on 2-paths $u \to x \to v$? Better: assign each $(u, v) \in N_2(D)$ fractionally across its intermediate relays $X(u, v) := O(u) \cap I(v) \ne \emptyset$ via weights $\theta_{u, x, v} > 0$ ($\sum_{x \in X(u,v)} \theta_{u, x, v} = 1$), so $E_{N_2} = \sum_{x \in V} \sum_{u \in I(x), v \in O(x)} \theta_{u, x, v} w_u w_v$. Notice that at every relay $x$, $\sum_{u \in I(x)} w_u = d_x^-$ and $\sum_{v \in O(x)} w_v = d_x^+$, while $L_u \ge d_u^- + \frac{s-1}{2}\sum_{v} (\sum_x \theta_{u,x,v}) w_v$ and $L_x \ge d_x^- + \dots$! Applying AM–GM / Cauchy–Schwarz vertex-by-vertex at the relay $x$ bounds $\sum_{x \to v} w_x w_v p_x q_v \le E_{N_2}$ for **all $n$ and all $s \ge 1$**, immediately closing Full `PE` ($\theta \in [-2, 2]$) on **every** weighted $C_L$ ($L \ge 4$, leapfrogging `Theorem C3-B3.1`'s $L = 7$ single-ramp wall!) and every weighted `TT-free` cyclic `QFree(4)` digraph!
  3. **FAS-Coupled Cyclic `QFree(3)` `PE` Transfer (`Live Gate 8`):** Combine `V77` Thm 2A's zero-$N_2$-loss FAS-opening decomposition $\Phi_s(\gamma; D, w) = \Phi_s(\gamma; D_0, w) + \sum_{(u,v) \in F} w_u w_v(s\gamma_u - \gamma_v) - \frac{s-1}{2}\sum_{(i,j) \in N_2^{\mathrm{new}}} w_i w_j(\gamma_i + \gamma_j)$ with median-order span $\pi(u) - \pi(v) \ge 3$ to close bounded-FAS / disjoint-backward-arc cyclic `QFree(3)` digraphs for arbitrary $10^6:1$ weights.
- **Explicit Anti-Zeno Guardrails:**
  - **FORBIDDEN:** Cycle-by-cycle single-ramp `PE` proofs ($C_6$, then $C_7$, then $C_8$, ...) — **permanently blocked at $C_7$ by `Theorem C3-B3.1` (`+179,143,317,486 > 0`)**! Prove weighted $C_6$ only as a 6-line corollary if desired, and attack **all-$L$ / all-`TT-free` at once** via `Conj Slot7-C1`!
  - **FORBIDDEN:** Brute-force CP-SAT $n$-climbing ($n \le 9 \to n \le 10$) on `SVB-3`; CP-SAT on Day 1 is strictly a **falsification probe on `QFree(2)`** (`3`-cycles allowed) before proving the all-$n$ Sink-Tilted Markov / Union-Overlap theorem.

---

## Deterministic Verification Replay

```powershell
python -u -B -W error c:\Users\briel\OneDrive\Documents\lean-ch\research\dag_ch\cycle3_carbon_uniftwin_and_ch3\verify_cycle3_carbon_b.py
```
Expected output: `ALL CYCLE 3 CARBON B VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS).` (~16s runtime, zero `__pycache__/`).
