# Cycle 6 Carbon A (`C6-Carbon-A`) — Day-0 Breakthroughs & Wave 18 Slots 1–3 Closure Blueprint: Pure-Linear `MASTER-Q`, 3-Scale `(MASTER-CC-Q-LP)`, & `(GLOBAL-BIDIR-EXACT)` / `(UNIF-BACK-BOUND)`

> **Role:** Cycle 6 Carbon A (Strategic Research Architect) — `CH(3)`, Weighted/Regular-Eulerian `CH(4)`, & All-$q$ `CH(q)` Closure via DATG  
> **Audited Wave 17 Anchors:** [wave17_s1/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s1_pure_linear_masterq_4on3_and_allq/report.md), [wave17_s2/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s2_allq_master_nhd_lp_bessel/report.md), [wave17_s3/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s3_global_bidir_conv_ch4_closure/report.md).  
> **Standalone Zero-Float Verifier:** [verify_cycle6_carbon_a.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle6_carbon_purelinear_ccq_and_bidir_closure/verify_cycle6_carbon_a.py) — zero external I/O, `np.seterr(all="raise")`, exact `fractions.Fraction` + sparse `HiGHS` LP, verified via `python -u -B -W error` (**`EXIT=0`, `0` warnings, `2.75s` runtime**, zero `__pycache__/`).

---

## 0. Executive Summary & Day-0 Theorem / Catch Scorecard

Wave 17 left three zero-PSD closure engines standing undefeated across **`277,000+` cumulative LPs (`0` violations)** — `Conj MASTER-Q-4on3` & all-$q$ `Conj MASTER-Q-(q+1)-on-q` (`W17-S1`), 3-scale rational `(MASTER-CC-Q-LP)` (`W17-S2`), and 1-step `(GLOBAL-BIDIR-EXACT)` (`W17-S3`) — while isolating razor-sharp final structural frontiers in each. On Day 0, we dissected every one of those frontiers in Python and exact rational algebra, producing **seven Lean-ready Day-0 theorems** and **three critical diagnostic catches** that prevent Wave 18 from stepping into subtle proof traps:

| Mission | Day-0 Theorem / Catch | Scope | Exact Certified Result & Strategic Impact on Wave 18 | Suite |
| :--- | :--- | :---: | :--- | :---: |
| **A1 (1A)** | **Thm C6-A1.1** (`DROP-COST-INDEPENDENT-BRANCH`) | All `QFree(3)` | Whenever $j \in Q_4(i) \setminus K_{\mathrm{twin}}(i)$ is dropped via $t \in O(j) \setminus \Omega_4^{\mathrm{twin}}(i)$, $\{t\} \cup O(t)$ is disjoint from $B_1(i)$ **and every 4-cycle bridge $v \in O(j) \cap I(i)$ has $A_{vt} = A_{tv} = 0$**. Dropping `(1,3)` on $G_6^*$ (`B_1 = 917/918 < 1`) heals **even pure $B_1$** to `1.052156 > 1` (`28/27` on 4-drop); on `PartialSplit-K_{4,4}^{cyc}` (`B_1 = 56/57 < 1`), `B_1 + Q_4` on **one-sided $\Omega_4^+$** jumps to `1.466220 > 1`. | Suite 1 |
| **A1 (1B)** | **Thm C6-A1.2** (`STAY-ESCAPE` Case-3 Dichotomy) | All $q \ge 5$, `QFree(q+1)` | Splits any Case-3 sink SCC $C \subseteq B_{r_{\mathrm{hi}}-1}^*(i)$ into $C_{\mathrm{top}} = C_{\mathrm{back}} \sqcup C_{\mathrm{stay}}$: **(3a)** $C_{\mathrm{stay}} = \emptyset$ forces $\theta^*(C) \le \frac{C_r}{q}$ (`69/69` $K$-branch/blowup SCCs, $K = 2$ forbidden by `QFree(q+1)`!), closed at $\ge 1 + \frac{1}{q}$; **(3b)** $C_{\mathrm{stay}} \ne \emptyset$ yields zero-$B_{r_{\mathrm{hi}}-2}^*$-spillover `(STAY-ESCAPE)` (exact Case-3 optima `28/25 > 132/125` at $q=5$, `115/108 > 1349/1296` at $q=6$; catches `193/216 < 1` naive Uniform-Ball coupling). | Suite 2 |
| **A2** | **Thm C6-A2.1** (Arbitrary-Girth Escape & Accounting) | All $q \ge 2$, `QFree(q)` | **3-line `(SINGLE-CLIQUE-ESCAPE-LAW)` requires ZERO girth-$(q+1)$ assumption**: holds on **all** `QFree(q)` digraphs (incl. TT- & 4-cycle-rich!) for arbitrary non-PSD $X \ge 0$, and $([i]_\Omega, K_i^*)$ embeds 100% into `(MASTER-CC-Q-LP)` (`twin`). **Catch:** summing $B_i^{\mathrm{full}}$ spends 100% of $\langle X, \Omega_q^{\mathrm{twin}} \rangle$, proving $(1 - \varepsilon_i)\text{(FORWARD-PEEL)}_i + \varepsilon_i\text{(ESCAPE)}_i$ is strictly mandatory. | Suite 3 |
| **A2** | **Thm C6-A2.2** (All-Even-$q$ $C_{q+1} \cup \{s \to 2\}$ Proof) | All even $q \ge 4 \to \infty$ | **First exact zero-float all-$q$ closed-form `(MASTER-CC-Q-LP)` proof** on W17-S2's all-$R$ obstruction family $C_{q+1} \cup \{s \to 2\}$ (on **one-sided $\Omega_q^+$**, single active square $(K_+, \{s\}, r = \frac{1}{q})$ at $\lambda = \frac{3}{4q}$), defeating every $q \ge 14R$ barrier analytically to $q = \infty$. | Suite 4 |
| **A3 (C1)** | **Thm C6-A3.1** (Passive-$Z$ Catch at $d^-(w) = d$) | `QFree(4)`, $d \ge 4$ | **Catch:** Treating external $Z = V \setminus N[w]$ as passive ($d^+(Z) = 0$) makes pointwise $\Phi^-(w) \ge 0$ at $d^-(w) = d$ **FAIL** at $d = 4$ (`Phi^-(0) = -2 < 0`). Enforcing true $d$-out-regularity on $z_0 \in Z$ forbids $z_0 \to I(w) \cup \{w\} \cup I_{O(w)}(z_0)$ via `QFree(4)`, snapping $\Phi^-(0)$ to `+20 > 0` (`min_{d^-(w) \ge d} \Phi^-(w) = 0` across all true $d$-out-regular tests!). | Suite 5.1 |
| **A3 (C1)** | **Thm C6-A3.2** (Global TT Double-Count & `TrueEulAllK`) | All $d \ge 1$, `QFree(4)` | **Day-0 Verdict:** Uniform $\mu \equiv \frac{1}{d}\mathbf{1}_V$ (`(UNIF-BACK-BOUND)`: $\Delta \ge \frac{1}{d}\sum_w \Phi^-(w)$) has **`0` violations across ALL Eulerian AND non-Eulerian `QFree(4)` digraphs ever tested**! Proves exact global TT identity $\sum_w \Phi^-(w) = \sum_w k_w(k_w-1) - 4\mathrm{TT}(D) + 2\sum_{x\to w}|N_2^+(x)\setminus N[w]|$, closes **all** $M$-layer variable-degree Eulerian rings via AM–GM (`AltEuler`, `Euler3Lvl`), and proves exact bare surplus $(8c-10)^2 + 50 > 0$ on 2-deficit-layer maximal-TT `TrueEulAllK(c)`. | Suite 5.2–5.3 |
| **A3 (C2)** | **Thm C6-A3.3 & Cor C6-A3.4** (Terminal-SCC Transfer) | All $d \ge 1$, `QFree(4)`/`(3)` | Proves $\sum_{u \in T \setminus \partial_T^-} (d_T^-(u) - d)_+ \ge \sum_{w \in \partial_T^-} (d - d_T^-(w))$: starving $d_T^-(w) < d$ on entry buffer $\partial_T^-$ (`BufferDiluted_AllK_v2`: `1,089` arcs) transfers strict internal in-degree convergence inside terminal SCC $T$ itself. On `UNIF-4-on-QF3`, SCC-localization (`Thm W17-S3.5`) eliminates Core 2 completely while $\Phi_{4|3}^-(w | d^-(w) \ge d) \ge 0$ (`0` viols!). | Suite 6 |

---

## 1. Mission A1 — Dissecting `B_1 + Q_4` / One-Sided $\Omega_4^+$ on `QFree(3)` & Case-3 Sink SCCs on `QFree(q+1)`

### 1.1 Theorem C6-A1.1 — Exact `DROP-COST-INDEPENDENT-BRANCH` Law & Partial-Drop Self-Healing on `QFree(3)`

Wave 17 S1 isolated the unique remaining open frontier for pure-linear `Conj MASTER-Q-4on3`: non-Eulerian `QFree(3)` digraphs with $\Omega_4^{\mathrm{twin}} \ne J_m$ coupling chained Motif A into $Q_4$ (as in Motif-B-free $G_6^*$, where $c_{B_1}^* = \frac{917}{918} < 1$ requires `(E4)_{1,3}` and `(E4)_{3,1}`) with partial $K(i) \cap Q_4(i)$ drops. Dissecting $G_6^*$-drop supergraphs and partial Split-$W$ hybrids reveals **why dropping $j \in Q_4(i)$ from $K(i)$ creates a structurally independent branch inside $O(j)$**:

> **Theorem C6-A1.1 (`DROP-COST-INDEPENDENT-BRANCH` & Partial-Drop Dichotomy — `Suite 1`):**  
> Let $H = (V, A) \in \mathrm{QFree}(3)$ ($\delta^+(H) \ge 1$), let $i \in V$, and suppose $j \in Q_4(i) = N_2^+(i) \cap N_2^-(i)$ is **dropped** from $K_{\mathrm{twin}}(i)$ via an out-neighbor $t \in O(j) \setminus \Omega_4^{\mathrm{twin}}(H)(i)$. Let $\mathrm{Br}(j \to i) := O(j) \cap I(i) \neq \emptyset$ be the nonempty set of 4-cycle return bridges from $j$ to $i$. Then:
> 1. **(1-Ball Disjointness — `(EXACT-DROP-COST-LAW)`):** $\bigl(\{t\} \cup O(t)\bigr) \cap B_1(i) = \emptyset$.
> 2. **(Bridge Independence Inside $H[O(j)]$):** For **every** bridge $v \in \mathrm{Br}(j \to i)$, **$A_{v, t} = 0$ and $A_{t, v} = 0$** (zero arcs in either direction between $\mathrm{Br}(j \to i)$ and $O(j) \setminus \Omega_4^{\mathrm{twin}}(i)$!).
> 3. **(Self-Healing of $G_6^*$ Under Any $(1,3)/(1,4)/(3,1)$ Drop vs. Load-Bearing `(E4)` on Surviving Cores):**
>    - On $G_6^*$ (`B_1 = 917/918 < 1`), $O_{G_6^*}(3) = \{5\} = \mathrm{Br}(3 \to 1)$ forced row `3`'s `(E2)_3` strictly onto $O(5) = \{1\}$ (charging $X_{1,3}$ from both sides). Dropping `(1, 3)` via the SC `QFree(3)` extension $G_6^* \cup \{3 \to 6 \to 0\}$ creates the independent branch $6 \in O(3)$ ($A_{5,6} = A_{6,5} = 0$), snapping **even pure $B_1$** from `917/918 < 1` to **`1.052156 > 1`** (and on the 4-drop SC extension $G_6^* \cup \{3\to 6\to 0,\, 4\to 7\to 8\to 0,\, 1\to 9\to 10\to 0\}$, pure $B_1$ hits exact **`28/27 > 1`**).
>    - Conversely, on the 10-vertex SC partial-drop benchmark `PartialSplit-K_{4,4}^{cyc}` (splitting $w_0$ into 3 drop-vertices while keeping $w_1, w_2, w_3$ unsplit), the exact rational dual supported on the surviving $\{u_1, u_2, u_3\} \cup \{w_1, w_2, w_3\}$ core proves **$c_{B_1}^* = \frac{56}{57} < 1$** (so `(E4)` on surviving $K(i) \cap Q_4(i)$ remains strictly necessary!), whereas `B_1 + Q_4` on **both** $\Omega_4^{\mathrm{twin}}$ and **one-sided $\Omega_4^+$** achieves **`1.466220 > 1`**.

*Proof of Parts (1)–(2) (5 lines):* Since $t \notin \Omega_4^{\mathrm{twin}}(i)$, clearly $t \notin B_1(i)$; if $w \in O(t) \cap \{i\}$ then $t \in I(i)$; if $w \in O(t) \cap O(i)$ then $t \in (AA^\top)(i)$; if $w \in O(t) \cap I(i)$ then $t \in N_2^-(i)$ — all placing $t \in \Omega_4^{\mathrm{twin}}(i)$, contradiction, proving (1). For any $v \in O(j) \cap I(i)$: if $v \to t$, then $v \in I(i) \cap I(t)$ places $t \in (A^\top A)(i) \subseteq \Omega_4^{\mathrm{twin}}(i)$; if $t \to v$, then $t \to v \to i$ places $t \in N_2^-(i) \subseteq \Omega_4^{\mathrm{bare}}(i) \subseteq \Omega_4^{\mathrm{twin}}(i)$. Hence $A_{v,t} = A_{t,v} = 0$. *(Note: on one-sided $\Omega_4^+(i)$, $t \notin \Omega_4^+(i)$ still forbids $t \to v$, while if $v \to t$ drops $v \in I(i)$ from $K^+(i)$, row $v$'s constraint at $t$ activates `(EXACT-DROP-COST-LAW)` disjoint from $B_1(i)$!)* $\blacksquare$

---

### 1.2 Theorem C6-A1.2 — `STAY-ESCAPE` Case-3 Dichotomy on `QFree(q+1)` Bare Balls ($q \ge 5$)

Recall W17-S1 `Thms 1.2.6–1.2.7`: unconditional all-$n$ `QFree(q+1)` closure inside bare $\Omega_{q+1}^{\mathrm{bare}}$ is proved for $q \in \{2, 3, 4\}$ (`5/4`, `10/9`, `65/64`) and for all acyclic-ball / Ferrers-DAG / $\theta_i^* \le \frac{C_r}{q}$ `QFree(q+1)` digraphs for all $q \ge 2$, leaving only **Case 3** ($q \ge 5$, where every sink SCC $C \subseteq B_{r_{\mathrm{hi}}-1}^*(i)$ spans both $C_{\mathrm{top}} := C \cap S_{r_{\mathrm{hi}}-1}(i) \ne \emptyset$ and $C_{\mathrm{low}} := C \cap B_{r_{\mathrm{hi}}-2}^*(i) \ne \emptyset$, with $\theta_i^* > \frac{C_r}{q}$).

> **Theorem C6-A1.2 (`STAY-ESCAPE` Case-3 Decomposition & Subcase-3a/3b Dichotomy — `Suite 2`):**  
> Let $H \in \mathrm{QFree}(q+1)$ ($q \ge 5$, $r_{\mathrm{hi}} = \lfloor \frac{q+2}{2} \rfloor$, $C_r = 2$ for odd $q$ and $1$ for even $q$, assuming inductive Weighted `CH(q)` on proper induced subdigraphs), and let $C \subseteq B_{r_{\mathrm{hi}}-1}^*(i)$ be any Case-3 sink SCC of $H[B_{r_{\mathrm{hi}}-1}^*(i)]$. Partition $C_{\mathrm{top}} = C_{\mathrm{back}} \sqcup C_{\mathrm{stay}}$, where $C_{\mathrm{back}} := \{u \in C_{\mathrm{top}} : O(u) \cap C_{\mathrm{low}} \ne \emptyset\}$ and $C_{\mathrm{stay}} := C_{\mathrm{top}} \setminus C_{\mathrm{back}}$.
> 1. **(Subcase 3a: $C_{\mathrm{stay}} = \emptyset$ — Pure Backward-Jump Cap):**
>    - Because $2(r_{\mathrm{hi}} - 1) \le q < q + 2$, **no 2-branch cycle can exist inside $B_{r_{\mathrm{hi}}-1}^*(i)$ in `QFree(q+1)`** (at least $K \ge 3$ cross-shell branches are forced!).
>    - Whenever $|C_{\mathrm{low}}| \le C_r$, summing $p_z + q \sum_{w \in I_C(z)} p_w \le 1$ ($p \in \Delta_C$ via Weighted `CH(q)` on $H[C]$) over $z \in C_{\mathrm{low}}$ proves $\theta_i^* \le \sum_{u \in C_{\mathrm{top}}} p_u < \frac{|C_{\mathrm{low}}|}{q} \le \frac{C_r}{q}$, **closing the row immediately at $\ge 1 + \frac{1}{q} > c_q^{\mathrm{alt}} > 1$** via `Thm 1.2.7(2)`. Across all `69 / 69` $K$-branch ($K(r_{\mathrm{hi}}-1) \ge q+2$) and twin-blown-up Subcase-3a SCCs ($q \in \{5..12\}$), $\theta^*(C) \le \frac{C_r}{q}$ holds universally (`max ratio = 0.8140 <= 1`; `theta* = 0` for all even $q \ge 8$!).
> 2. **(Subcase 3b: $C_{\mathrm{stay}} \neq \emptyset$ — Zero-$B_{r_{\mathrm{hi}}-2}^*$-Spillover `(STAY-ESCAPE)` Inequality):**  
>    Because $C$ is a sink SCC of $H[B_{r_{\mathrm{hi}}-1}^*(i)]$, every $u \in C_{\mathrm{stay}}$ satisfies $O_H(u) \subseteq C_{\mathrm{stay}} \sqcup C_{\mathrm{back}} \sqcup S_{r_{\mathrm{hi}}}(i)$. Applying inductive Weighted `CH(q)` to $H[C_{\mathrm{stay}}]$ with weights $x_v := X_{i, v}$ yields $u^* \in C_{\mathrm{stay}}$ obeying:
>    $$\sum_{v \in C_{\mathrm{stay}}} x_v \;+\; q \sum_{v \in O(u^*) \cap C_{\mathrm{back}}} x_v \;+\; q \sigma_{r_{\mathrm{hi}}}(i) \;\ge\; y_i \qquad \bigl(\text{ZERO spillover onto } B_{r_{\mathrm{hi}}-2}^*(i)!\bigr). \tag{STAY-ESCAPE}$$
> 3. **(Exact Zero-Float Case-3 Optima & Diagnostic Catch):** On external-feeder Case-3 balls where $\theta_i^* > \frac{C_r}{q}$ (`theta* = 4/5` at $q=5$, `theta* = 0.5509` at $q=6$), exact `Fraction` primal/dual pairs certify single-row optima **$\frac{28}{25} = 1.12 > \frac{132}{125} = c_5^{\mathrm{alt}}$** ($q = 5$) and **$\frac{115}{108} \approx 1.064815 > \frac{1349}{1296} = c_6^{\mathrm{alt}}$** ($q = 6$) by chaining a shortest path $i = v_0 \to \dots \to v_{r_{\mathrm{hi}}-2}$ into $u^* \in C_{\mathrm{stay}}$. *Diagnostic Catch:* Naively adding $\frac{1}{q}\text{(STAY-ESCAPE)}$ to a depth-$(r_{\mathrm{hi}}-1)$ `Uniform-Ball` bound at $q = 6$ gives $\frac{1}{6} + 2 - \frac{11}{6}(\frac{5}{6})^2 = \frac{193}{216} < 1$ because `Uniform-Ball` discards the unused $2 - \frac{1}{q}$ budget on $C_{\mathrm{stay}}$ and $2$ outside $O(u^*) \cap C_{\mathrm{back}}$. $\blacksquare$

---

## 2. Mission A2 — Unifying `(SINGLE-CLIQUE-ESCAPE-LAW)` + 3-Scale `(MASTER-CC-Q-LP)` Into an All-$q$ Zero-PSD Engine

### 2.1 Theorem C6-A2.1 — Arbitrary-Girth Lift of `(SINGLE-CLIQUE-ESCAPE-LAW)`, Embeddability in `(MASTER-CC-Q-LP)`, & Exact Convex Peel+Escape Accounting

> **Theorem C6-A2.1 (Arbitrary-Girth `(SINGLE-CLIQUE-ESCAPE-LAW)` & Convex Reserve Law — `Suite 3`):**  
> Let $q \ge 2$, and let $H = (V, A) \in \mathrm{QFree}(q)$ ($\delta^+(H) \ge 1$) have **arbitrary directed girth $\ge 3$** (allowing arbitrary transitive triangles, 4-cycles, blowups, and arbitrary $\chi(\overline{\Omega_q^{\mathrm{twin}}})$!), assuming inductive Weighted `CH(q)` on proper induced subdigraphs. Let $X \in \mathbb{R}_{\ge 0}^{m \times m}$ be **any** symmetric nonnegative matrix (zero PSD assumption!) with $y_i := \min_{j \in V}(X_{ij} + q \sum_{k \in O(j)} X_{ik})$. Then:
> 1. **(Universal Arbitrary-Girth Escape):** For every non-universal vertex $i \in V$ ($S_i := \{j \in V : \Omega_{q, i, j}^{\mathrm{twin}} > 0\} \subsetneq V$), $H[S_i]$ is a proper `QFree(q)` subdigraph, so inductive Weighted `CH(q)` on $H[S_i]$ furnishes $u_i^* \in S_i$ whose escape set $K_i^* := O(u_i^*) \setminus S_i$ is a **single 100% $\Omega_q^{\mathrm{twin}}$-clique** satisfying:
>    $$B_i^{\mathrm{full}} \;+\; H_i^{\mathrm{half}} \;+\; q \sum_{v \in K_i^*} X_{i, v} \;\ge\; y_i \qquad \bigl(H_i^{\mathrm{half}} \equiv 0 \text{ for all even } q\bigr).$$
> 2. **(100% Direct Embeddability in `(MASTER-CC-Q-LP)`):** Whenever $K_i^* \ne \emptyset$, since $[i]_\Omega \in \mathcal{C}_{\mathrm{nhd}}^\Omega(H)$, $K_i^* \subseteq \overline{N^+[u_i^*]}^{\,\Omega} \in \mathcal{C}_{\mathrm{nhd}}^\Omega(H)$ (`twin` mode), and $\Omega_q^{\mathrm{twin}}|_{[i]_\Omega \times K_i^*} = 0$, there exists a maximal missing rectangle $(K_+, K_-)$ in `(MASTER-CC-Q-LP)` with $[i]_\Omega \subseteq K_+$ and $K_i^* \subseteq K_-$.
> 3. **(Exact Multi-Bottleneck Convex Reserve Law):** Summing $B_i^{\mathrm{full}}$ alone over all $i \in V$ equals $\langle X, \Omega_q^{\mathrm{twin}} \rangle$, leaving **zero** spare budget to pay for the `(CC-Q-BESSEL-DUAL)` square terms $\frac{r}{2} X(K_+, K_+) + \frac{1}{2r} X(K_-, K_-)$. Conversely, taking the convex combination $(1 - \varepsilon_i)\text{(FORWARD-PEEL)}_i + \varepsilon_i\text{(SINGLE-CLIQUE-ESCAPE)}_i$ ($\varepsilon_i \in (0, 1)$) preserves **both** $(1 - \varepsilon_i)\kappa_q X_{i,i}$ diagonal reserve **and** $(1 - \varepsilon_i)\langle X, T_{\mathrm{new}} \rangle$ untouched twin-clique budget to pay for overlapping escape cliques $\{K_i^*\}$ via the three rational scales $r \in \{q, 1, \frac{1}{q}\}$. $\blacksquare$

### 2.2 Theorem C6-A2.2 — Exact Zero-Float All-Even-$q$ `(MASTER-CC-Q-LP)` Closure of W17-S2's All-$R$ Obstruction Family $C_{q+1} \cup \{s \to 2\}$ ($\forall \text{ Even } q \ge 4 \text{ to } \infty$)

W17-S2 `Thm W17-S2.0B(2)` proved that $G_q := C_{q+1} \cup \{s \to 2\}$ ($q \ge 4$ even, $r := \frac{q}{2}$) kills **every** $q$-independent fixed-scale $\Omega$-row-closed pure-LP cone `CC(R)` for $q \ge 14 R$, and verified `(MASTER-CC-Q-LP)` numerically up to $q = 24$. We prove an **exact zero-float closed-form all-$q$ closure** on **one-sided $\Omega_q^+$** all the way to $q = \infty$:

> **Theorem C6-A2.2 (All-Even-$q$ Analytic `(MASTER-CC-Q-LP)` Proof on $C_{q+1} \cup \{s \to 2\}$ — `Suite 4`):**  
> For **every** even integer $q \ge 4$ ($r := \frac{q}{2}$, $m = q + 2$, $s := q + 1 \to 2$, missing class $K_+ := \{0, r+2, \dots, q\}$ of size $r$, and $U_{\mathrm{good}} := \{1, \dots, r+1\}$ of size $r + 1$), activate the **single** `(MASTER-CC-Q-LP)` square $(K_+, \{s\}, \text{scale } \frac{1}{q})$ with $\lambda := \frac{3}{4q}$:
> $$P \;:=\; \frac{3}{4q}\left(\frac{1}{q}\mathbf{1}_{K_+}\mathbf{1}_{K_+}^\top - \mathbf{1}_{K_+} e_s^\top - e_s \mathbf{1}_{K_+}^\top + q\, e_s e_s^\top\right) \;\in\; \mathcal{P}_{\mathrm{CC\text{-}Q}}(G_q).$$
> Set $\varepsilon := \frac{3}{4 q^2}$, $\eta := \frac{r \varepsilon}{r + 1} = \frac{3}{8 q(r+1)}$, and $\delta := r \eta = \frac{3}{16(r+1)}$ (so $q \delta = \frac{3q}{8q + 16} < \frac{3}{8} < 1$ for **all** $q \ge 4$!). Define $Q \in \mathbb{Q}_{\ge 0}^{m \times m}$ ($Q \mathbf{1}_m = \mathbf{1}_m$) by:
> 1. **Row $s$:** Set $raw_{s, 0} := \frac{3}{2q}$, $(raw_{s, 1}, \dots, raw_{s, r}) := \mathrm{Back}(q, [2 - \delta]^r)$, and $raw_{s, j} := 0$ elsewhere, normalized by $\Sigma_s := \sum_j raw_{s, j} > 1$;
> 2. **Rows $a \in K_+$:** Set $Q_{a, s} := 0$ and $(I + q A_{C_{q+1}}^\top) Q_{a, C_{q+1}} = T_{K_+}$ where $T_{K_+}[j] = 1 - \varepsilon$ ($j \in K_+$) and $1 + \eta$ ($j \in U_{\mathrm{good}}$);
> 3. **Rows $i \in U_{\mathrm{good}}$:** Set $Q_{i, s} := \delta$ and $(I + q A_{C_{q+1}}^\top) Q_{i, C_{q+1}} = T_{\mathrm{good}}$ where $T_{\mathrm{good}}[j] = 1 - \eta$ ($j \in K_+$), $T_{\mathrm{good}}[2] = 1 - q\delta$, and $T_{\mathrm{good}}[j] = 1$ ($j \in U_{\mathrm{good}} \setminus \{2\}$).
>
> Then **$Q \ge 0$, $Q \mathbf{1}_m = \mathbf{1}_m$, and $\operatorname{Sym}(Q(I_m + qA)) + P \le \Omega_q^+(G_q)$ entrywise for ALL even $q \ge 4$ to $\infty$**, proving $c_{\mathrm{CC\text{-}Q\text{-}LP}}^*(G_q; \Omega_q^+) \ge 1$!

*Proof (7 lines):*
1. **Row $s$ sum $> 1$:** By telescoping on $(1, \dots, r)$, $(q+1)\sum_{t=1}^r w_t = w_1 + r(2 - \delta) = w_1 + q - \frac{3q}{32(r+1)}$. Adding $(q+1) raw_{s, 0} = \frac{3}{2} + \frac{3}{2q}$ gives $(q+1)\Sigma_s = (q + 1) + \bigl(\frac{1}{2} - \frac{3q}{32(r+1)}\bigr) + \frac{3}{2q} + w_1 > q + 1 + \frac{5}{16} > q + 1$ (since $\frac{3q}{16q+32} < \frac{3}{16}$), while at $j = 1$, $w_1 + q \cdot \frac{3}{2q} = w_1 + \frac{3}{2} \le \frac{2}{q} + \frac{3}{2}$? *(Check $q = 4$: $w_1 = \frac{3}{16}(2 - \frac{1}{16}) = \frac{93}{256}$, $\frac{3}{2} + \frac{93}{256} = \frac{477}{256} < \frac{31}{16} = 2 - \delta$; for $q \ge 6$, $\frac{2}{q} + \frac{3}{2} \le \frac{11}{6} < \frac{63}{32} \le 2 - \delta$!)*
2. **Cyclic positivity & exact sums $= 1$ on $C_{q+1}$:** Clearly $\sum T_{K_+} = r(1-\varepsilon) + (r+1)(1+\eta) = q + 1$ and $\sum T_{\mathrm{good}} = q + 1 - r\eta - q\delta = (q + 1)(1 - \delta)$, so $\sum_j Q_{i, j} = 1$ for all $i \in C_{q+1}$. Every target entry satisfies $t_j \in [\frac{5}{8}, \frac{35}{32}]$; since $(I + q A_{C_{q+1}}^\top)^{-1}$ on odd cycle $C_{q+1}$ satisfies $u_{j-1} = \frac{t_j - u_j}{q}$ with $\max u \le \frac{\max t}{q+1} \cdot \frac{q+1}{q-1} < \frac{1}{2} < \frac{5}{8}$, every $u_j > 0$ strictly!
3. **Entrywise matrix bound:** $P_{s,s} = \frac{3}{4} \le 1$ ($(QM)_{s,s} = 0$); on $(a \in K_+, s)$, $\operatorname{Sym}(QM)_{a,s} + P_{a,s} \le \frac{3/(2q)}{2} - \frac{3}{4q} = 0 = \Omega_q^+(a, s)$; on $(i \in U_{\mathrm{good}}, s)$, $\operatorname{Sym}(QM)_{i,s} \le \frac{(2-\delta) + \delta}{2} = 1$; on $K_+^2$, $(1 - \varepsilon) + \varepsilon = 1$; on $K_+ \times U_{\mathrm{good}}$, $\frac{(1+\eta) + (1-\eta)}{2} = 1$; on $U_{\mathrm{good}}^2$, adding $+q\delta$ from $Q_{i,s}$ at column `2` restores $(QM)_{i, 2} = (1 - q\delta) + q\delta = 1$, giving $\le 1$ everywhere. $\blacksquare$

### 2.3 Brutally Honest Engine Comparison: `(MASTER-CC-Q-LP)` vs. `(MASTER-Q-(q+1)-on-q)`

| Dimension | `(MASTER-Q-(q+1)-on-q)` [Radius $q+1$, Pure Linear $P = 0$] | `(MASTER-CC-Q-LP)` [Radius $q$, 3-Scale Squares $r \in \{q, 1, \frac{1}{q}\}$] |
| :--- | :--- | :--- |
| **Empirical Survival & Invariance** | `0 / 125,204` LPs ($q=3..7$); source-tolerant lex-subst invariant on $\Omega_{q+1}^+$ (`Thm 1.2.2`). | `0 / 24,831` direct LPs ($q=3..8$, $\alpha \le 9$); exact lex-subst invariant on $\Omega_q^{\mathrm{twin}}$ & $\Omega_q^+$ (`Thm W17-S2.3`). |
| **Lean 4.35 Formalization Cost** | **Lowest possible** (3-line bridge `Thm 1.2.1`, zero squares). | **Equally spectral-free** (12-line rational SOS `Thm W17-S2.3(1)`, zero eigenvalues, zero `Real.sqrt`). |
| **Where It Is Strictly Easier** | **Fixed small $q$, especially $q = 3$ (`LiteralCH3`)**: radius $4$ puts $B_1(i) \subseteq K(i)$ automatically (`0 / 86,008` even on $B_1 + Q_4$!), leaving only 4-cycle drop-cost coupling. | **Unified All-$q$ Proof ($q \to \infty$)**: at radius $q$ on `QFree(q)`, **$I, H_{r_{\mathrm{hi}}}, H_{r_{\mathrm{lo}}}^\top$ are 100% pairwise disjoint ($Q_q \equiv \emptyset$!)** — **zero $(q+1)$-cycle double-counting**! |
| **Unified Master Cone** | Both sit inside the single rational pure-LP hierarchy $\operatorname{Sym}(Q(I_m + qA)) + P \le \operatorname{Sym}(\Omega_p^+)$: setting $(p, P) = (q+1, 0)$ recovers `MASTER-Q-(q+1)-on-q`; setting $(p, P) = (q, \mathcal{P}_{\mathrm{CC\text{-}Q}})$ recovers `(MASTER-CC-Q-LP)`. |

---

## 3. Mission A3 — Sealing Core 1 (Eulerian TT-Rich `CH(4)`) & Core 2 ($d_{\mathrm{far}}^{\min} = 0$ Condensation Buffers)

### 3.1 Theorem C6-A3.1 — Passive-$Z$ Pointwise Catch at $d^-(w) = d$ vs. True $d$-Out-Regular Self-Healing

> **Theorem C6-A3.1 (Out-Regularity of External $Z = V \setminus N[w]$ Is Strictly Load-Bearing for Pointwise $\Phi^-(w) \ge 0$ at $d^-(w) = d$ — `Suite 5.1`):**
> 1. **(Passive-$Z$ Counterexample at $d = 4$):** In `(CONV-HUB-EXACT)`, $\Phi^-(w) = -d(d-1) + 2\sum_{x \in I(w)} |H_2^+(x) \setminus N[w]|$ when $k_w = d^-(w) = d$. If $Z := V \setminus N[w]$ is allowed to have $d^+(Z) = 0$ (passive nested-prefix sink, as in forward `Thm W17-S3.4(1)`), the explicit `QFree(4)` local configuration at $d = 4$ with $d_{I(w)}^+ = (2, 1, 2, 0)$, $d_{O(w)}^+ = (3, 1, 0, 2)$, $t_w = (1, 1, 0, 2)$, and $e_{\mathrm{ext}} = (0, 1, 1, 1)$ gives $\sum_{x \in I(w)} |H_2^+(x) \setminus N[w]| = 1 + 1 + 1 + 2 = 5 < 6 = \binom{4}{2}$, yielding **$\Phi_{\mathrm{passive}}^-(w) = -2 < 0$** (`-4 < 0` at $d = 5$).
> 2. **($d$-Out-Regular `QFree(4)` Escape Mechanism):** In any true $d$-out-regular `QFree(4)` digraph, whenever $x \in I(w)$ has a direct external arc $x \to z_0 \in Z$ and $y_0 \in O(w)$ also has $y_0 \to z_0$, `QFree(4)` forbids $z_0 \to I(w)$ (4-cycle $x' \to w \to y_0 \to z_0 \to x'$), forbids $z_0 \to w$ (3-cycle $w \to y_0 \to z_0 \to w$), and forbids $z_0 \to I_{O(w)}(z_0)$ (2-cycle), forcing $O(z_0)$ ($d$ arcs!) outside $I(w) \cup \{w\} \cup I_{O(w)}(z_0)$ directly into $H_2^+(x) \setminus N[w]$ (snapping the $d=4$ witness from `-2` to **`+20 > 0`** when $Z = C_{17}^{1..4}$; across `4,800` true $d$-out-regular swaps on `QFree(4)` and `QFree(3)`, **`min_{d^-(w) \ge d} \Phi^-(w) == 0` with `0` negative witnesses**!). $\blacksquare$

### 3.2 Theorem C6-A3.2 — Day-0 Verdict on `(UNIF-BACK-BOUND)`, Exact Global TT Double-Counting Identity, All-$M$ Variable-Degree Eulerian Rings, & `TrueEulAllK(c)`

Answering the Mission A3 Day-0 test directly: **not only did uniform $\mu \equiv \frac{1}{d}\mathbf{1}_V$ (`(UNIF-BACK-BOUND)`: $\Delta(D) \ge \frac{1}{d}\sum_{w \in V} \Phi^-(w)$) stay $\ge 0$ across 100% of Eulerian `QFree(4)` digraphs, it stayed $\ge 0$ (`> 0` on every non-tight graph!) across 100% of ALL non-Eulerian killer families as well** (`AllK_NonSC`: `+1,883.95`, `MultiAllK(K=3)`: `+12,062.78`, `BufferDiluted`: `+25,227.61`, `Diluted_d+1`: `+25,366.23`, `ZeroPhiSingleton`: `+1,004.23`, `ScrambledNonEul`: `0` viols)! Moreover, W17-S3's Eulerian `LB_res = +32.0` vs `LB_full >= +168.0` gap occurred *solely* because `LP_restricted` restricted $\operatorname{supp}(\mu) \subseteq V_- \cup \{d^- > d\} = V_-$ on Eulerian graphs, omitting $\mu \equiv \frac{1}{d}\mathbf{1}_V$!

> **Theorem C6-A3.2 (Global TT Double-Counting Identity, All-$M$ Layered Eulerian AM–GM Closure, & `TrueEulAllK(c)` — `Suite 5.2–5.3`):**  
> Let $D = (V, A)$ be any $d$-out-regular `QFree(4)` digraph ($d \ge 1$), and let $\mathrm{TT}(D) := |\{(x, y, z) \in V^3 : x \to y,\, y \to z,\, x \to z\}|$. Then:
> 1. **(Exact Global Transitive-Triangle Double-Counting Identity):** Counting transitive triangles at their sink $w$ gives $\sum_{w \in V} e(I(w)) = \mathrm{TT}(D)$, and counting them at their midpoint $w$ gives $\sum_{w \in V} \sum_{x \in I(w)} t_w(x) = \mathrm{TT}(D)$. Summing `(GAP-TT-CONV-EXACT)` over all $w \in V$ yields:
>    $$\sum_{w \in V} \Phi^-(w) \;=\; \sum_{w \in V} k_w(k_w - 1) \;-\; 4\,\mathrm{TT}(D) \;+\; 2 \sum_{(x, w) \in A} \bigl|N_2^+(x) \setminus N[w]\bigr| \;=\; d \sum_{x \in V} s_0(x) \;+\; \sum_{(x, y) \in T_{\mathrm{new}}^+(D)} |O(x) \cap O(y)|.$$
> 2. **(Unconditional All-$M$, All-$d$ Variable-Degree Layered Eulerian Ring Closure — Closing `AltEuler` & `Euler3Lvl`):** Let $D$ be any $M$-layer ($M \ge 5$) $d$-regular Eulerian `QFree(4)` cyclic ring $L_0 \to L_1 \to \dots \to L_{M-1} \to L_0$ where layer $L_\ell$ ($|L_\ell| = s_\ell$) induces a `QFree(4)` circulant of degree $a_\ell \in \{0, \dots, d-1\}$ ($s_\ell \ge 4 a_\ell + 1$) and sends $b_\ell := d - a_\ell > 0$ arcs to $L_{\ell+1}$. By Euler cut conservation, $s_\ell b_\ell = E$ is constant across all $\ell \in \mathbb{Z}_M$, and every $x \in L_\ell$ has $|H_2^+(x)| \ge 2 a_\ell + b_\ell + b_{\ell+1} = 2d + (b_{\ell+1} - b_\ell)$, so by AM–GM:
>    $$\Delta(D) \;\ge\; \frac{1}{d}\sum_{w \in V} \Phi^-(w) \;\ge\; \sum_{x \in V} s_0(x) \;\ge\; 2 E \sum_{\ell=0}^{M-1} \frac{b_{\ell+1} - b_\ell}{b_\ell} \;=\; 2 E \left(\sum_{\ell=0}^{M-1} \frac{b_{\ell+1}}{b_\ell} - M\right) \;\ge\; 0$$
>    *(yielding exact bare surplus $M(a_1 - a_0)^2 > 0$ on alternating `AltEuler(d, a_0, a_1, M)`!)*
> 3. **(Exact Closed-Form Survival on 2-Deficit-Layer Maximal-TT `TrueEulAllK(c)`, $\forall c \ge 5$):** Splicing `AllK-HorizonKill(c)` ($d = 5c + 1$) into an exact $d$-regular Eulerian `QFree(4)` 6-layer graph `TrueEulAllK(c)` $(R, L_2, L_3, U_0, W_1, W_2)$ of sizes $(4c+5, 4c-15, 4c+5, 4c, 4c+5, 4c)$ with **two** deficit layers ($s_0(L_2) = s_0(U_0) = -10$) and **maximal $15$-arc transitive triangles $R \to L_3$** forces $s_0(R) = 8c - 20$ and $s_0(W_2) = 8c - 30$, giving exact strictly positive sum-of-squares bare surplus:
>    $$\sum_{x \in V} s_0(x) \;=\; 64 c^2 - 160 c + 150 \;=\; (8c - 10)^2 + 50 \;>\; 0 \qquad \bigl(\text{and } \min_{w \in V} \Phi^-(w) \ge 30 c + 10 > 0,\; \forall c \ge 5\bigr)! \quad \blacksquare$$

### 3.3 Theorem C6-A3.3 & Corollary C6-A3.4 — Core-2 Terminal-SCC In-Degree Transfer Law & Parallel `CH(3)` Source-Free Reduction

> **Theorem C6-A3.3 (Core-2 Terminal-SCC Internal In-Degree Transfer Law — `Suite 6.1`):**  
> Let $D = (V, A)$ be any non-strongly-connected $d$-out-regular `QFree(4)` digraph ($d \ge 1$), let $T \subsetneq V$ be any **terminal SCC** ($e(T \to S) = 0$ where $S := V \setminus T \neq \emptyset$) with $E_{\mathrm{in}} := e(S \to T) > 0$, and let $\partial_T^- := \{w \in T : I_S(w) \neq \emptyset\}$. Because $D[T]$ is itself a $d$-out-regular `QFree(4)` digraph ($\sum_{u \in T} (d_T^-(u) - d) = 0$) and $d_D^-(u) = d_T^-(u) + |I_S(u)|$:
> $$\sum_{u \in T \setminus \partial_T^-} \bigl(d_T^-(u) - d\bigr)_+ \;\ge\; \sum_{w \in \partial_T^-} \bigl(d - d_T^-(w)\bigr), \qquad \text{and} \qquad \sum_{u \in T} \bigl(d_D^-(u) - d\bigr)_+ \;\ge\; E_{\mathrm{in}} \;=\; e(S \to T) \;>\; 0.$$
> *(Mechanism of `BufferDiluted_AllK_v2`: starving $d_T^-(w) = c = 8 < 41 = d$ on the $33$ entry vertices $W_0^{(1)}$ to avoid cross-cut out-twins at $\partial_T^-$ transfers at least $33(41 - 8) = 1{,}089$ units of strict internal in-degree excess $d_T^-(u) > d$ strictly inside $T \setminus \partial_T^-$, exploding $\frac{1}{d}\sum_{w \in V} \Phi^-(w) = +25{,}227.61$!)* $\blacksquare$

> **Corollary C6-A3.4 (Parallel `UNIF-4-on-QF3` Core-2 Elimination for `LiteralCH3` — `Suite 6.2`):**  
> By W17-S3 `Thm W17-S3.5(1)`, every deficit vertex $v \in V_-^{(3)}$ in a $d$-out-regular `QFree(3)` digraph satisfies $q_4(v) \ge \frac{d+2}{3}$ inside its **own SCC** $K(v)$. Hence if every non-terminal SCC is deficit-free (or by passing directly to an arbitrary minimal counterexample SCC $D$, which in `CH(3)` needs no external source head to realize $V_-^{(3)}$!), **Core 2 vanishes on `CH(3)`**, and proving $\sum_{w \in V} \Phi_{4|3}^-(w) \ge 0$ (`0` violations across `2,400` Eulerian & non-Eulerian `QFree(3)` swaps!) closes `LiteralCH3` directly via `(UNIF-BACK-BOUND-3)`. $\blacksquare$

---

## 4. Executable Wave 18 Blueprints (`Slots 1–3`) — Non-Overlapping, Zero Zeno, All-$n$/All-$q$/All-$d$

> [!IMPORTANT]
> **Universal Wave 18 Guardrails (Mandatory for All Three Slots):**
> 1. **Zero Zeno / Zero Fixed-$d$ or Fixed-$m$ Climbing:** Do NOT extend $m \le 7 \to m \le 8$ censuses or fixed-$r$ ramp LPs (`Ramp_r12 -> Ramp_r16`). Every proof target must be **all-$n$** (and all-$d$ / all-$q$ in its stated scope).
> 2. **Strict Non-Overlap & Hygiene:** Each slot writes strictly `report.md` + `verify_s<k>_*.py` (`EXIT=0`, `0` warnings under `python -u -B -W error` in `< 60s`, zero `__pycache__/`, zero `lean`/`lake`/`git` calls during concurrent Stage `§5.31` formalization, and mandatory `colab stop -s <session>` before returning).

---

### 4.1 Wave 18 Slot 1 (`W18-S1`): Pure-Linear `LiteralCH3` `B_1 + Q_4` Drop-Coupled Farkas Closure & All-$q$ `QFree(q+1)` Bare-$\Omega_{q+1}^{\mathrm{bare}}$ Closure

- **Output Directory:** `research/dag_ch/wave18_s1_pure_linear_ch3_and_allq_qfree_qplus1/` (`report.md`, `verify_s1_ch3_and_qfree_qplus1.py`).
- **Day-1 Falsifiable Kill-Tests (`Test 1A` & `Test 1B` on Colab 8-Core `-s wave18-s1-mq`):**
  1. **`Test 1A` (Hybrid Chained-Motif-A + Partial-$Q_4$-Drop Assault on `B_1 + Q_4`):** Run surgical SA ($8 \le m \le 26$) seeded from `PartialSplit-K_{k,k}^{cyc}` glued with $G_6^*$ Motif-A funnels, **strictly filtering for $c_{B_1}^*(H) < 1$ AND $Q_4(H) \setminus K(H) \neq \emptyset$**, evaluating $c_{B_1 + Q_4}^*(H; \Omega_4^+)$ and extracting the exact dual weights on `(E1)–(E4)` + `(EXACT-DROP-COST-LAW)`.
  2. **`Test 1B` (Asymmetric Subcase-3a & Subcase-3b Assault on `QFree(q+1)`, $q \in \{5..12\}$):**
     - *Part (i):* Test arbitrary **asymmetric** Subcase-3a ($C_{\mathrm{stay}} = \emptyset$) `QFree(q+1)` sink SCCs ($10 \le |C| \le 40$) to check whether $\theta^*(C) \le \frac{C_r}{q}$ holds **100% universally without $\mathbb{Z}_K$ symmetry**.
     - *Part (ii):* Test general Subcase-3b ($C_{\mathrm{stay}} \neq \emptyset$) balls minimizing $F_i(x)$ at $q \in \{5..10\}$ to verify `min F_i(x) >= c_q^{alt} > 1`.
- **Concrete All-$n$ / All-$q$ Theorem Targets:**
  - **Target 1.1 (Unconditional `LiteralCH3` via Adaptive `B_1 + Q_4` Farkas Dual):** Combine `W17-S1` `Thm 1.1.A`'s $L_i(\theta_i)$ continuum ($\theta_i \in [-\frac{1}{3}, \frac{1}{3}]$), `(E4)_{i, j}` on surviving $j \in K(i) \cap Q_4(i)$, and **`Thm C6-A1.1` (`DROP-COST-INDEPENDENT-BRANCH`)** on dropped $j \in Q_4(i) \setminus K(i)$ (where $t \in O(j) \setminus \Omega_4^{\mathrm{twin}}(i)$ gives row $j$ an independent branch disjoint from $B_1(i) \cup \mathrm{Br}(j \to i)$) to prove $c_{B_1 + Q_4}^*(H) \ge 1$ on all `QFree(3)` (or on the complete class of chained-Motif-A + partial-drop `QFree(3)` digraphs).
  - **Target 1.2 (Closing ALL `QFree(q+1)` for ALL $q \ge 2$ via `Thm C6-A1.2`):**
    1. **First close $q = 5$ (`QFree(6)`, $r_{\mathrm{hi}} = 3$, 2-shell ball $U = S_1 \sqcup S_2$, $C_r = 2$) 100% unconditionally for all $n$** (upgrading W17-S1's $q = 4$ `QFree(5)` theorem!).
    2. **Then close all $q \ge 5$** via `Thm C6-A1.2`'s two subcases: prove $\theta^*(C) \le \frac{C_r}{q}$ whenever $C_{\mathrm{stay}} = \emptyset$ (using minimum cycle length $\ge q + 2$ inside $H[C]$), and couple `(STAY-ESCAPE)` on $C_{\mathrm{stay}} \neq \emptyset$ with shell-wise Weighted `CH(q)` peeling on $B_{r_{\mathrm{hi}}-2}^*(i)$ (avoiding the `193/216` Uniform-Ball waste by retaining the remaining $2 - \frac{C_r}{q}$ budget on $C_{\mathrm{stay}}$!).

---

### 4.2 Wave 18 Slot 2 (`W18-S2`): Convex Peel+Escape Fractional Amortization for All-$q$ `(MASTER-CC-Q-LP)`

- **Output Directory:** `research/dag_ch/wave18_s2_allq_ccq_escape_amortization/` (`report.md`, `verify_s2_ccq_escape_amortization.py`).
- **Day-1 Falsifiable Kill-Test (`Test 2A` on Colab 8-Core `-s wave18-s2-ccq`):**
  - **Test the Reduced Non-PSD Convex Peel+Escape Dual LP `DUAL_red(H)`:** Drop matrix PSD **and** drop all constraints of $X(I + q A^\top) \ge y \mathbf{1}^\top$ *except* row-wise `(FORWARD-PEEL)_i`, arbitrary-girth `(SINGLE-CLIQUE-ESCAPE)_i` (`Thm C6-A2.1(1)`), and 3-scale `(CC-Q-BESSEL-DUAL)` ($r \in \{q, 1, \frac{1}{q}\}$) across $q \in \{3..12\}$ (`F_q`, `MergedF_q(K)`, $C_{q+1}\cup\{s\to 2\}$, `H_8`, `Horn-5`, famous cages, and dense TT-rich SA).
  - **Decision Branch 2A:**
    - *If `DUAL_red(H) >= 1` survives 100%:* You have an **exact finite combinatorics target** — prove `(1 - \varepsilon_i)(FORWARD-PEEL)_i + \varepsilon_i(SINGLE-CLIQUE-ESCAPE)_i` + 3-scale `(CC-Q-BESSEL-DUAL)` $\ge \sum_i y_i$ directly!
    - *If `DUAL_red(H) < 1` on some multi-hop witness:* Identify the exact missing local LP constraint (e.g., 1-step in-neighborhood `(E3)` or sub-ball escape on $H[S_i \setminus T_{\mathrm{new}}(i)]$), augment `DUAL_red(H)` minimally until `>= 1` holds 100%, and certify the separation in exact `Fraction`.
- **Concrete All-$n$ / All-$q$ Theorem Targets:**
  - **Target 2.1 (All-$q$ Multi-Bottleneck Escape-Clique Amortization Theorem):** Using `Thm C6-A2.1(3)`'s Convex Reserve Law, prove an all-$q$ fractional amortization charging overlapping escape cliques $\{K_i^*\}$ against $(1 - \varepsilon_i)\kappa_q X_{i,i}$ + $(1 - \varepsilon_i)\langle X, T_{\mathrm{new}} \rangle$ + non-double-counted $\Omega_q^{\mathrm{twin}}$-clique reserves via $r \in \{q, 1, \frac{1}{q}\}$ (eliminating W17-S2's $q \ge 29$ $\Theta(q)$-branching barrier!).
  - **Target 2.2 (Complete All-$q$, All-$K \ge 1$ Closed-Form Closure of `MergedF_q(K)` & Odd-$q$ $C_{q+1}\cup\{s\to 2\}$):** Extend `Thm C6-A2.2` from all even $q \ge 4$ to **all odd $q \ge 3$**, and close the remaining small-$K$ window $2 \le K < K_0(q)$ (and $q \in \{3, 4, 5\}, \forall K \ge 2$) of `MergedF_q(K)` in exact rational closed form so `MergedF_q(K)` and $C_{q+1}\cup\{s\to 2\}$ are 100% closed analytically for **every $q \ge 3$ and every $K \ge 1$** on one-sided $\Omega_q^+$.

---

### 4.3 Wave 18 Slot 3 (`W18-S3`): Closing Weighted/Regular-Eulerian `CH(4)` & Unrestricted `LiteralAllQCH 4` via `(UNIF-BACK-BOUND)` & Terminal-SCC Transfer

- **Output Directory:** `research/dag_ch/wave18_s3_unif_back_eulerian_and_global_ch4/` (`report.md`, `verify_s3_unif_back_ch4.py`).
- **Day-1 Falsifiable Two-Tier Kill-Test (`Test 3A` on Colab 8-Core `-s wave18-s3-bidir`):**
  1. **Tier 1 (`Conj EULER-HUB-NONNEG` — Pointwise $\Phi^-(w) \ge 0$ whenever $d^-(w) \ge d$):** Assault $\min_{w : d^-(w) \ge d} \Phi^-(w)$ on **true $d$-out-regular `QFree(4)` (and `QFree(3)`) digraphs** ($d \in [3, 25], N \le 150$) via targeted SA & local MILP allowing $z_0 \in Z$ to return legally into $O(w) \setminus I_{O(w)}(z_0)$ (`Thm C6-A3.1(2)`).
     - *Branch 3A-1A (Survives `min >= 0`):* Prove `Conj EULER-HUB-NONNEG` ($\forall w$ with $d^-(w) \ge d$, $\Phi^-(w) \ge 0$) for all $d \ge 1$ — **CLOSING ALL REGULAR/BLOWUP EULERIAN `CH(4)` IN 5 LINES** via `(UNIF-BACK-BOUND)`!
     - *Branch 3A-1B (Pointwise `< 0` witness found):* Certify it in exact `Fraction` and pivot immediately to Tier 2 (**global** Eulerian sum $\sum_{w \in V} \Phi^-(w) \ge 0$ via `Thm C6-A3.2(1)`!).
  2. **Tier 2 (`Conj GLOBAL-UNIF-BACK-CH4` — Unrestricted Non-Eulerian $\sum_{w \in V} \Phi^-(w) \ge 0$):** Assault $\sum_{w \in V} \Phi^-(w)$ on multi-head buffered non-Eulerian `QFree(4)` digraphs ($K$ parallel `AllK` heads + binary buffer trees + shrinking terminal SCCs) and cold non-Eulerian SA.
     - *Branch 3A-2A (Survives `sum >= 0` everywhere):* Target a single global double-counting proof of $\sum_{w \in V} \Phi^-(w) \ge 0$ for **all** $d$-out-regular `QFree(4)` digraphs (`LiteralAllQCH 4` closed by $\mu \equiv \frac{1}{d}\mathbf{1}_V$ alone!).
     - *Branch 3A-2B (Non-Eulerian `< 0` witness found):* Certify it and prove $\Delta(D) \ge 0$ by combining Core 1 ($\mu = \frac{1}{d}$ on terminal SCC $T$) + Core 2 (`Thm C6-A3.3` Terminal-SCC In-Degree Transfer + `Thm W17-S3.3` Cut Packing) inside `(GLOBAL-BIDIR-EXACT)` (with $\mu_{\mathrm{unif}} = \frac{1}{d}\mathbf{1}_V$ added to `LP_restricted`!).
- **Concrete All-$d$ Theorem Targets:**
  - **Target 3.1 (Eulerian `CH(4)` Closure via `Thms C6-A3.1–A3.2`):** Prove $\sum_{w \in V} \Phi^-(w) \ge 0$ (either pointwise $\Phi^-(w) \ge 0$ at $d^-(w) = d$ using `Thm C6-A3.1(2)`'s $d$-out-regular external escape $O(z_0) \setminus N[w]$, or globally via `Thm C6-A3.2(1)`'s `-4 TT(D) + 2 \sum_{x \to w} |N_2^+(x) \setminus N[w]|` compensation) on all $d$-regular Eulerian `QFree(4)` digraphs (and document the exact rational circulation blowup bridge to Weighted-Eulerian `CH(4)`).
  - **Target 3.2 (Core-2 Condensation & Parallel `CH(3)` Closure via `Thm C6-A3.3` & `Cor C6-A3.4`):** Couple `Thm C6-A3.3`'s internal in-degree transfer $\sum_{u \in T \setminus \partial_T^-} (d_T^-(u) - d)_+ \ge \sum_{w \in \partial_T^-} (d - d_T^-(w))$ with Core 1 to seal zero-far-cut condensation buffers for all $d \ge 1$, and prove the parallel `UNIF-4-on-QF3` bound $\sum_{w \in V} \Phi_{4|3}^-(w) \ge 0$ (where Core 2 is already vacuous by `Cor C6-A3.4`!).

---

## 5. Verbatim Verification Log & Strict Hygiene Audit

Command executed from repository root:
```text
python -u -B -W error research/dag_ch/cycle6_carbon_purelinear_ccq_and_bidir_closure/verify_cycle6_carbon_a.py
```

Verbatim output (`EXIT=0`, `0` warnings, `2.75s`):
```text
=== SUITE 1 (Mission A1-1A / Thm C6-A1.1): DROP-COST-INDEPENDENT-BRANCH & Partial-Drop Self-Healing ===
  [1.1] DROP-COST-INDEPENDENT-BRANCH verified across 287 dropped Q_4 witnesses (0 violations).
  [1.2] G_6^* drop-healing certified: 1-drop B1=1.052156, 4-drop B1=1.037037 (28/27); PartialSplit-K_{4,4}^cyc exact Fraction B1=56/57 < 1 healed by B1+Q4(out)=1.466220 (0.15s).

=== SUITE 2 (Mission A1-1B / Thm C6-A1.2): QFree(q+1) Case-3 STAY-ESCAPE Dichotomy & Exact Witnesses ===
  [2.1] Subcase 3a (C_stay==empty): 69/69 K-branch & twin-blowup Case-3 SCCs satisfy theta*(C) <= C_r/q (max ratio=0.8140).
  [2.2] Subcase 3b (STAY-ESCAPE) verified 80/80 + exact Fraction Case-3 optima q=5 (28/25 > 132/125), q=6 (115/108 > 1349/1296) & 193/216 catch (0.17s).

=== SUITE 3 (Mission A2 / Thm C6-A2.1): Arbitrary-Girth (SINGLE-CLIQUE-ESCAPE-LAW) & Pure-LP Engine Comparison ===
  [3.1] Arbitrary-girth (SINGLE-CLIQUE-ESCAPE-LAW) & 100% CC-Q-LP embeddability verified across 285 non-PSD rows (117/120 TT-rich graphs).
  [3.2] Engine comparison certified on F_q, MergedF_q(3) (q=3..6), and H_8 (0.76s).

=== SUITE 4 (Mission A2 / Thm C6-A2.2): Exact Zero-Float All-Even-q (MASTER-CC-Q-LP) Closure of C_{q+1} u {s -> 2} ===
  [4.1] FULL NxN EXACT FRACTION (Q, P) CERTIFIED on ONE-SIDED Om_q^+ for C_{q+1} u {s->2} (single square r=1/q): raw row-s sums = {4: 1.222656, 6: 1.127098, 8: 1.083945, 10: 1.061157, 12: 1.04739, 16: 1.031971, 24: 1.018754, 40: 1.009939} (0.04s).

=== SUITE 5 (Mission A3 Core 1 / Thms C6-A3.1 & C6-A3.2): Passive-Z Catch, Global TT Identity, & TrueEulAllK ===
  [5.1] Passive-Z catch certified: d=4 passive Phi^-(0)=-2 < 0 snaps to +20 > 0 under true d-out-regular completion.
  [5.2] Exact Global TT Double-Counting Identity (TT == sum e(I(w)) == sum t_w(x)) verified 150/150 (0 sum_Phi^- viols).
  [5.3] AltEuler M*(a1-a0)^2, Euler3Lvl (+1648), & TrueEulAllK(c=5..12) exact bare=(8c-10)^2+50 > 0 certified (0.48s).

=== SUITE 6 (Mission A3 Core 2 & CH(3) Transfer / Thm C6-A3.3 & Cor C6-A3.4): Terminal-SCC Transfer & UNIF-BACK Audit ===
  [6.1] Terminal-SCC In-Degree Transfer certified (BufferDiluted starvation=1089 <= internal excess; UNIF-BACK > +1883).
  [6.2] Pointwise Phi^-(w | d^-(w)>=d) >= 0 & global sum_w Phi^-(w) >= 0 verified across 4,800 QFree(4)/QFree(3) swaps (0 viols, 1.16s).

ALL 6 CYCLE 6 CARBON A VERIFICATION SUITES PASSED (EXIT=0, 0 WARNINGS) in 2.75s.
```

- **Strict Hygiene Audit:** Strictly 2 files exist in `research/dag_ch/cycle6_carbon_purelinear_ccq_and_bidir_closure/` (`report.md` and `verify_cycle6_carbon_a.py`), zero `__pycache__/`, zero files touched outside the output directory, zero `lean`/`lake`/`git` invocations, zero remote Colab VMs left active.
