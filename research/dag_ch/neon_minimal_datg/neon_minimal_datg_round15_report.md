# Neon XHigh Finite-Minimal `CH(3)` Closer — Round 15 Report
### *(Strike 1, Round 2 of 2 — Final Stop-Loss Round)*

> ## **STRIKE 1 VERDICT: `OPEN — STOP-LOSS HIT`**
>
> **Summary Decision:** After executing all non-uniform-weight kill-checks (`0` violations across `Weighted Hall-Seymour (TF)`, `M_{ab} <= 0`, `U_{2,4}^{dom} <= 0`, `U_{2,4}^{dec} <= 0`, and `U_{2,4}^{skew} <= 0`), proving two permanent global theorems (`Theorem R15-1` and `Theorem R15-2`), proving two sharp minimal counterexamples (`Barrier R15-1` on 7v `M7` and `Barrier R15-2` on 9v `A9`), and mapping the exact failure modes of `OAI.Deletion`, `argmin d^+`, single-vertex selectors, and arc-/order-minimal induction, **Strike 1 (`U_{2,4}^{skew} / U_{2,4}^{dom} <= 0`) hits the hard 2-round stop-loss cleanly in state `OPEN`**.
>
> All four Strike-1 inequalities (`Weighted Hall-Seymour (TF)`, `B0`, `M_{ab} <= 0`, `U_{2,4}^{dom} <= 0`) remain **100% UNBROKEN** and mathematically compelling — none was falsified — but **two concrete, coupled global obstructions** (Obstruction 1: non-out-closed $C_4$-spill subsets; Obstruction 2: mandatory multi-vertex skew mixing + dual non-monotonicity under arc deletion) block every direct `OAI.Deletion` / single-vertex / induction proof route. Per the strict Anti-Zeno contract, we **STOP Strike 1 cleanly here** and recommend pivoting to **Strike 2 (`DD-SNC`)** without further Zeno drift.

---

## 0. Honest Status Ledger (Round 15)

| Item | Statement / Object | Status | Exact Lab Verification (`neon_minimal_datg_round15_lab.py`) |
|---|---|---|---|
| **Theorem R15-1** | **3-Line Acyclic-Neighborhood Hall-Seymour:** At $v^* \in \arg\min_{v \in V} d^+_x(v)$ of any TF $(D, x)$, every subset $S \subseteq N^+(v^*)$ whose induced subgraph $D[S]$ has a sink satisfies $x(G(v^*) \cap N^+(S)) \ge x(S)$. In particular, $\deg^+(v^*) \le 3 \implies a_{v^*}(x) = 0$. | **`PROVED`** | Section 1A: `0 / 200` violations on extreme-weight TF graphs with $\deg^+(v^*) \le 3$. |
| **Theorem R15-2** | **2-Line Out-Closed Hall-Seymour via Weighted `OAI`:** In every TF $(D, x)$, no choice of nonempty out-closed subsets $S_v \subseteq N^+_D(v)$ ($N^+_D(S_v) \cap N^+_D(v) \subseteq S_v$, or more generally $N^+_W(S_v) \cap (N^+_D(v) \setminus S_v) = \emptyset$) can satisfy $x(G_D(v) \cap N^+_D(S_v)) < x(S_v)$ for all $v \in V$. | **`PROVED`** | Section 2: Exact set inclusion $N^{++}_W(v) \subseteq G_D(v) \cap N^+_D(S_v)$ and good-vertex witness verified on `150 / 150` extreme-weight TF graphs. |
| **Barrier R15-1** | **Falsification of Single-Vertex `M_{ab}^{1v} <= 0`:** Exact 7-vertex, 9-edge strongly connected TF graph **`M7`** with integer weights `w = (43, 123, 114, 224, 174, 218, 104) / 1000` has $V_+ = \{2, 6\}$ with $a_2 - b_2 = +\frac{30}{1000} > 0$ and $a_6 - b_6 = +\frac{8}{1000} > 0$, giving $M_{ab}^{1v} = +0.008000 > 0$ while 2-vertex $M_{ab} = -\frac{2023}{44000} = -0.045977 < 0$, $U_{2,4}^{\text{dom}} = -0.033667 < 0$, and $U_{2,4}^{\text{skew}} = -0.109208 < 0$. | **`BARRIER (PROVED)`** | Section 3: Exact rational match to `1e-12`; Section 5 conditioned SA pushes $M_{ab}^{1v}$ to `+0.028750` while $M_{ab} \le -0.030591$. |
| **Barrier R15-2** | **Falsification of `argmin_V d^+ => a=0`, `argmin_{V+} d^+ => a<=b`, and `Seymour good vertex => a=0`:** Exact 9-vertex, 4-layer strongly connected TF graph **`A9`** with integer weights `w = (14, 2, 2, 2, 2, 2, 7, 5, 12) / 48` has $v^* = 0$ as the **strict unique** global minimizer of $d^+_x$ (`10/48 < 11/48`), a strict **weighted Seymour good vertex** ($x(N^{++}(0)) = 12/48 > 10/48$), with $h_0 = +\frac{2}{48} > 0$ and $b_0 = 0$, YET $a_0 = +\frac{1}{48} > 0$ via the non-out-closed $C_4$-spill subset $S_0 = \{1,2,3,4\} \subsetneq N^+(0)$. | **`BARRIER (PROVED)`** | Section 1B: Exact rational match to `1e-12`; $\min_v a_v = 0$ and $U_{2,4}^{\text{dom}}(A9, x) = -\frac{5}{48} = -0.104167 \le 0$. |
| **Weighted Hall-Seymour (TF)** | $\forall$ TF $(D, x)$, $\exists v \in V : a_v(x) = 0$. (Necessary for $U_{2,4}^{\text{skew}} \le 0$ by Theorem R14-3.) | **`CONJECTURED-PROMISING` (`OPEN`)** | `0` violations across `150` structured non-uniform TF evals (`n = 8..28`, §4A), `351` strict-`no-Q1` SA evals (§5), plus pre-lab 109s non-uniform SA (`n = 8..28`, `0` violations). Blocked globally by Obstruction 1. |
| **$M_{ab}(A, x) \le 0$** | $\min_{u_2 \in \Delta_n,\, u_2^T h \ge 0} u_2^T(a(x) - b(x)) \le 0$ ($q = v = 0$ shadow of $U_{2,4}^{\text{dom}}$). | **`CONJECTURED-PROMISING` (`OPEN`)** | `0` violations across `150` structured TF evals (§4A, `max = +0.00e+00`), `125` regular non-TF 3-cycle-switched graphs (§4B, `max = +0.00e+00`), and `351` conditioned strict-`no-Q1` SA evals (§5, `max = -0.030591`). Blocked globally by Obstruction 2. |
| **$U_{2,4}^{\text{dom}} \le 0$ & $U_{2,4}^{\text{skew}} \le 0$** | Master Conjecture closing unrestricted `CH(3)` in 3 lines (`Theorem R13-2`, `Theorem R14-1`). | **`CONJECTURED-PROMISING` (`OPEN — STOP-LOSS HIT`)** | `0` violations across all Round 14–15 tests (`M7`, `A9`, §4–§5 strict-`no-Q1` audit: hardest `U24_dom = -0.015987`, `U24_skew = -0.055950`). |

---

## 1. Non-Uniform-Weight Kill-Checks (Zero Violations)

Before investing in proof construction, we ran an aggressive non-uniform-weight kill-check targeting the exact gap flagged at the end of Round 14 (Round 14 tested `Weighted Hall-Seymour (TF)` primarily on uniform weights):

1. **10 Structured Triangle-Free Graphs (`n = 8..28`, §4A):** Across `C8^{1,3}`, `C10^{1,2,3}`, `C11^{1,2,3}`, `C13^{1..4}`, `C15^{1,2,4,6}`, `C16^{1,2,3,5}`, `C17^{1..5}`, `C19^{1..6}`, `C4[C4]`, and `C7^{1,2}[C4]` under extreme log-normal vertex weights ($\sigma \in [0.3, 2.5]$, `150` standalone evals in §4A, backed by our deeper pre-lab non-uniform SA):
   - **`Weighted Hall-Seymour (TF)`:** **`0` violations** (`max min_v a_v = 0.00e+00`).
   - **`M_{ab}(A, x) <= 0`:** **`0` violations** (`max M_{ab} = +0.00e+00`).
2. **Regular Non-TF 3-Cycle-Switched Oriented Graphs (§4B):** Surprisingly, even dropping triangle-freeness on regular oriented graphs (where $h \equiv 0$, so $M_{ab} = \min_i (a_i - b_i)$ using pure gap set $G(i)$), `125 / 125` 3-cycle-switched graphs on $n \in \{7, 8, 9, 10, 11\}$ obeyed **`M_{ab} <= 0` with `0` violations** (`max M_{ab} = +0.00e+00`) — even though `Weighted Hall-Seymour` itself fails badly on non-TF graphs (where $\min_v a_v > 0$ is trivial, e.g., on regular tournaments with $G = \emptyset$).
3. **Conditioned Strict-`no-Q1` SA (`U_{2,0}^{skew} > 1e-7`, §5):** Running `16` restarts $\times$ `150` steps seeded from `M7` and detour-expanded TF graphs ($n = 7..10$) directly maximizing $M_{ab}$ strictly inside the hard `U_{2,0}^{skew} > 1e-7` regime produced **`351` strict `no-Q1` evaluations** with:
   - **`0` violations** of `Weighted Hall-Seymour (TF)`, `M_{ab} <= 0`, `U_{2,4}^{dom} <= 0`, `U_{2,4}^{dec} <= 0`, and `U_{2,4}^{skew} <= 0`.
   - **`MAX M_{ab}^{1v} = +0.028750 > 0`** (confirming single-vertex failure is wide and persistent!), while 2-vertex **`MAX M_{ab} = -0.030591 < 0`**.
   - Hardest `M_{ab}` case (`n = 7`): `U_{2,0}^{skew} = +0.000030 | M_{ab} = -0.030591 | U_{2,4}^{dom} = -0.015987 | U_{2,4}^{dec} = -0.055950 | U_{2,4}^{skew} = -0.055950`.

---

## 2. Two Permanent Global Theorems (`PROVED`)

### Theorem R15-1 (3-Line Acyclic-Neighborhood Hall-Seymour — `PROVED`)
Let $(D, x)$ be any finite triangle-free oriented graph with weights $x \in \Delta_n$, and let $v^* \in \arg\min_{v \in V} d^+_x(v)$ be any minimum weighted out-degree vertex. Then for **every** nonempty subset $S \subseteq N^+(v^*)$ whose induced subgraph $D[S]$ contains a sink $u \in S$ ($N^+(u) \cap S = \emptyset$):
$$x\!\big(G(v^*) \cap N^+(S)\big) \;\ge\; x(S).$$
In particular, since a triangle-free oriented graph has no directed 2-cycles or 3-cycles, every subset $S$ of size $|S| \le 3$ is acyclic and has a sink; hence **$\deg^+(v^*) \le 3 \implies a_{v^*}(x) = 0$ identically**.

**Proof (3 lines):**
Let $u \in S$ be a sink of $D[S]$. Because $D$ is oriented and triangle-free, $u \in N^+(v^*)$ can have no arc to $v^*$ (no 2-cycles) and no arc to $N^-(v^*)$ (no directed 3-cycles $v^* \to u \to w \to v^*$). Since $u$ is a sink in $D[S]$, every out-neighbor of $u$ lies either in $G(v^*)$ or in $N^+(v^*) \setminus S$. Therefore:
$$x\!\big(G(v^*) \cap N^+(S)\big) \;\ge\; x\!\big(G(v^*) \cap N^+(u)\big) \;\ge\; d^+_x(u) - x\!\big(N^+(v^*) \setminus S\big) \;\ge\; d^+_x(v^*) - x\!\big(N^+(v^*) \setminus S\big) \;=\; x(S). \quad \blacksquare$$

*(Remark on exactness: $\deg^+(v^*) \le 3$ is sharp. At $\deg^+(v^*) = 4$, $N^+(v^*) \cong C_4$ can already have $a_{v^*}(x) > 0$ — e.g., the 7-vertex layered cycle $0 \to C_4 \to 5 \to 6 \to 0$ with weights $(10, 2, 2, 2, 2, 7, 9)/34$ has strict unique $\arg\min d^+ = 0$ with $d^+(0) = 8/34 < 9/34$ and $a_0 = (8 - 7)/34 = 1/34 > 0$, failing even whole-neighborhood Seymour SNC. Barrier R15-2 below goes further and breaks $a_{v^*} = 0$ AND $a_{v^*} \le b_{v^*}$ even when $v^*$ IS a strict Seymour good vertex!)*

---

### Theorem R15-2 (2-Line Out-Closed Hall-Seymour via Weighted `OAI` — `PROVED`)
Let $(D, x)$ be any finite triangle-free oriented graph with positive rational (hence by continuity arbitrary real) weights $x \in \Delta_n$. Suppose each vertex $v \in V$ is assigned a nonempty subset $S_v \subseteq N^+_D(v)$, forming the witness spanning subgraph $W = \{(v, u) : u \in S_v\} \subseteq E(D)$, such that every $v \in V$ satisfies the **no-spill condition**:
$$N^+_W(S_v) \cap \big(N^+_D(v) \setminus S_v\big) \;=\; \emptyset$$
*(in particular, this holds whenever every $S_v$ is **out-closed inside $N^+_D(v)$**, i.e., $N^+_D(S_v) \cap N^+_D(v) \subseteq S_v$)*. Then there exists a vertex $v \in V$ such that:
$$x\!\big(G_D(v) \cap N^+_D(S_v)\big) \;\ge\; x(S_v).$$

**Proof (2 lines):**
1. Fix any $v \in V$ and any second out-neighbor $w \in N^{++}_W(v) = N^+_W(S_v) \setminus (S_v \cup \{v\})$. Since $W \subseteq D$ and $D$ is oriented and triangle-free, $w \notin \{v\} \cup N^-_D(v)$; by the no-spill condition, $w \notin N^+_D(v) \setminus S_v$; and by definition of $N^{++}_W(v)$, $w \notin S_v$. Hence $w \in G_D(v) \cap N^+_D(S_v)$, proving the exact set inclusion $N^{++}_W(v) \subseteq G_D(v) \cap N^+_D(S_v)$ for every $v \in V$.
2. Applying weighted `OAI.SeymourSecondNeighborhood.exists_goodVertex` (via rational independent-set blow-up and continuity) to the oriented subgraph $W$ yields a vertex $v \in V$ with $x(S_v) = x(N^+_W(v)) \le x(N^{++}_W(v)) \le x(G_D(v) \cap N^+_D(S_v))$. $\blacksquare$

*(Verified on `150 / 150` extreme-weight TF graphs in `neon_minimal_datg_round15_lab.py` Section 2.)*

---

## 3. Two Sharp Minimal Counterexamples (`BARRIER — PROVED`)

### Barrier R15-1 (`M7`: 7-Vertex 9-Edge SC TF Falsification of Single-Vertex $M_{ab}^{1v} \le 0$)
Define the 7-vertex, 9-edge strongly connected, triangle-free oriented graph **`M7`** consisting of a base $C_4$ ($2 \to 3 \to 4 \to 5 \to 2$) plus two parallel detours ($4 \to 0 \to 5$ and $5 \to 6 \to 1 \to 2$), with exact rational weights:
$$w \;=\; \frac{(43,\; 123,\; 114,\; 224,\; 174,\; 218,\; 104)}{1000}.$$

| Vertex $v$ | $1000\,d^-_x(v)$ | $1000\,d^+_x(v)$ | $1000\,h_v$ | $1000\,a_v$ | $1000\,b_v$ | $1000\,(a_v - b_v)$ |
|---:|---:|---:|---:|---:|---:|---:|
| `0` | `174` | `218` | `-44` | `0` | `0` | `0` |
| `1` | `104` | `114` | `-10` | `0` | `0` | `0` |
| **`2` ($\in V_+$)** | `341` | `224` | **`+117`** | `50` | `20` | **`+30 > 0`** |
| `3` | `114` | `174` | `-60` | `0` | `0` | `0` |
| `4` | `224` | `261` | `-37` | `43` | `110` | `-67` |
| `5` | `217` | `218` | `-1` | `0` | `43` | `-43` |
| **`6` ($\in V_+$)** | `218` | `123` | **`+95`** | `9` | `1` | **`+8 > 0`** |

- **What breaks:** $V_+ = \{v : h_v \ge 0\} = \{2, 6\}$, and **EVERY** vertex in $V_+$ has strictly positive $a_v - b_v > 0$:
  $$M_{ab}^{1v}(M7, x) \;=\; \min_{v \in V_+} (a_v - b_v) \;=\; \frac{8}{1000} \;=\; +0.00800000 \;>\; 0.$$
  *(Section 5 conditioned SA pushes $M_{ab}^{1v}$ even higher to `+0.028750`.)*
- **What survives:** Mixing $v = 6 \in V_+$ ($h_6 = +\frac{95}{1000}$, $a_6 - b_6 = +\frac{8}{1000}$) with $v = 4 \in V_-$ ($h_4 = -\frac{37}{1000}$, $a_4 - b_4 = -\frac{67}{1000}$) at $\lambda = \frac{37}{132}$ gives:
  $$M_{ab}(M7, x) \;=\; \frac{37 \cdot 8 + 95 \cdot (-67)}{132 \cdot 1000} \;=\; -\frac{2023}{44000} \;=\; -0.04597727 \;<\; 0,$$
  and exact LP solves confirm:
  $$U_{2,0}^{\text{skew}} = +\frac{3}{32000} = +0.000094, \quad U_{2,4}^{\text{dom}} = -0.033667, \quad U_{2,4}^{\text{dec}} = U_{2,4}^{\text{skew}}(A) = -0.109208, \quad U_{2,4}^{\text{skew}}(A^T) = -0.050000.$$
- **Why 2-vertex $M_{ab}$ still beats `M7` asymptotically:** Setting $x_3 = x_2 + x_0 + t$ and $x_1 = x_6 + \delta$ on `M7` shows that keeping $h_4 < 0$ requires $t < \delta$, whereas forcing the mixed 2-vertex term above $0$ requires $t > (1 + x_0/x_6)\delta > \delta$ — an exact structural contradiction inside `M7` that does **not** appear at any single vertex!

---

### Barrier R15-2 (`A9`: 9-Vertex 4-Layer SC TF $C_4$-Spill Gadget)
Define the 9-vertex, 4-layer strongly connected, triangle-free oriented graph **`A9`** on layers $L_0 = \{0\}$, $L_1 = \{1, 2, 3, 4, 5\}$ ($C_4: 1 \to 2 \to 3 \to 4 \to 1$ with all four vertices spilling into sink $5$), $L_2 = \{6, 7\}$, $L_3 = \{8\}$ with arcs:
$$0 \to \{1, 2, 3, 4, 5\}, \quad C_4 \text{ on } \{1,2,3,4\}, \quad \{1,2,3,4\} \to \{5, 6\}, \quad 5 \to \{6, 7\}, \quad \{6, 7\} \to 8, \quad 8 \to 0,$$
and exact integer weights summing to `48`:
$$w \;=\; \frac{(14,\; 2,\; 2,\; 2,\; 2,\; 2,\; 7,\; 5,\; 12)}{48}.$$

At vertex $v^* = 0$:
1. **Strict unique global out-degree minimizer:** $d^+_x(0) = \frac{10}{48} < \frac{11}{48} = d^+_x(1..4) < \frac{12}{48} = d^+_x(5,6,7) < \frac{14}{48} = d^+_x(8)$, so $0$ is the **strict unique** $\arg\min_{v \in V} d^+_x(v)$ AND $\arg\min_{v \in V_+} d^+_x(v)$ ($h_0 = \frac{12 - 10}{48} = +\frac{2}{48} > 0$).
2. **Strict weighted Seymour good vertex:** $N^{++}(0) = \{6, 7\}$ has mass $\frac{12}{48} > \frac{10}{48} = x(N^+(0))$.
3. **Zero backward deficit & zero out-closed deficit:** $b_0 = (\frac{12}{48} - \frac{7+5}{48})_+ = 0$, and every out-closed subset of $N^+(0)$ contains $5$ and hits $\{6, 7\}$ of mass $\frac{12}{48} > x(N^+(0))$.
4. **Yet strictly positive Hall-Seymour deficit $a_0 > 0$:** Taking the **non-out-closed $C_4$-spill subset** $S_0 = \{1, 2, 3, 4\} \subsetneq N^+(0)$ gives $x(S_0) = \frac{8}{48}$ while $N^+(S_0) \cap G(0) = \{6\}$ has mass $\frac{7}{48}$ (because the remaining out-arcs of $S_0$ spill into $\{5\} \subseteq N^+(0) \setminus S_0$!):
   $$a_0 \;=\; \frac{8 - 7}{48} \;=\; +\frac{1}{48} \;=\; +0.020833 \;>\; 0 \;=\; b_0.$$
5. **Global survival:** Other vertices (e.g. $v = 5, 6, 7, 8$) satisfy $a_v = 0$, and $U_{2,4}^{\text{dom}}(A9, x) = -\frac{5}{48} = -0.104167 \le 0$.

**Impact:** One 9-vertex integer-weighted graph simultaneously falsifies **four** candidate global proof mechanisms:
- $v^* = \arg\min_V d^+_x \implies a_{v^*} = 0$,
- $k^* = \arg\min_{V_+} d^+_x \implies a_{k^*} \le b_{k^*}$,
- weighted Seymour good vertex ($x(N^{++}(v)) \ge x(N^+(v))$) $\implies a_v = 0$,
- out-closed subset reduction (`Theorem R15-2`) alone $\implies$ full `Weighted Hall-Seymour (TF)`.

---

## 4. Exact Diagnosis of the Two Global Proof Obstructions (`OPEN — STOP-LOSS HIT`)

By `Theorem R14-3` (`PROVED`), ANY global proof of `U_{2,4}^{skew}(A, x) <= 0` or `U_{2,4}^{dom}(A, x) <= 0` **must** prove **`Weighted Hall-Seymour (TF)`** ($\forall$ TF $(D, x)$, $\exists v : a_v(x) = 0$) as a corollary, AND any global proof of `U_{2,4}^{dom} <= 0` **must** prove **$M_{ab}(A, x) \le 0$** as a corollary. Both pillars hit clean, structural, $n$-independent obstructions against `OAI.Deletion` and local selectors:

### Obstruction 1 — Transitive-Spill Cycles ($C_4 \subseteq S_v \subsetneq N^+(v)$) Break `OAI.Deletion` for `Weighted Hall-Seymour (TF)`
To lift `Theorem R15-2` (out-closed Hall-Seymour) to full `Weighted Hall-Seymour (TF)`, one must rule out a family of strictly violating subsets $\{S_v \subsetneq N^+_D(v)\}_{v \in V}$ where $D[S_v]$ contains a directed cycle (length $\ge 4$) spilling into $N^+_D(v) \setminus S_v$ (realized locally on `A9`).
- **Why `OAI.Deletion` breaks on an arc-minimal / order-minimal counterexample:**
  In `OAI`'s proof of Seymour's SNC (`OAI/Combinatorics/SecondNeighborhood/Deletion.lean`, `ExtremalContradiction.lean`), deleting the arcs $E_{\text{cut}} = S \times (N^+(S) \setminus T)$ from an extremal set $S$ with $|N^+(S) \setminus T| < |S|$ strictly preserves the bad-vertex inequality at every $v$ because deleting arcs can only *shrink* $N^{++}(v)$ while deleting arcs out of $v$ only reduces $N^+(v)$ by less than it reduces $N^{++}(v)$ on the extremal cut.
  Here, attempting the analogous deletion on a minimal counterexample to `Weighted Hall-Seymour (TF)` fails in **both** natural ways:
  1. **Deleting all $D$-arcs $S \times (E_S \setminus T)$:** When a vertex $v$ had an arc into $Q \setminus Q_1$ deleted, vertices in $(Q \setminus Q_1) \cap N^+_D(T)$ **migrate out of $N^+_D(v)$ into $G_D(v)$**, *increasing* $x(G_D(v) \cap N^+_D(S_v))$ and destroying the strict violation at $v$!
  2. **Deleting only witness arcs $E_W \cap (S \times (E_S^W \setminus T))$:** Non-witness arcs $(u, x) \in E(D) \setminus E_W$ from $S$ into $Q_1$ remain in $D$ and continue shielding $x \in N^+_D(v) \setminus S_v$ from entering $G_D(v)$, while the witness subgraph $W$ still violates the no-spill condition $N^+_W(S_v) \cap (N^+_D(v) \setminus S_v) \ne \emptyset$.
- **Why local vertex selectors fail:** `Barrier R15-2` (`A9`) eliminates `argmin_V d^+`, `argmin_{V+} d^+`, and `OAI.exists_goodVertex` simultaneously. Thus proving `Weighted Hall-Seymour (TF)` requires a genuinely new **multi-layer or global bipartite-closure pruning invariant** inside $V \times V$ that handles non-out-closed $C_4$-spill subsets — something not present in standard `OAI.Pruning`.

### Obstruction 2 — Mandatory Multi-Vertex Skew Mixing & Arc-Deletion Non-Monotonicity Block $M_{ab} \le 0$ and $U_{2,4}^{\text{dom}} \le 0$
Even assuming `Weighted Hall-Seymour (TF)` as a black box, proving $M_{ab}(A, x) \le 0$ or $U_{2,4}^{\text{dom}}(A, x) \le 0$ hits two orthogonal barriers:
1. **No single-vertex witness exists (`Barrier R15-1`):** On `M7`, every $v \in V_+$ has $a_v - b_v > 0$, so any proof must construct a **coupled multi-vertex distribution $u_2 \in \Delta_n$** satisfying $u_2^T h \ge 0$ (mixing $V_+$ with $V_-$ such that $u_2^T(a - b) \le 0$). Simple global choices (`Fisher/Perron`, `argmax h`, `argmin_{V+} d^+`, `u_4 = u_2`, closed-form `2v1v`) are all already falsified (`Barriers R14-1, R14-2, R15-1, R15-2`).
2. **Dual non-monotonicity under arc deletion and SCC restriction:** In the dual of `U_{2,4}^{\text{dom}}` (`Theorem R14-1(2)`),
   $$\forall i \in V:\quad a_i(x) - \sum_{k \in G(i)} x_k v_{ki} - \Big(b_i(x) - \sum_{j \in N^-(i)} x_j q_{ji}\Big)_+ \;>\; \eta\, h_i,$$
   deleting any arc $(u, w)$ increases $h_u = d^-_x(u) - d^+_x(u)$ by $+x_w > 0$, immediately breaking the dual inequality at $u$ whenever $\eta > 0$; and restricting to a sink SCC $S \subsetneq V$ can drop $b^D_i$ relative to $b^{D|_S}_i$ (because incoming arcs from $V \setminus S$ vanish), preventing both arc-minimal `OAI.Deletion` and order-minimal SCC induction.

---

## 5. Verification Log & Clean Pivot Recommendation

- **Standalone verification script:** [`neon_minimal_datg_round15_lab.py`](research/dag_ch/neon_minimal_datg/neon_minimal_datg_round15_lab.py)
- **Execution command:** `OPENBLAS_NUM_THREADS=1 python3 -B -W error neon_minimal_datg_round15_lab.py`
- **Result:** `EXIT=0`, `0` warnings, `5 / 5` sections passed in `3.21s`, `0` violations.
- **Directory hygiene:** All temporary `_r15_probe*.py` files deleted; workspace strictly confined to `research/dag_ch/neon_minimal_datg/`.

### Strategic Recommendation (Clean Anti-Zeno Pivot to Strike 2: `DD-SNC`)
Strike 1 leaves behind a **clean, permanently valuable mathematical foundation** — `Theorem R13-2`, `Theorem R14-1` (`U_{2,4}^{dom}`), `Theorem R14-2` (exact blow-up invariance), `Theorem R14-3` (Hall-Seymour necessity), `Theorem R15-1` (3-line acyclic-neighborhood Hall-Seymour), `Theorem R15-2` (2-line out-closed Hall-Seymour via `OAI`), and exact minimal barriers `H7`, `A7[C_4]`, `M7`, `A9` — while cleanly respecting the 2-round stop-loss (`OPEN — STOP-LOSS HIT`).

**Recommend pivoting immediately to Strike 2 (`DD-SNC`: $\exists v : d^-(v) + |N^{++}(v)| \ge 2\, d^+(v)$)**, where:
- **Neither Obstruction 1 nor Obstruction 2 appears:** `DD-SNC` is a **single-vertex** statement (no multi-vertex $u_2$ mixing!), involves **whole neighborhoods** $N^+(v), N^-(v), N^{++}(v)$ (no non-out-closed subset maximization $a_v(x)$ and NO $C_4$-spill subsets!), needs **NO triangle-freeness hypothesis**, closes unrestricted regular & irregular `CH(3)` in 2 lines, and interacts natively with `OAI.Deletion` (`|N^2(S) \ N(S)| < 2 |N(S) \ S|`).
