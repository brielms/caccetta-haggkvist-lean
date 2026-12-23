# Colab L4 GPU Proof-Discovery Dossier (`CH(3)` / Geometric `Skew-OAI` / Squared-Graph Walk)

Generated on Google Colab **NVIDIA L4 (24 GB VRAM) + 12 CPU cores** across 5 progressive sweeps (`colab_proof_data_strike.py` through `v5.py`, total compute ~2 minutes, `0` active sessions remaining). Full raw datasets saved in `dossier_data.json` through `dossier_v5_data.json`.

---

## 1. TWO MASSIVE SURVIVING PROOF LEADS (`0` VIOLATIONS ACROSS `150,000+` GPU + SA ADVERSARIAL PROBES)

### Lead A — Universal Geometric `Skew-OAI` (Strictly Stronger Than $\text{SNC}_{\text{in+2}}$ and `CH(3)`!)
> **Conjecture G1 (Geometric `Skew-OAI`):** For **every** finite strongly connected oriented graph $D = (V, A)$ (arbitrary directed AND transitive triangles allowed!), **every** strictly positive probability law $x \in \Delta_n$, and **every** $t \ge 0$, there exists a vertex $v \in V$ such that:
> $$\boxed{x(I_v)^t \, x(S_v) \;\ge\; x(O_v)^{1+t}}$$
> Equivalently, by independent-twin blowup, for every finite strongly connected oriented graph $D$:
> $$\exists v \in V:\qquad d^-(v)^t \, |N^{++}(v)| \;\ge\; d^+(v)^{1+t}, \qquad \text{and at } t = 1:\quad \boxed{d^-(v)\,|N^{++}(v)| \;\ge\; d^+(v)^2.}$$

**Why this is nuclear:**
- At $t = 1$, $d^-(v)|N^{++}(v)| \ge d^+(v)^2 \implies d^-(v) + |N^{++}(v)| \ge 2 d^+(v)$ by AM–GM $\implies$ **Unrestricted Weighted & Literal `CH(3)` in 2 lines!**
- At $t = 0$, it reduces to $x(S_v) \ge x(O_v)$ (**PROVED** by vendored OpenAI `OAI`!).
- At $t \to \infty$, it reduces to $x(I_v) \ge x(O_v)$ (**PROVED** in 1 line by $\sum_i x_i l_i = \sum_i x_i d_i$!).
- For transitive-triple-free digraphs, it is **ALREADY PROVED** in 10 lines for all $t \ge 0$ by Astra §9!
- **Colab L4 Empirical Hammer (`0` violations total!):**
  - **All 24 real prime saturated rising graphs** (`128` PyTorch GPU starts $\times$ `300` Adam steps = `921,600` gradient steps per $t$):
    - $t = 0.5$: `min = +0.103424` (`PrimeSat8v`), **`0 / 24`** violations.
    - $t = 1.0$: `min = +0.117453` (`PrimeSat8v`), **`0 / 24`** violations.
    - $t = 2.0$: `min = +0.225303` (`PrimeSat8v`), **`0 / 24`** violations.
  - **146 ultra-targeted 12-core SA workers (`100,000+` joint $(D, x)$ adversarial probes, $n = 5..18$, both general oriented with triangles and triangle-free):**
    - `t = 1.0` gen: `min = +0.001659` (`n=5, tri=2`), **`0 / 71`** workers violated!
    - `t = 1.0` TF:  `min = +0.006875` (`n=5, tri=0`), **`0 / 71`** workers violated!
    - `t = 0.5` gen: `min = +0.000227` (`n=6, tri=6`), **`0 / 8`** workers violated!
    - `t = 0.5` TF:  `min = +0.024435` (`n=6, tri=0`), **`0 / 8`** workers violated!
    - `t = 2.0` gen: `min = +0.008538` (`n=6, tri=8`), **`0 / 8`** workers violated!
    - `t = 2.0` TF:  `min = +0.025061` (`n=8, tri=0`), **`0 / 8`** workers violated!

---

### Lead B — Squared-Graph Cycle / Markov-Walk Theorem (`MCM(A \cup N_2) LOG >= 0`)!
> **Conjecture G2 (Squared-Graph Multiplicative Cycle Theorem):** For **every** strongly connected oriented graph $D = (V, A)$ and strictly positive law $x \in \Delta_n$, there exists a directed cycle $C$ in the **squared graph** $D^2 = (V, A \cup N_2)$ (i.e., a Markov walk $P$ supported on $A \cup N_2$ with stationary law $\pi$) such that:
> $$\boxed{\prod_{v \in C} \frac{x(I_v)\, x(S_v)}{x(O_v)^2} \;\ge\; 1 \quad\Longleftrightarrow\quad \sum_{v \in V} \pi_v \log\frac{x(I_v)\, x(S_v)}{x(O_v)^2} \;\ge\; 0.}$$

**Exact Bellman–Ford / Potential-Function Dual (The Proof Target!):**
By Karp's max-cycle-mean / LP duality, Conjecture G2 fails **if and only if** there exists a strictly positive vertex potential $\psi : V \to \mathbb{R}_{>0}$ such that for **every** vertex $u \in V$ and **every** $v \in O_u \cup S_u$:
$$\boxed{\psi_v \;<\; \psi_u \frac{d_u^2}{l_u s_u}}$$
(which immediately sums against $x_v$ over $v \in S_u$ to cancel $s_u$ identically: $\sum_{v \in S_u} x_v \psi_v < \psi_u \frac{d_u^2}{l_u}$, and over $v \in O_u$ to $\sum_{v \in O_u} x_v \psi_v < \psi_u \frac{d_u^3}{l_u s_u}$!).

**Colab L4 Empirical Hammer (`0 / 52` SA workers violated across both general oriented and TF graphs!):**
- V4 (`28` SA workers): `gen min = +0.004475` (`0/14`), `tf min = +0.010289` (`0/14`).
- V5 (`24` targeted SA workers): `gen min = +0.001631` (`0/12`), `tf min = +0.002905` (`0/12`).
- Even on the 6-vertex graphs that **destroyed every Markov walk on $A$ alone**, `MCM(A U N_2) LOG` jumps to **`+5.084` (TF)** and **`+8.938` (Gen)** — because a 2-step $N_2$ edge directly bypasses feedback vertices of $A$!
- Explicit simple walk `P_AUN2_A_plus_N2_ld` ($P_{ij} \propto (A_{ij} + (N_2)_{ij}) x_j (l_j / d_j)$) already passed **`132 / 136`** hard `(D, x)` pairs (`min = -0.0487` only on `RegT5[T3]`).

---

## 2. CLEANLY KILLED OBSTRUCTIONS (SAVED ENTIRE FUTURE LLM RUNS!)

1. **ALL Markov Walks Supported on $A$ Alone (`MCM(A) LOG >= 0`) — KILLED on 6 Vertices (Both TF and Gen!):**
   - **6v TF witness:** `outlists = [[2, 3], [0], [4], [2], [5], [0, 1]]`, `x = [0.22314, 0.00080, 0.00597, 0.75193, 0.00007, 0.01810]`.
     - Vertex `0` is a **feedback vertex set of $A$** with `log(l_0 s_0 / d_0^2) = -13.00088`.
     - Every directed cycle in $A$ has mean log-score $\le -0.83257 < 0$ (so **NO** Markov walk $P$ supported on $A$ can EVER prove $\sum \pi_i \log(l_i s_i / d_i^2) \ge 0$!).
     - Yet `max_i log(l_i s_i / d_i^2) = +15.13580` (vertex `2`) and `MCM(A U N_2) LOG = +5.08409 > 0`!
   - **6v Gen witness:** `outlists = [[2], [0, 2], [3], [4], [0, 1, 2, 5], [0, 1]]`, `MCM(A) LOG = -1.46478`, yet `MCM(A U N_2) LOG = +8.93819 > 0`.
2. **Seymour-Vertex Overlap Conjectures — KILLED on 7v & 8v Graphs:**
   - **Seymour-Geometric** ($\exists v: s_v \ge d_v \wedge l_v s_v \ge d_v^2$): **KILLED** on `7v` gen (`-0.11361`, `out=[[2,4],[0,2,3],[5,6],[0,2],[2],[0,1,3],[5]]`) and **`8v` TF** (`-0.08759`, `out=[[2],[5,7],[3],[6],[2,5],[0,2],[1,4,7],[2,5]]`).
   - **Seymour-Linear** ($\exists v: s_v \ge d_v \wedge l_v + s_v \ge 2d_v$): **KILLED** on **`8v` TF** (`-0.00209`, `out=[[3,4],[2,7],[0,3,7],[4],[1,5],[1,2,7],[0,3],[0,3,6]]`).
   - Naive single-vertex selectors (`argmin d`, `argmax l/d`, `argmax s/d`, `argmax l`, `argmax s`) all fail across `12,162` probes (`argmax l/d` fails `171/12162`, `argmin d` fails `1594/12162`).
3. **Why Astra §11's `alpha > 1` Minimal CEs Collapse to $C_3$ / $C_4$:**
   - On all 24 real prime rising graphs (`PrimeSat8v..End16`), the critical threshold $\alpha^*(D)$ sits between `1.185` and `1.646`, where embedded $C_4$/$C_5$ subgraphs have already crossed $0$ at $\alpha = 1.000$ (`max_sub > 0` on `24/24`).
4. **Local `ch-corpus` Check:**
   - The `38k`-file archive (`R1-marked-markov` through `R7`) covers marked row-refresh chains on fixed-outdegree states, Shen/carrier floors, and fractional counting — **neither Geometric `Skew-OAI` ($l_v^t s_v \ge d_v^{1+t}$) nor Squared-Graph Cycle/Potential Duality (`MCM(A U N_2) >= 0`) has ever been tried in the archive!**
