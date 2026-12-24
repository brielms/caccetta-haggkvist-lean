# Wave 9 — Neon #1: `QFree(4)` `¬StrictSubsetGrowthK 3` $\to$ Goal 4 `OAI(k)` Proof Architecture, Large-$n$ Colab Kill-Gate, & Exact Obstruction Analysis

> ## **OVERALL VERDICT: `PHASE 0 PASSED (0 VIOLATIONS / 94,125 COLAB LPs UP TO n = 240)` + `PROVED` (Six Exact All-$n$ / All-$q$ Structural Theorems `W9-T1`–`W9-T6`, Including the Unamplified 3-Critical Hall Circuit Law, All-$k$ Sliding-Window Concavity & Shell Lyapunov Law, `QFree(4)` `OAI-Pow` Diameter-3 Exclusion, Two-Sided Arc-Seeded `OAI` Invariant, All-$q$ Mersenne Collapse Tower `W03(q)`, and Universal $V^m$ Complement-Cancellation Law $k t \le m$) + `CLOSED — EXACT OBSTRUCTIONS PINPOINTED` (`W9-O1`–`W9-O4`: Four Finite Witnesses Demonstrating Why `¬SSG(3)` on `QFree(4)` Hits Exact Structural Barriers Across `OAI`/`OAI-Pow` Duals, Single-Chain Venn LPs, Oscillating Shell Waves, Block-Matrix `OAI(2)` Lifts, & Complement-Swapping $V^m$ Pruning) + `OPEN` (Unconditional Weighted-Eulerian `CH(4)` & Goal 4 `¬SSG(3)` Remain Unclosed)**
>
> **Reproducibility:** Every exact rational Farkas certificate (`Fraction`), finite witness, Venn identity, Mersenne collapse tower ($D_{15}, D_{31}, D_{63}, D_{127}$), non-`QFree(3)` litmus test ($C_3, T_5, T_7, T_9$), persistent-seed exclusion ($C_5, C_7, C_9$), and exhaustive $2 \times 2$ block-matrix sweep (`1,536` matrices) is verified deterministically in `< 3s` with exit code `0` and zero warnings by [`verify_qfree4_ssg3.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave9_qfree4_ssg3/verify_qfree4_ssg3.py) (`python -B -W error`).

---

## 1. Phase 0: Large-$n$ Colab Adversarial Kill-Gate on `OAI(3)` & `OAI(4)` (`0` Violations / `94,125` LPs)

To close the $n = 30..150$ falsification gap flagged in [`carbon_post_s513_strategy/report.md` §1.3](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/carbon_post_s513_strategy/report.md#L103-L104), we ran a two-stage multi-core HiGHS LP + simulated-annealing kill-gate on an 8-core, 50 GiB Colab High-RAM VM (`-s neon1-oai-kill-gate`, terminated cleanly upon completion) testing exact $H_k = (A \vee A^2 \vee \dots \vee A^k) \setminus I$ across:
1. **`OAI(3)` on `QFree(3)`** ($v(3A - H_3) \le 0$),
2. **`OAI(3)` on `QFree(4)`** ($v(3A - H_3) \le 0$), and
3. **`OAI(4)` on `QFree(4)`** ($v(4A - H_4) \le 0$).

To escape the trivial $v = 0$ plateau (e.g., on sinks or $L$-subcycles of $D_{21}$), SA simultaneously optimized both exact $v(kA - H_k)$ and the interior-floor value $v_\varepsilon(kA - H_k) := \max_{x \in \Delta_n,\, x \ge \varepsilon/n} \min_i ((kA - H_k)x)_i$ ($\varepsilon \in \{0.15, 0.20, 0.25\}$), and every candidate with $v > 10^{-8}$ was routed to exact `Fraction` certification.

| Stage & Search Family | Vertex Range $n$ | `OAI(3)` on `QFree(3)` | `OAI(3)` on `QFree(4)` | `OAI(4)` on `QFree(4)` | Exact Violations |
|---|---|---|---|---|---|
| **Stage 1A:** Cyclic Orbit-Quotient Multi-Start SA ($L \in \{4..21\}$, $m \in \{6..15\}$, exact full-$n$ game value) | $32 \dots 152$ | `24,752` LPs (`max v = 0.0`) | `21,216` LPs (`max v = 0.0`) | `21,216` LPs (`max v = +2.94e-15`) | **`0`** |
| **Stage 1B:** Non-Symmetric Block-Blowups ($C_4, C_5, C_7^{1,2}, C_9^{1,2}, C_{13}^{1..3}, D_{15}, C_{17}^{1..4}, C_{21}^{1..5}$), Spliced Asymmetric $D_{21}$, & Direct Full-$n$ Legal-Flip Sparse SA | $30 \dots 150$ | `2,768` full-$n$ LPs (`max v = +3.30e-16`) | `2,761` full-$n$ LPs (`max v = 0.0`) | `2,740` full-$n$ LPs (`max v = +4.71e-14`) | **`0`** |
| **Stage 2 (Phase 0B):** Non-Layered Greedy Maximal-Girth Random Graphs ($n \in [30, 150]$), Random Non-Interval Circulants + Perturbations ($n \in [29, 149]$), & Large-Fiber Orbit SA ($m \in \{16, 20, 24\}$) | $29 \dots 240$ | `6,948` LPs (`max v = 0.0`) | `5,862` LPs (`max v = +1.04e-15`) | `5,862` LPs (`max v = +7.28e-15`) | **`0`** |
| **TOTAL (Colab Runtime `102.7s`, VM Stopped)** | **$29 \dots 240$** | **`34,468` LPs** | **`29,839` LPs** | **`29,818` LPs** | **`0` / `94,125` LPs** |

**Phase 0 Verdict:** **`OAI(3)` (on both `QFree(3)` and `QFree(4)`) and `OAI(4)` (on `QFree(4)`) survive completely unbroken across `94,125` adversarial LPs up to $n = 240$.** Furthermore, `max v_eps = 0.0` confirms our search repeatedly reached exact interior-tight boundary families ($C_{3r+1}^{1..r}$, $C_{4r+1}^{1..r}$, $D_{21,4}(k, 4k+1)$, verified by exact integer duals in `verify_qfree4_ssg3.py` Section 1) and could not push $v$ past $0$ anywhere.

---

## 2. Six New Proved Structural Theorems (`W9-T1`–`W9-T6`)

### 2.1 `W9-T1`: Unamplified Minimal-CE 3-Critical Hall Circuit & Out-Expansion Law (`Escape I`)

> **Theorem `W9-T1` (Exact Unamplified Arc-Minimality Structure).** Let $k \ge 2$ and let $D = (V, A) \in \mathrm{QFree}(k)$ be a vertex- and arc-minimal unweighted `OAI(k)` counterexample (from [`Capstone.lean` L28701](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L28701-L28711), *before* transitive blowup). Fix any vertex $u \in V$ and any nonempty proper subset $\emptyset \ne K \subsetneq O(u)$. Then:
> 1. **Exact Ball Identity Under Keeping $K$:** Setting $D_K := D \setminus \{u \to v : v \in O(u) \setminus K\}$,
>    $$B_k^+(u; D_K) \;=\; K \cup B_{k-1}^+(K; D).$$
> 2. **$k$-Critical Hall Circuit Law:**
>    $$\boxed{\;\forall\,\emptyset \ne K \subsetneq O(u):\quad \bigl|K \cup B_{k-1}^+(K)\bigr| \;\ge\; k\, |K|, \qquad\text{while}\qquad \bigl|O(u) \cup B_{k-1}^+(O(u))\bigr| \;<\; k\, |O(u)|.\;}$$
>    In particular, every vertex satisfies $1 \le k d^+(u) - |B_k^+(u)| \le k$, and deleting any single arc $u \to v$ loses at most $k - 1$ vertices from $B_k^+(u)$.
> 3. **Coupled External Out-Expansion ($k = 3$):** Combining (2) with `SubsetDeficitK 3` on $S = K$ yields
>    $$\boxed{\;\forall\, u \in V,\ \forall\,\emptyset \ne K \subsetneq O(u):\qquad 3\, \bigl|N^+(K) \setminus K\bigr| \;\ge\; 2\, |K| + 1.\;}$$

**Proof.** (1) Every $\le k$-walk from $u$ in $D_K$ starts with some $u \to v$ ($v \in K$) and by `QFree(k)` cannot revisit $u$ within $\le k$ steps, so none of the remaining $\le k - 1$ steps can use a deleted arc out of $u$. (2) By arc-minimality of $D$, some vertex $w$ becomes good in $D_K$. For all $w \ne u$, $O_{D_K}(w) = O_D(w)$ and $B_k^+(w; D_K) \subseteq B_k^+(w; D)$, so $w$ remains bad; thus $u$ itself becomes good: $|K \cup B_{k-1}^+(K)| = |B_k^+(u; D_K)| \ge k |O_{D_K}(u)| = k|K|$. (3) At $k = 3$, expanding $|K \cup N^+(K) \cup N^2(K)| = |K| + |N^+(K) \setminus K| + |N^2(K) \setminus (K \cup N^+(K))|$ and applying `SubsetDeficitK 3` ($|N^2(K) \setminus (K \cup N^+(K))| \le |(N^2(K) \cup N^3(K)) \setminus N^+(K)| \le 2|N^+(K) \setminus K| - 1$) yields $3|K| \le |K| + 3|N^+(K) \setminus K| - 1$. $\blacksquare$

*Litmus test (verified in `verify_qfree4_ssg3.py` Section 2):* Without `QFree(3)`, regular tournaments $T_5, T_7, T_9$ satisfy unweighted `OAI(3)` failure AND `SubsetDeficitK 3` strictly on all proper nonempty subsets (min margins $+1, +2, +2$), while $T_9$ satisfies `StrictSubsetGrowthK 3` strictly (min margin $+1$) and $C_3$ fails `SubsetDeficitK 3` (min margin $0$, because $u \in N^3(u)$ breaks $z \ne u$).

---

### 2.2 `W9-T2`: All-$k$ Sliding-Window Concavity, Shell Lyapunov Law, & Finite-Time Saturation

> **Theorem `W9-T2` (Exact Telescoping Concavity for `SSG(k)` & Shell Monotonicity for `SubsetDeficitK k`).**
> 1. **(`SSG(k)` Sliding-Window Concavity):** For any $k \ge 2$ and any sequence $a_r := |N^r(U)|$, define the linearly weighted sliding window
>    $$c_r^{(k)} \;:=\; \sum_{j=0}^{k-2} (k - 1 - j)\, a_{r+j} \qquad \bigl(\text{at } k = 3:\; c_r = 2|N^r(U)| + |N^{r+1}(U)|\bigr).$$
>    Then identically
>    $$\boxed{\;c_{r+2}^{(k)} - 2 c_{r+1}^{(k)} + c_r^{(k)} \;=\; (k - 1)\, a_r - k\, a_{r+1} + a_{r+k}\;}$$
>    (corresponding to the exact polynomial factorization $\lambda^k - k\lambda + (k - 1) = (\lambda - 1)^2 \sum_{j=0}^{k-2} (j + 1)\lambda^{k-2-j}$). In particular, on any finite positive-indegree `SSG(3)` digraph $g$, $c_r(U) = 2|N^r(U)| + |N^{r+1}(U)|$ is **strictly concave** while $N^r(U) \subsetneq V$, forcing **finite-time full reachability**: for every $\emptyset \ne U \subsetneq V$, there exists $t_0(U) < \sqrt{6n}$ such that $N^t(U) = V$ for all $t \ge t_0(U)$.
> 2. **(`SubsetDeficitK k` Shell Monotonicity):** On any unamplified minimal `OAI(k)` counterexample $D \in \mathrm{QFree}(k)$, applying `SubsetDeficitK k` to the cumulative closed ball $S_r := \{u\} \cup B_r^+(u)$ yields, for every $u \in V$ and every $r \ge 0$ with $S_r \subsetneq V$:
>    $$\boxed{\;\sum_{t=2}^k \bigl|D_{r+t}(u)\bigr| \;<\; (k - 1)\, \bigl|D_{r+1}(u)\bigr|.\;}$$
>    At $k = 3$, adding $|D_{r+2}(u)|$ to both sides yields the **strictly decreasing shell Lyapunov function**
>    $$q_r(u) \;:=\; 2\, |D_r(u)| + |D_{r+1}(u)|, \qquad q_1(u) > q_2(u) > \dots > q_R(u) = 2|D_R(u)| > 0,$$
>    forcing $\operatorname{diam}(D) < \sqrt{6n}$ and $|D_t(u)| < 2 d^+(u)$ for all $t \ge 1$.

**Proof.** Direct coefficient check of $\Delta^2 c_r^{(k)}$ (verified for $k = 2..7$ in `verify_qfree4_ssg3.py`). For saturation: if $N^r(U) \subsetneq V$ for all $r \ge 0$, then $c_r \in [0, 3n]$ has $\Delta^2 c_r \le -1$ forever, impossible. Letting $t_0$ be minimal with $N^{t_0}(U) = V$, positive indegree gives $N^t(U) = V$ for $t \ge t_0$, $c_{t_0} - c_{t_0 - 1} = 2(n - a_{t_0 - 1}) \ge 2$, and backwards induction gives $c_{t+1} - c_t \ge t_0 - t + 1$, summing to $3n > c_{t_0} - c_0 \ge t_0(t_0 + 3)/2 \implies t_0 < \sqrt{6n}$. For (2), $N^+(S_r) \setminus S_r = D_{r+1}(u)$ and $(\bigcup_{t=2}^k N^t(S_r)) \setminus N^+(S_r) \supseteq \bigcup_{t=2}^k D_{r+t}(u)$. $\blacksquare$

---

### 2.3 `W9-T3`: `QFree(4)` `OAI-Pow` Diameter-3 Exclusion & Exact 32-Atom Venn Gap Law

> **Theorem `W9-T3` (`QFree(4)` `OAI-Pow` Exclusion of $t_0(U) \le 3$).** Let $g \in \mathrm{QFree}(4)$ have positive indegree and satisfy `SSG(3)`. By `OAI-Pow` + `weighted_oai_strictSubsetGrowth_neg` (`P25`), there exists $\emptyset \ne U \subsetneq V$ in $F_{H_2}(g)$, i.e. $|U| + |N^{2..4}(U)| \ge 2|N^{1..2}(U)|$. Then:
> 1. **Exact 32-Atom Venn Identity:** Writing $N^j := N^j(U)$,
>    $$\bigl(2|U| + |N^2 \cup N^3| - 3|N^1|\bigr) + \bigl(2|N^1| + |N^3 \cup N^4| - 3|N^2|\bigr) + 2\bigl(2|N^1 \cup N^2| - |U| - |N^2 \cup N^3 \cup N^4|\bigr)$$
>    $$=\; \bigl(3|N^1 \setminus N^2| + |N^2 \setminus N^1|\bigr) \;-\; \bigl(|N^2 \setminus (N^3 \cup N^4)| + |N^4 \setminus (N^2 \cup N^3)|\bigr).$$
> 2. **Strict Diameter-3 Exclusion ($t_0(U) \ge 4$):** For every $U \in F_{H_2}(g)$, we must have $U \cup N^1(U) \subsetneq V$, $N^2(U) \subsetneq V$, **and $N^3(U) \subsetneq V$** (so $t_0(U) \ge 4$ unconditionally!), and
>    $$\boxed{\;3|N^1(U) \setminus N^2(U)| + |N^2(U) \setminus N^1(U)| \;<\; |N^2(U) \setminus (N^3(U) \cup N^4(U))| + |N^4(U) \setminus (N^2(U) \cup N^3(U))|.\;}$$

**Proof.** If $U \cup N^1(U) = V$, positive indegree gives $N^1(U) \cup N^2(U) = N^+(V) = V$, so $F_{H_2}$ forces $|U| + n \ge 2n \implies U = V$, contradiction. Similarly $N^2(U) = V \implies N^1 \cup N^2 = V \implies U = V$. If $N^3(U) = V$, then both negative terms on the RHS of the 32-atom identity vanish identically while the LHS is strictly negative (from `SSG(3)` on $U$ and $N^1(U)$ plus $2 \times F_{H_2}(U) \le 0$), yielding $0 \le \text{RHS} = \text{LHS} < 0$, contradiction. $\blacksquare$

*(Note: `W9-O2` below proves this is sharp at $t_0 = 4$!)*

---

### 2.4 `W9-T4`: Two-Sided Arc-Seeded `OAI` Invariant on `QFree(4)`

> **Theorem `W9-T4` (Two-Sided Arc-Seeding Preserved by Vendored `OAI` on `QFree(4)`).** Unlike `QFree(3)` (where $C_4$ creates conflicts between $A^T$ and $A$, [`oai_rank_report.md` §4](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/paradigm_oai_rank_lift/oai_rank_report.md#L133)), on **every** `QFree(4)` digraph $g$ with positive indegree:
> 1. The two-sided arc seed $(P_0, Q_0) := (\Delta \cup A^T,\; \Delta \cup A)$ is $(A, A)$-compatible ($\mathcal{L}_A(P_0) \cap \mathcal{R}_A(Q_0) = H_2^T \cap H_2 = \emptyset \iff \mathrm{QFree}(4)$).
> 2. For **every** $(A, A)$-compatible $(P, Q)$ with $P_0 \subseteq P, Q_0 \subseteq Q$, the ordinary `OAI` complement candidates $R = V^2 \setminus \mathcal{R}_{A^2}(Q)$ and $C = V^2 \setminus \mathcal{L}_{A^2}(P)$ retain $P_0 \subseteq R$, $Q_0 \subseteq C$, and every element of $P_0$ (resp. $Q_0$) is **isolated** (conflict-free with $C$, resp. $R$).
> 3. Consequently, vendored `OAI` yields a subset $U \subsetneq V$ with $|U| + |N^2(U)| \ge 2|N^+(U)|$ satisfying $\{v\} \cup N^-(v) \subseteq U \subseteq V \setminus (N^{-2}(v) \cup N^{-3}(v))$ (or the row-dual $\{v\} \cup N^+(v) \subseteq U \subseteq V \setminus (N^{-2}(v) \cup N^{-3}(v))$).

**Proof.** If $(p, j) \in A^T$ ($j \to p$) belonged to $\mathcal{R}_{A^2}(Q)$, then $(p, s) \in Q$ with $s \to t \to j \to p$; hence $(p, t) \in \mathcal{R}_A(Q)$ while $t \to j \implies (j, t) \in A^T \subseteq P \implies (p, t) \in \mathcal{L}_A(P)$, contradicting compatibility. For isolation: if $(p, j) \in A^T$ ($j \to p$) conflicts with $(i, s) \in C$ ($p \to i, s \to j$), then $s \to j \implies (j, s) \in A^T \subseteq P$ and $j \to p \to i \implies (i, s) \in \mathcal{L}_{A^2}(P)$, contradicting $(i, s) \in C$. Right side is symmetric. $\blacksquare$

---

### 2.5 `W9-T5`: All-$q$ Mersenne Collapse Tower (`W03(q)`) — Exact `QFree(4)` Analogue $D_{31}$ of $D_{15}$

> **Theorem `W9-T5` (Mersenne Collapse Tower `W03(q)`).** For every integer $q \ge 2$, set $N_q := 2^{q+1} - 1$ and define the circulant $D_{N_q} := C_{N_q}^{1, 2, 4, \dots, 2^q}$. Then:
> 1. $D_{N_q} \in \mathrm{QFree}(q) \setminus \mathrm{QFree}(q + 1)$.
> 2. $A \subseteq A^2 \subseteq \dots \subseteq A^{q-1} = A \cup G = V^2 \setminus (\Delta \cup A^T)$ and **$A^q = V^2 \setminus \Delta$**.
> 3. **Exact `QFree(4)` Collapse at $q = 4$ ($D_{31} = C_{31}^{1, 2, 4, 8, 16}$):**
>    - Because $A^4 = V^2 \setminus \Delta$, **$(H_2, H_2)$-compatibility** (and $(A^2, A^2)$-compatibility) with $\Delta \subseteq P, Q$ collapses on $D_{31}$ to the singleton $\{(\Delta, \Delta)\}$ ($Z = H = \emptyset$).
>    - Because $A^2 \cup A^3 = A^3 = V^2 \setminus (\Delta \cup A^T)$, even our new **Two-Sided Arc-Seeded $(A, A)$-invariant (`W9-T4`)** collapses on $D_{31}$ to the singleton $\{(\Delta \cup A^T,\; \Delta \cup A)\}$ ($|R| = |C| = |P_0| = 186$, $Z = H = \emptyset$)!

**Proof.** Identify $\mathbb{Z}_{N_q} \setminus \{0\}$ with nonzero $(q+1)$-bit strings of Hamming weight $w(r) \in \{1, \dots, q\}$. Generators $S = \{2^0, \dots, 2^q\}$ are the weight-$1$ strings. Replacing $2^{q+1} \mapsto 1$ (wrap-around mod $2^{q+1} - 1$) and $2^j + 2^j \mapsto 2^{j+1}$ (carry) never increases the number of summands; hence every sum of $1 \le t \le q$ generators reduces to a sum of $\le t$ distinct generators, giving a nonzero residue of weight $1 \le w(r) \le t$ (never $0$, whose minimal representation as a positive sum of generators is $2^0 + \dots + 2^q = N_q$, of length $q + 1$). Thus $tS = \{r \ne 0 : w(r) \le t\}$. At $t = q - 1$, $tS$ omits only $0$ and the weight-$q$ residues $-S$; at $t = q$, $tS = \mathbb{Z}_{N_q} \setminus \{0\}$. $\blacksquare$

*Nuance vs. `W03` on `QFree(3)`:* Unlike $D_{15}$ inside `QFree(3)` (where $3|O(U)| > N + 2|U|$ cannot yet be excluded), on `QFree(4)` we already know $\min d^+ < 0.2753 n < n/3$, so $3|O(U)| > N + 2|U|$ is impossible on `QFree(4)` (and $D_{31}$ itself fails `SSG(3)` on singletons by $+12$). Still, $D_{31}$ proves that `QFree(4)` **does not escape** $V^2$ saturation collapse at $(H_2, H_2)$ or two-sided arc-seeded $(A, A)$!

---

### 2.6 `W9-T6`: Universal $V^m$ Complement-Cancellation Conservation Law (`k t ≤ m`) & `C_5` Persistent-Seed Exclusion

> **Theorem `W9-T6` (Exact Conservation Law for Complement-Swapping $V^m$ Pruning).** Consider $m \ge 2$ coordinate families $(P_1, \dots, P_m)$ in $V^m$ with coverage cap $\sum_{i=1}^m \mathbf{1}_{N_i(P_i)}(z) \le t$ ($t \in \{1, \dots, m - 1\}$, so $\sum_i |N_i(P_i)| + W = t n^m$), linear objective $M(P) = \sum_{i=1}^m \alpha_i |P_i| + \gamma W$ ($\alpha_i > 0, A := \sum \alpha_i$), complement candidates $R_i = V^m \setminus N_{\sigma(i)}^{2..k}(P_{\sigma(i)})$ (any map $\sigma : [m] \to [m]$), and relation-level pruning $\sum_i \alpha_i |R_i \setminus P'_i| \le \delta W + \gamma W'$. Then:
> $$M(P') - M(P) \;\ge\; \sum_{i=1}^m \Bigl(\frac{A}{t}|N_i(P_i)| - \alpha_i |P_i| - \beta_i |N_i^{2..k}(P_i)|\Bigr) + \Bigl(\frac{A}{t} - \delta - \gamma\Bigr) W,$$
> where $\beta_i := \sum_{j : \sigma(j) = i} \alpha_j$ satisfies $\sum_{i=1}^m \beta_i = A$. For the coordinate-wise sum to be implied by `SSG(k)` ($\exists \lambda_i \ge 0$ with $k \lambda_i \le A/t$, $\alpha_i \le (k - 1)\lambda_i$, $\beta_i \le \lambda_i$), we **MUST** have
> $$\boxed{\;A \;=\; \sum_{i=1}^m \beta_i \;\le\; \sum_{i=1}^m \lambda_i \;\le\; \frac{m}{k t}\, A \quad\Longrightarrow\quad k\, t \;\le\; m.\;}$$

**Exact Structural Classification at $k = 3$:**
1. **$V^2$ ($m = 2, t = 1$):** $k t = 3 > 2 = m$ — **IMPOSSIBLE for all $k \ge 3$!** Explicitly, our 2-line pigeonhole **weighted $V^2$ pruning** `(WP-2)` ($\alpha_1 = 2, \alpha_2 = 1 \implies 2|R \setminus P'| + |C \setminus Q'| \le |H| + 2|Z \setminus T'|$) yields `(2, 1; 3)` on $P$ ($3|\mathcal{L}_X(P)| - 2|P| - |\mathcal{L}_{YX}(P)|$) **forced together with the reversed `(1, 2; 3)`** on $Q$ ($3|\mathcal{R}_Y(Q)| - |Q| - 2|\mathcal{R}_{XY}(Q)|$), which is strictly negative ($2 - d < 0$) on the local `SSG(3)` configuration $|W| = 1, |N^+| = d, |N^2 \setminus N^+| = 1, |N^3 \setminus (N^+ \cup N^2)| = d$!
2. **Triple-conflict-free $V^3$ ($m = 3, t = 2$):** $k t = 6 > 3 = m$ — **IMPOSSIBLE** (leaves an uncancelled $-3n^3$ complement gap *on top of* `W05`, which itself embeds inside $C_5[\overline{K}_{6N}^5] \in \mathrm{QFree}(4)$!).
3. **Pairwise-disjoint $V^3$ ($m = 3, t = 1$):** $k t = 3 \le 3 = m$ **PASSES** the arithmetic conservation law (giving $|R_1| + |R_2| + |R_3| > 2(|P_1| + |P_2| + |P_3|) + 3u$!) — **HOWEVER, IT IS BLOCKED AT THE SEED LEVEL EVEN ON $C_5 \in \mathrm{QFree}(4)$:**
   - Without a line-transversal seed, $(\emptyset, \emptyset, \emptyset)$ (for $\gamma \ge \alpha$) or $(V^3, \emptyset, \emptyset)$ (for $\gamma < \alpha$) maximizes $M$, defeating proper-subset `SSG(3)`.
   - Any pairwise-disjoint seed meeting every line already forces $3\delta^+ \le n$ (circular on `QFree(3)`).
   - **Exact $C_5$ Exclusion:** Persistence under complement updates forces planes $x_1 - x_2 - x_3 \equiv c_1$, $x_2 - x_1 - x_3 \equiv c_2 \pmod p$. Adding them yields $-2 x_3 \equiv c_1 + c_2 + 2 \pmod p$, which on **every odd cycle $C_p$ ($p \ge 5$, including $C_5 \in \mathrm{QFree}(4)$!)** has a unique solution $x_3$ and **exactly $p$ intersection points** for **all $p^2$ pairs $(c_1, c_2)$** (verified exhaustively for $p = 5, 7, 9$ in `verify_qfree4_ssg3.py`) — **not even TWO** persistent planes can be disjoint on $C_5$!

---

## 3. Four Exact Finite Obstructions Blocking Shortcut Proofs on `QFree(4)` (`W9-O1`–`W9-O4`)

Before concluding, we pinpointed **four concrete finite witnesses** (all verified in exact `Fraction` / integer arithmetic in `verify_qfree4_ssg3.py` Section 3) that rule out every natural "shortcut" reduction of `OAI(3)` / `¬SSG(3)` on `QFree(4)` to already-proved `OAI(2)` + `OAI-Pow`:

| ID | Candidate Shortcut Killed | Exact Finite Witness | Exact Rational / Integer Verification |
|---|---|---|---|
| **`W9-O1`** | **Common `OAI(2)` + `OAI-Pow` Dual** for the exact identity $4A - H_4 = 2(2A - H_2) + (2H_2 - H_4)$ on `QFree(4)` | **15-vertex** strongly connected `QFree(4)` cyclic layered graph ($L = 5, m = 3$, $A_0 = \text{path } 0\to 1\to 2$, $C = \begin{pmatrix}0&1&1\\1&0&1\\0&1&0\end{pmatrix}$) | Explicit float-free Farkas certificate $x_1 = \frac{1}{5}(0, \frac{1}{4}, 0)^{\otimes 5},\; x_2 = \frac{1}{5}(0, 0, \frac{3}{4})^{\otimes 5}$ gives $((2A-H_2)x_1 + (2H_2-H_4)x_2)_i \in \{\frac{1}{5}, \frac{1}{20}\} \ge \mathbf{+\frac{1}{20}} > 0\;\forall i$, proving $\forall p \in \Delta_{15},\; \max(\max_j((2A-H_2)^T p)_j,\; \max_j((2H_2-H_4)^T p)_j) \ge +\frac{1}{20}$. |
| **`W9-O2`** | **Single-Chain `OAI-Pow` (`FH2`) $\implies$ `SSG(3)` Failure** on forward unions $\{U, N^1(U), N^2(U), \dots\}$ | **(a) 47-vertex** strongly connected `QFree(4)` digraph $U = C_5 \to Z_{10} \to S_{2, 11} \to \{v\} \to S_{4, 20} \to U$; **(b) Exact `t_0 = 4` nested Venn phantom** $(a_0, \dots, a_4) = (\frac{1}{100}, \frac{24}{100}, \frac{505}{1000}, \frac{68}{100}, 1)$ | **(a)** `FH2`: $5 + 47 = 52 \ge 52$; `SSG(3)(U)`: $37 < 45$; `SSG(3)(U \cup N^1)`: $77 < 78$. **(b)** Satisfies `FA` ($0.515 \ge 0.48$), `FA2` & `FH2` ($1.01 \ge 1.01$), and **all 15** forward-union `SSG(3)` inequalities strictly — proving `W9-T3`'s $t_0 \ge 4$ bound is sharp! |
| **`W9-O3`** | **Unamplified Shell `SubsetDeficit(3)` + `OAI-Pow` Closure** on `QFree(2r)` for *any* $r \ge 1$ | **4-shell integer witness** $(d_1, d_2, d_3, d_4) = (50, 59, 39, 77)$ ($r = 2$) & **exact closed-form all-$r$ oscillating wave** $q_t = 2 d_t + d_{t+1} = 3 - \varepsilon t$ solved backward from $d_{2r+1} = 0$ ($d_{2r-j} \approx 1 + \frac{1}{2}(-\frac{1}{2})^j$) | Satisfies **all** shell `SD(3)` bounds ($59+39<100$, $39+77<118$, $77<78$) AND strictly satisfies `OAI(A)` ($59>50$), `OAI(A^2)` ($77>59$), and `OAI-Pow` ($116 > 109$, supremum ratio $\frac{12}{11}$ at $r = 2$, and $1 + \frac{1}{3r} > 1$ for **every** $r \ge 1$, verified $r = 1..12$ in exact `Fraction`!). |
| **`W9-O4`** | **Block-Matrix `OAI(2)` Lift** ($m \times m$ oriented block matrix $B$ over subsets of $\{I, A, A^2, A^3\}$ dominating `3A - H_3` or `4A - H_4` on `QFree(4)`) | Exhaustive symbolic + LP sweep over **all `1,536` `2×2`** oriented `QFree(4)` block matrices (re-verified in `verify_qfree4_ssg3.py`) AND **all `197,856` `3×3`** oriented `QFree(4)` block matrices with $H_2(B) \le A^3$ | **`0` hits** dominating `OAI(3)` or `OAI(4)` across all `1,536` $2\times 2$ and all `197,856` $3\times 3$ matrices. (Pure $A^4$ forces $H_2(B) \le A^3$, which strips away `QFree(4)`'s advantage by forcing $d_1 + d_2 \le 3$ on all off-diagonal pairs!) |

*(We also note why naive independent Bernoulli($p$) and uniform random-permutation prefix averaging fail on `SSG(3)`: on $C_5 \otimes T_3$ ($n = 15$, `QFree(4)`), only `55 / 32,766` (`0.17%`) subsets defeat `SSG(3)` — exclusively upper-set fiber intervals — and on $C_{13}^{1,2,3}$, only `91 / 8,190` (`1.11%`) cyclic intervals defeat `SSG(3)`, decaying exponentially as $m \to \infty$.)*

---

## 4. Brutally Honest Strategic Diagnosis: What Remains Alive for `¬SSG(3)` & Goal 4?

Our investigation establishes a crisp, non-speculative verdict on Carbon's **Overlooked Gold #1 (`¬SSG(3)` on `QFree(4)`)**:

1. **`OAI(3)` on `QFree(4)` (and `QFree(3)`) and `OAI(4)` on `QFree(4)` are almost certainly TRUE** (`0` violations across `94,125` Colab LPs up to $n = 240$).
2. **However, removing $C_4$'s and $D_{15}$ (`QFree(4)`) does NOT collapse the core `(2, 1; 3)` barrier of `¬SSG(3)`:**
   - The true core obstruction at $k = 3$ is **NOT** $C_4$-overlap ($N_2 \cap N_2^T$) or $D_{15}$ alone — it is the **fundamental `(2, 1; 3)` complement-asymmetry conservation law (`W9-T6`: $k t \le m$)** combined with:
     * `W9-T5` ($D_{31}$ collapsing $(H_2, H_2)$ and two-sided arc-seeded $(A, A)$ inside `QFree(4)`),
     * `W9-T6` ($C_5$ killing persistent pairwise-disjoint $V^3$ seeds),
     * `W9-O1`–`W9-O4` (killing every local / single-chain / shell-only / block-matrix reduction to `OAI(2)` + `OAI-Pow`).
   - Thus **`¬SSG(3)` on `QFree(4)` is genuinely as deep as the `(2, 1; 3)` core of Goal 4 itself** — it does not fall to a perturbation of vendored `OAI`'s $V^2$ `Pruning.lean`.
3. **The TWO Narrow, Unblocked Mechanisms Still Standing for `¬SSG(3)` / `OAI(3)`:**
   - **Surviving Mechanism A (Global Multi-Vertex / Unamplified 3-Critical Hall Circuit Coupling — `W9-T1` + `W9-T2`):** `W9-O2` and `W9-O3` only beat `SSG(3)` / `SD(3)` at a *single* root vertex $u$ (at $t_0 = 4$, the nested phantom $(0^+, \frac{1}{4}, \frac{1}{2}, \frac{2}{3}, 1)$ and the shell oscillator $(50, 59, 39, 77)$ ignore global arc-minimality across *all* vertices $v \in V$!). Coupling `W9-T1`'s **global 3-critical Hall circuit** ($|K \cup B_2^+(K)| \ge 3|K|$ for all $K \subsetneq O(u)$ AND $3|N^+(K) \setminus K| \ge 2|K| + 1$ at *every* vertex $u$) with **global double-counting / backward-forward matching** across all $u \in V$ is completely untested and bypasses `W03`, `W05`, `W9-T5`, and `W9-T6` simultaneously!
   - **Surviving Mechanism B (Non-Complement-Swapping / Non-Linear Extremal Potential for `W9-T2`'s Sliding Window $W(U) = 2|U| + |N^+(U)|$):** Because `W9-T2` transforms `SSG(3)` into exact **symmetric `(1, 1; 2)` concavity** $W(U) + W(N^2(U)) < 2 W(N^+(U))$ for $W(U) = 2|U| + |N^+(U)|$, any new extremal/rank machine operating directly on the **pair $(U, N^+(U))$** (bypassing complement-swapping $R = V^m \setminus N^{2..3}(P)$ that triggered `W9-T6`) directly addresses the `(2, 1; 3)` asymmetry for all $k \ge 3$ at once.
