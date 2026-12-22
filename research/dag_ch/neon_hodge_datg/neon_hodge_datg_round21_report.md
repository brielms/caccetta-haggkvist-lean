# Round 21 Report (Strike 2, Round 2 of 2 — Final Stop-Loss Round): Exact Harmonic Overload Barrier on `EM-Hall`, Maximal Eulerian + DAG Decomposition $D = H \sqcup F$, and Clean Stop-Loss Diagnosis

**Date:** 2026-12-22  
**Author:** Neon #1 (Strike 2 — Sole Active Neon on `DD-SNC`, Final Round 2 of 2)  
**Verified Lab:** [`neon_hodge_datg_round21_lab.py`](research/dag_ch/neon_hodge_datg/neon_hodge_datg_round21_lab.py) (`EXIT=0`, `1.87s`, `0` warnings under `-B -W error`, post-cleanup verified)

---

## STRIKE 2 VERDICT: **`OPEN — STOP-LOSS HIT`**

Honoring the hard 2-round anti-Zeno stop-loss cleanly:
- **Zero Violations Anywhere:** Across Rounds 20–21, **`DD-SNC`**, **Weighted `DD-SNC`**, **Weighted Sullivan (2)**, **Weighted `EM-SNC`**, and **Weighted Two-Sided `EM-Hall`** ($m_y(S) \le m_y(X(S) \cup Y(S))$) ALL survived every adversarial polytope-extreme, joint graph+polytope SA, glued/skewed-circulant (up to `32,368.9×` skew), and triangle-free LP audit with **ZERO counterexamples**.
- **No Global $n$-Independent Proof Achieved Within 2 Rounds:** Instead of slipping into Zeno special-case patching, Rounds 20–21 isolated the **EXACT structural obstructions** blocking a global proof of both `DD-SNC` ($\alpha = 1$) and `Weighted EM-Hall` / `EM-SNC` ($\alpha \to +\infty$), and we park Strike 2 cleanly in state **`OPEN — STOP-LOSS HIT`**.

| Result / Claim | Status | Exact Scope & Verification |
|---|---|---|
| **Theorem 77A** (Exact Harmonic Overload Barrier $H_k \sim \ln k$ & Exact Extreme-Matching Law on $C_{3k+1}^{1..k}$) | **`PROVED` / `BARRIER`** | Verified exact for $k = 1..6$: uniform-split load $= H_k$ (`1.0000`..`2.4500`), global extreme-matching $= 1.000000$, $|X(E_0) \cap Y(E_0)| / |X(E_0) \cup Y(E_0)| = 100\%$ |
| **Theorem 77B** (Maximal Eulerian + DAG Decomposition $D = H \sqcup F$ & Exact $F$-Suffix Excess Identity) | **`PROVED`** | Verified on `40/40` random oriented graphs: every $F$-out-closed suffix $U$ has $\sum_{u \in U}(d^-_D - d^+_D) = |\partial^-_F(U)| \ge 0$; at any minimal `DD-SNC` CE, $S_{\text{OAI}}(D) \cap S_{\text{sink}}(F) = \emptyset$ |
| **Polytope-Extreme Weighted Two-Sided `EM-Hall` Audit** | **`CONJECTURED-PROMISING`** | `15` Eulerian polytopes (`161` extreme + boundary $y$ vectors incl. `C9+C9`, `C7+C4`, `C12^{1,2,3}`, `C14^{1..4}`, `C16^{1..5}`): **`max lam2 = 1.000000` (`0` violations)**; every tight cut is $S = E_0$ on an embedded $C_4$ or $C_7^{1,2}$ |
| **Weighted `DD-SNC` & Sullivan (2) Audit** | **`CONJECTURED-PROMISING`** | `0` violations across `C_7^{1,2}`, `C_8^{1,2,3}`, and `30` strongly-active TF oriented graphs (`n = 8..14`) |
| **Strike 2 Global Proof of `DD-SNC` / `Weighted EM-Hall`** | **`OPEN — STOP-LOSS HIT`** | Exact single obstructions isolated cleanly in §3 below |

---

## 1. Theorem 77A (`PROVED` / `BARRIER`): Exact Harmonic Overload Barrier & Extreme-Matching Law on $C_{3k+1}^{1..k}$

On the `CH(3)` extremizer $C_{3k+1}^{1..k}$ ($n = 3k + 1$, $E_0 = E$, $G_2 = \{(i, i + k + s) : 1 \le s \le k\}$):
1. **Exact 100% $X \cap Y$ Overlap:** $X(E_0) = Y(E_0) = G_2$ (size $n k = |E_0|$), so $|X(E_0) \cap Y(E_0)| / |X(E_0) \cup Y(E_0)| = 100\%$ and $|X(E_0)| + |Y(E_0)| = 2 |E_0|$ — any additive row-sum + column-sum bound that drops $X(S) \cap Y(S)$ loses an exact factor of $2$ on $C_{3k+1}^{1..k}$!
2. **Exact Harmonic Divergence of Local Degree-Proportional Charging:** Each arc $(i, i + s)$ ($1 \le s \le k$) has exactly $s$ $X$-neighbors $\{(i, i + k + r) : 1 \le r \le s\}$ and $s$ $Y$-neighbors $\{(i + s - k - r, i + s) : 1 \le r \le s\}$ (total degree $2s$ in $H_{\text{charge}}(E_0, G_2)$). Splitting unit mass uniformly across its $2s$ incident neighbors loads the tight gap pair $(0, k + 1)$ from ALL $k$ $X$-senders $(0, s)$ and ALL $k$ $Y$-senders $(k + 1 - s, k + 1)$, yielding exact overload:
   $$\text{load}_{\text{unif}}(0, k + 1) \;=\; 2 \sum_{s=1}^k \frac{1}{2s} \;=\; H_k \;=\; \sum_{s=1}^k \frac{1}{s} \;\sim\; \ln k \;\longrightarrow\; \infty.$$
3. **Exact Global Extreme-Matching Realization:** Matching each arc $(i, i + s)$ exclusively to its extreme $X$-neighbor $(i, i + k + s)$ (weight $\frac{1}{2}$) and extreme $Y$-neighbor $(i - k, i + s)$ (weight $\frac{1}{2}$, also gap step $k + s$) achieves **exact load `1.000000`** on every gap pair of $G_2$! *(Lab Section 1: verified exact for $k = 1..6$, $H_k = 1.000000, 1.500000, 1.833333, 2.083333, 2.283333, 2.450000$.)* $\blacksquare$

---

## 2. Theorem 77B (`PROVED`): Maximal Eulerian + DAG Decomposition $D = H \sqcup F$ & $F$-Suffix Excess Law

For **every** finite oriented graph $D = (V, E)$, greedily removing directed cycles decomposes $D = H \sqcup F$ where $H$ is a maximal Eulerian subgraph ($d^+_H \equiv d^-_H$) and $F = D - H$ is a **DAG** with identical vertex excess $d^+_F(v) - d^-_F(v) = d^+_D(v) - d^-_D(v)$ for all $v \in V$.
1. **Exact $F$-Suffix Excess Identity:** For any topological ordering $w_1, \dots, w_n$ of $F$ and every suffix $U = \{w_k, \dots, w_n\}$ (so $\partial^+_F(U) = \emptyset$),
   $$\sum_{u \in U}\big(d^-_D(u) - d^+_D(u)\big) \;=\; \sum_{u \in U}\big(d^-_F(u) - d^+_F(u)\big) \;=\; |\partial^-_F(U)| \;\ge\; 0.$$
   *(Lab Section 2: verified identically on `40/40` random oriented graphs.)*
2. **Consequences at an Arc-Minimal `DD-SNC` Counterexample $D$ ($\Delta_D(v) \ge 1\;\forall v$):**
   - Every $F$-sink $s \in S_{\text{sink}}(F)$ ($d^+_F(s) = 0$) satisfies $d^-_D(s) = d^+_D(s) + d^-_F(s) \ge d^+_D(s)$, hence $|N^{++}_D(s)| \le d^+_D(s) - d^-_F(s) - 1 < d^+_D(s)$.
   - Consequently, **every `OAI`-good vertex $v^*$ of $D$ lies strictly outside $S_{\text{sink}}(F)$** ($d^+_F(v^*) \ge d^-_F(v^*) + 1 \ge 1$, so $F \ne \emptyset$), and every $F$-suffix $U$ satisfies $\sum_{u \in U}(d^+_D(u) - |N^{++}_D(u)|) \ge |U| + |\partial^-_F(U)|$, even though `OAI` guarantees some $u^* \in U$ with $|N^{++}_{D[U]}(u^*)| \ge d^+_{D[U]}(u^*)$ inside $D[U]$. $\blacksquare$

---

## 3. Clean Stop-Loss Diagnosis: The Exact Single Obstructions Blocking Strike 2

Parking Strike 2 cleanly at the 2-round stop-loss, we have pinned down the exact wall on BOTH targets:

1. **Exact Obstruction on `DD-SNC` ($\alpha = 1$):**
   - **Why `OAI.Deletion` fails (`Barrier 20B` + `Theorem 75`):** Single-sided cut deletion drops $2 d^+ - d^-$ by $2|Q|$ (factor 2, hitting Barrier 17(1)'s uncontradictable factor-2 deficit on $C_{3k+1}^{1..k}$). The ONLY arc deletion dropping $2 d^+ - d^-$ by factor $1$ is an Eulerian subgraph deletion $H$ (`Theorem 75`), which by $|\partial^+_H(S)| = |\partial^-_H(S)|$ necessarily deletes out-arcs outside $S$ and breaks `Deletion.lean`'s subset-potential telescoping.
   - **Why `OAI.Pruning` fails (`Barriers 20A & 20B`):** Single-relation `OAI.Pruning(r)` cannot feed `StrictDDGrowth` into `ExtremalContradiction.lean` because $|L_{r^T}(P)| + |R_{r^T}(Q)|$ drops strictly below $|L_r(P)| + |R_r(Q)|$ at the global max-objective pair (`21 < 25` on 5v $1 \to \{2,3,4\} \to 0 \to 1$), while two-relation $(r, r^T)$ breaks diagonal admissibility on every arc.
   - **Why `Weighted OAI` Peeling fails (`Theorem 77B` + `no-Q1`):** On a non-Eulerian minimal CE, $S_{\text{OAI}}(D)$ is forced strictly outside $S_{\text{sink}}(F)$ and outside $H = \{d^- \ge d^+\}$, and deleting an `OAI`-good vertex $v^*$ ($d^+ > d^-$) shifts $d^- - d^+$ negatively on $V \setminus \{v^*\}$, recovering only Theorem 60(3)'s local private-neighbor ceiling $|P_v(u)| \le 1$.
2. **Exact Obstruction on `Weighted Two-Sided EM-Hall` / `EM-SNC` ($\alpha \to +\infty$):**
   - **Two-Engine Decoupling Wall (`Theorem 74B` + `Theorem 76A` + `Theorem 77A`):** Local Eulerian degree balance (`Theorem 76A`) closes single-row/column $S$ (where $X \cap Y = \emptyset$) but loses a factor of $2$ on $X(S) \cap Y(S)$ when $X(E_0) = Y(E_0) = G_2$ (`100%` overlap on $C_{3k+1}^{1..k}$), and any local degree-split charging diverges as $H_k \sim \ln k$ (`Theorem 77A`). Meanwhile, all-oriented `OAI.Pruning` (`Theorem 74B`) controls $V \times V$ bilinear rank without seeing the linear Eulerian balance equation $A y = A^T y$ (without which `EM-Hall` is false on $T_3$).

**Bottom Line:** Both **`DD-SNC`** and **`Weighted Two-Sided EM-Hall`** remain completely unbroken (`0` violations across every audit, including `15` Eulerian polytopes and `32,368.9×` weight skew), but proving either globally requires a **genuinely new global engine** that simultaneously couples bilinear product-space rank/pruning (`NL = AB`) with linear in/out-degree balance ($A y = A^T y$ or $d^- - d^+$), which lies cleanly outside the 2-round scope of Strike 2.
