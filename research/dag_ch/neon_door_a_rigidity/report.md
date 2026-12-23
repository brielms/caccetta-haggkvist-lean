# Tight Out-Regular Rigidity, Opposing Hall Deficits, and the Rising Boundary of Directed Coffee Drop

**OPEN — Unrestricted `CH(3)`.** This report does not close unrestricted Caccetta–Häggkvist for $r = 3$. No counterexample to `CH(3)`, Tight-Balance Rigidity, Saturated Gap-Product, or Prime Saturated **Rising** Directed Coffee Drop was found. Every result below is labeled strictly `PROVED`, `CONJECTURED-PROMISING`, `BARRIER`, or `OPEN`, and every finite/exact rational certificate is independently verified by [verify_door_a.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_door_a_rigidity/verify_door_a.py) (`EXIT=0` under `python -B -W error`).

---

## Executive Summary

| Track / Result | Status | Headline Finding |
|---|---|---|
| **Door A.1 — Elementary Human Proof of $n = 3d + 1$ Eulerian Rigidity ($d \le 5$)** | **PROVED** | Zero-computer, closed-form human proofs that **every** $d$-out-regular triangle-free digraph on $n = 3d + 1$ vertices is Eulerian for $d \in \{1, 2, 3, 4, 5\}$ ($n \in \{4, 7, 10, 13, 16\}$), without assuming saturation, strong connectivity, or $p > 0$. The $d = 5$ proof introduces a vertex-wise $G_0$ + triangle-blocking cancellation $u \to h \to m \implies m \not\to u$ yielding $11 < 12$ and $5 < 6$. Additionally, the densest $n = 19$ ($d = 6$) case ($O_0 = TT_2 \to C_4$, $|E|=13$) is proved `INFEASIBLE` without saturation (`verify_door_a.py`). |
| **Door A.2 — Exact Identity 1 & Automatic Strict Positivity of $p$ at $n = 3d + 1$** | **PROVED** | At any max-in-degree vertex $v$ ($\deg^-(v) = d + z, z \ge 1$) at $n = 3d + 1$, $e(I_v, O_v) = \binom{z}{2} + \bar{e}(I_v) + \bar{e}(O_v) + e(G_v, G_v) + s(G_v) > 0$. Independently, for **every** $d$-out-regular TF digraph on $n = 3d + 1$, either $v(I+3A) > 1$ (refuting `CH(3)`) or $p = (I+3A^T)^{-1}\mathbf{1} > 0$ strictly at every vertex (6-line LP duality + $\bmod\,3$ proof). This explains why every saturated non-Eulerian $n = 3d + 2$ graph found has $\min(p) < 0$: at $n = 3d + 2$, $v(I+3A)$ can strictly exceed $\lambda = (3d+1)/(3d+2)$ without violating `CH(3)` (confirmed on 25/25 enumerated $n = 11$ graphs: $\min v(B) > 0.945 > 10/11$). |
| **Door A.3 — 4-Block Conservation Law & Structural Barriers on Astra Theorem 2 / §7 `(13)`** | **PROVED / BARRIER** | On any 4-block $C_4[B_0, B_1, B_2, B_3]$ at $n = 3d + 1 + \eta$, $\sum_{j=0}^3 f_j = 4\eta$; if $f_j \ge 0$, then $\eta = 0$ forces Eulerian and $\eta = 1$ ($n = 3d + 2$) still admits **zero** non-Eulerian integer solutions ($80 \nmid (1,-3,9,-27)\cdot(f-\mathbf{1})$ for all 34 nontrivial compositions of $4$). **BARRIER:** On Astra Theorem 2's 4-block graphs ($f_0 < 0$), Identity 1 holds at macroscopic scale $e(I_v, O_v) \approx \frac{13}{32} d^2$, all four dual-law pairings from Astra §7 `(13)` hold with $\Theta(1)$ slack, and Directed Coffee Drop fails ($\mathcal{R} - B = \Delta_{\mathrm{prune}} > 0$ even at $\delta = 0$). |
| **Door C.1 — First Exact Rational Counterexample to Falling Prime Saturated Directed Coffee Drop (`PrimeStair14`)** | **BARRIER (PROVED)** | On the explicit 14-vertex **prime, 4-cycle-saturated, strongly connected, self-converse, binary** TF digraph `PrimeStair14` with strictly positive bilateral equalizers $x, p > 0$, at $t = 11/24$ and $t = 229/500$ ($s < 0$, falling), an exact closed-form rational primal witness certifies $\mathcal{R} - B \ge 3798774167/1578828535062578 > 0$ (and $\ge 7922375500874210039/2238595529699287391490722 > 0$ at $229/500$). **Mechanism:** on a falling branch, $B = (1-t)s/3 + \|p-x\|^2/6$ turns negative while $\mathcal{R} \approx 0$. This proves the **rising ($s > 0$) hypothesis is strictly necessary** even with primality and saturation. |
| **Door C.2 — Prime Saturated *Rising* Directed Coffee Drop Survives `Sat14`-Graft Attacks (`PrimeGraft16`)** | **PROVED (finite) / CONJECTURED-PROMISING** | Decoded `prime[0]`'s self-converse staircase architecture (`TT3, C4, TT3, K2` + 2 diagonals) and grafted shortfall circulants $C_8^{1,3}, C_{11}^{1,2,4}, C_{12}^{1,3,5}, C_{14}^{1,2,3,5}, C_{16}^{1,3,5,7}$ plus 100+ prime-breaking surgeries of `Sat14`. **0 rising prime saturated violations.** New sharpest rising witness **`PrimeGraft16`** ($n = 16$, $C_8^{1,3}$ graft) hits $\mathcal{R} - B \approx -0.000624$ at $t = 19/50$ (`93.9%` of $-\delta$ consumed by pruning slack), certified strictly $< -0.0006$ via exact rational LP dual prices. |
| **Door B — Exact Saturation Complementation & Reverse-Hall Consequences on $(U, T, F)$** | **PROVED** | At any Astra Theorem 1 root $v$ of a least-order saturated CE (or its integral lift $D_0$), $t \to u \iff (O_u \cap F) \cap (I_t \cap F) = \emptyset$ for all $u \in U, t \in T$. Combining with strict cut inequalities `(7)` yields $x(I(Y) \cap U) > x(Y)$ for every nonempty $Y \subseteq F$ with $I(Y) \cap U \subsetneq U$, forcing: (i) $x(I_s \cap U) > x_s$ for every non-common target $s \in F \setminus Z$, (ii) $|I_s \cap U| \ge 2$ for every $s \in F$ on $D_0$, and (iii) $x(I_t \cap F) < x(G_t \cap U)$ for every $t \in T$ with $\emptyset \neq O_t \cap U \subsetneq U$. |

---

## Conventions

All digraphs are finite, nonempty, loopless, oriented (no 2-cycles), and triangle-free (no directed 3-cycles, abbreviated TF). Tails index rows of $A$. For a vertex $v$, write $O_v, I_v, G_v$ for its out-, in-, and non-neighbors (excluding $v$). For vertex subsets $P, Q$, write $e(P, Q) = \sum_{u \in P, w \in Q} A_{uw}$, $e(P) = e(P, P)$, and $\bar{e}(P) = \binom{|P|}{2} - e(P)$ (number of non-edges inside $P$). Following [astra_sat_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_sat_closure/astra_sat_report.md) and [astra_directed_cd_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop/astra_directed_cd_report.md), set
$$G = J - I - A - A^T, \qquad B = I + 3A, \qquad K = B - J, \qquad L = A - A^T, \qquad C_t = I + (2 + t)A + (1 - t)A^T.$$
A TF digraph is **4-cycle-saturated** (or **saturated**) iff $(A^2)_{ij} \ge 1$ for every ordered gap $G_{ij} = 1$.

---

## Part 1 (Door A): Tight Out-Regular Rigidity at $n = 3d + 1$ & Variance Collapse at $n = 3d + 2$

### 1.1. PROVED — Elementary Human Proof of $n = 3d + 1$ Eulerian Rigidity for $d \in \{1, 2, 3, 4, 5\}$

**Theorem 1.1.** *For every $d \in \{1, 2, 3, 4, 5\}$, every $d$-out-regular triangle-free digraph $D$ on $n = 3d + 1$ vertices is Eulerian ($\deg^-(v) = d$ for all $v \in V$). Neither saturation, strong connectivity, nor $p > 0$ is assumed.*

**Proof.** Suppose for contradiction that $D$ is not in-regular. Choose a vertex $v \in V$ of maximum in-degree $\deg^-(v) = d + z$ with integer $z \ge 1$, so $\deg^-(u) \le d + z$ for all $u \in V$. Partition $V \setminus \{v\} = O \sqcup I \sqcup G_0$ where $O = O_v$, $I = I_v$, $G_0 = G_v$. Then
$$|O| = d, \qquad |I| = d + z, \qquad |G_0| = 3d - d - (d + z) = d - z.$$
By triangle-freeness ($v \to O$ and $I \to v$), we have $e(O, I) = 0$. Every $u \in O$ sends all $d$ of its outgoing arcs into $O \cup G_0$, so
$$\deg^+_O(u) = d - \deg^+_{G_0}(u) \ge d - |G_0| = z \qquad (\forall u \in O). \tag{1.1}$$

- **Cases $d \in \{1, 2, 3\}$.** Any finite TF digraph with $\delta^+ \ge 1$ contains a directed cycle of length at least $4$, hence has at least $4$ vertices. Since $|O| = d \le 3$ and $\delta^+(O) \ge z \ge 1$, this is impossible.

- **Case $d = 4$ ($n = 13$).** Here $|O| = 4$ and $\delta^+(O) \ge z \ge 1$. A 4-vertex TF digraph with $\delta^+ \ge 1$ must have $z = 1$ and $O \cong C_4$ (indeed $\sum_{u \in O} \deg^+_O(u) \le \binom{4}{2} = 6 < 8$ rules out $z \ge 2$, and any chord on $C_4$ creates a directed triangle). Thus $|O| = 4$, $|I| = 5$, $|G_0| = 3$, $\deg^-(u) \le 5$ everywhere, every $u \in O$ has $\deg^+_O(u) = 1$, and therefore **$O \to G_0$ is a complete join** ($e(O, G_0) = 12$, $e(G_0, O) = 0$).
  1. Every $g \in G_0$ receives $4$ arcs from $O$ and has $\deg^-(g) \le 5$, so summing over $G_0$ gives
     $$e(G_0) + e(I, G_0) \le 3 \cdot 5 - 12 = 3. \tag{1.2}$$
  2. Since $|G_0| = 3$ and $G_0$ is TF, $G_0$ is acyclic and has a sink $g^* \in G_0$ ($\deg^+_{G_0}(g^*) = 0$). Since $e(G_0, O) = 0$ and $g^* \not\to v$, all $4$ out-arcs of $g^*$ enter $I$. Let $W := O(G_0) \cap I$. Then $|W| \in \{4, 5\}$.
  3. Because $O \to G_0$ is complete, no vertex $w \in W$ can send an arc to any $u \in O$ (else $u \to g \to w \to u$ is a triangle). Thus every $w \in W$ sends $1$ arc to $v$ and its remaining $3$ arcs into $(W \setminus \{w\}) \cup (I \setminus W) \cup G_0$, giving
     $$3|W| = e(W) + e(W, I \setminus W) + e(W, G_0) \le \binom{|W|}{2} + |W|(5 - |W|) + e(W, G_0). \tag{1.3}$$
  4. On the other hand, $e(G_0, W) = e(G_0, I) = 3 \cdot 4 - e(G_0) = 12 - e(G_0)$. By orientation (no digons between $G_0$ and $W$), $e(W, G_0) \le 3|W| - e(G_0, W) = 3|W| - 12 + e(G_0)$. Adding this to $e(W, G_0) \le e(I, G_0) \le 3 - e(G_0)$ from (1.2) cancels $e(G_0)$:
     $$2 e(W, G_0) \le 3|W| - 9. \tag{1.4}$$
  5. Checking both values of $|W|$:
     - If $|W| = 4$: (1.4) gives $e(W, G_0) \le 1$, whereas (1.3) gives $12 \le 6 + 4 + 1 = 11$, contradiction.
     - If $|W| = 5$: (1.2) gives $e(W, G_0) \le 3$, whereas (1.3) gives $15 \le 10 + 0 + 3 = 13$, contradiction.

- **Case $d = 5$ ($n = 16$).**
  - **Step 1 ($z = 1$).** Suppose $z \ge 2$. Then $|O| = 5$ and $\deg^+_O(u) \ge 2$ for all $u \in O$, so $e(O) \ge 10 = \binom{5}{2}$, forcing $O$ to be a $2$-out-regular tournament on $5$ vertices. Fix any $x \in O$; then $|O_x \cap O| = |I_x \cap O| = 2$. Some arc $a \to b$ joins the two vertices of $O_x \cap O$; then $b$ cannot send to $x$ or $a$, so $b$ sends both of its out-arcs to $I_x \cap O$, creating two directed triangles. Contradiction. Hence $z = 1$, $|O| = 5$, $|I| = 6$, $|G_0| = 4$, and $\deg^-(u) \le 6$ for all $u \in V$.
  - **Step 2 (Classification of $O$).** Since $\delta^+(O) \ge 1$ and $O$ is TF on $5$ vertices, let $C$ be a shortest directed cycle in $O$ ($|C| \in \{4, 5\}$).
    - If $|C| = 5$: $O$ has no directed $C_4$, so $C_5$ admits no backward chord (triangle) and no forward-2 chord (which would form a $C_4$); hence $O \cong C_5$, with out-degree sequence $(1,1,1,1,1)$.
    - If $|C| = 4$ ($1 \to 2 \to 3 \to 4 \to 1$, no chords) with 5th vertex $x$: each $y \in C$ has $\deg^+_O(y) = 1 + \mathbb{1}_{y \to x}$. Two opposite vertices of $C$ cannot both send to $x$ (e.g. $1,3 \to x$ forces $x \not\to 2,4$ by TF and $x \not\to 1,3$ by orientation, giving $\deg^+_O(x) = 0$). Hence at most two vertices of $C$ send to $x$:
      - If $0$ vertices of $C$ send to $x$: all four vertices of $C$ have $\deg^+_O = 1$ and $1 \le \deg^+_O(x) \le 4$.
      - If $1$ vertex of $C$ sends to $x$ (say $1 \to x$): then $x \not\to 4$ (TF) and $x \not\to 1$, so $\deg^+_O(x) \in \{1, 2\}$, giving out-degrees $(1,1,1,1,2)$ or $(1,1,1,2,2)$.
      - If $2$ adjacent vertices of $C$ send to $x$ (say $1, 2 \to x$): then $x \not\to 4, 1, 2$, so $x \to 3$ uniquely, giving out-degrees $(1,1,1,2,2)$.

    Let $\Delta := e(O) - 5$ and $O_{\mathrm{full}} := \{u \in O : \deg^+_O(u) = 1\}$ (each $u \in O_{\mathrm{full}}$ sends arcs to **all 4** vertices of $G_0$), and $O_{\mathrm{bad}} := O \setminus O_{\mathrm{full}}$. Thus $O$ falls into exactly two types:
    - **Type I:** $|O_{\mathrm{full}}| \ge 4$, $O_{\mathrm{bad}} \subseteq \{u^*\}$, $\Delta \in \{0, 1, 2, 3\}$ ($u^*$ misses $\Delta$ vertices of $G_0$).
    - **Type II:** $|O_{\mathrm{full}}| = 3$, $O_{\mathrm{bad}} = \{u_1, u_2\}$, $\Delta = 2$ ($u_1$ misses one vertex $m_1 \in G_0$ and $u_2$ misses one vertex $m_2 \in G_0$).

    In both types, $e(O, G_0) = 20 - \Delta$, and the set $H := \{g \in G_0 : \deg^-_O(g) = 5\}$ of vertices hit by all of $O$ has size $|H| = 4 - \Delta \ge 1$ (Type I) or $|H| \in \{2, 3\}$ (Type II). Every $h \in H$ satisfies $\deg^+_O(h) = 0$.

  - **Step 3 ($|W| \in \{4, 5, 6\}$).** Put $W := O(G_0) \cap I$ and $Y := I \setminus W$. If $G_0$ has no sink, then $G_0 \cong C_4$ ($\deg^+_{G_0} \equiv 1$); any $h \in H$ sends $0$ arcs to $O$, $1$ to $G_0$, hence $4$ to $W$, so $|W| \ge 4$. If $G_0$ is acyclic, let $g^*$ be its sink ($\deg^+_{G_0}(g^*) = 0$): in Type I, $\deg^+_O(g^*) \le 1$, so $g^*$ sends $\ge 4$ arcs to $W$; in Type II, if $\deg^+_O(g^*) = 2$ then both $u_1, u_2$ miss $g^*$, so the other $3$ vertices of $G_0$ belong to $H$, and the second-last vertex of the topological order sends $\le 1$ arc to $G_0$ and $0$ to $O$, hence $\ge 4$ arcs to $W$. Thus $|W| \in \{4, 5, 6\}$.

  - **Step 4 (Killing $|W| = 6$).** Here $W = I$, so $e(I, O_{\mathrm{full}}) = 0$. From $\sum_{g \in G_0} \deg^-(g) \le 24$ and $e(O, G_0) = 20 - \Delta$, we have $e(I, G_0) \le 4 + \Delta - e(G_0)$. Pick $h_1 \in H$ minimizing $\deg^+_{G_0}(h_1)$; then $h_1$ sends $5 - \deg^+_{G_0}(h_1)$ arcs into $I$, none of whose heads can send to any $u \in O_{\mathrm{bad}}$ (since $u \to h_1$). Hence for every $u \in O_{\mathrm{bad}}$, $e(I, \{u\}) \le 6 - (5 - \deg^+_{G_0}(h_1)) = 1 + \deg^+_{G_0}(h_1)$.
    - In Type I: $e(I, O) \le 1 + \deg^+_{G_0}(h_1) \le 1 + e(G_0)$, so $e(I, G_0) + e(I, O) \le 5 + \Delta \le 8$.
    - In Type II ($\Delta = 2, |H| \ge 2$): $2 \deg^+_{G_0}(h_1) \le \sum_{h \in H} \deg^+_{G_0}(h) \le e(G_0)$, so $e(I, O) \le 2 + 2\deg^+_{G_0}(h_1) \le 2 + e(G_0)$, giving $e(I, G_0) + e(I, O) \le (6 - e(G_0)) + (2 + e(G_0)) = 8$.

    In both types, $e(I) = 6 \cdot 4 - e(I, G_0) - e(I, O) \ge 24 - 8 = 16 > 15 = \binom{6}{2}$, contradiction.

  - **Step 5 (Out-degree cap on $W \cup Y$).** Every $w \in W$ sends $1$ arc to $v$ and $0$ to $O_{\mathrm{full}}$, so $\deg^+_{W \cup Y}(w) \le 4$ and $4|W| = e(W) + e(W, Y) + e(W, G_0) + e(W, O_{\mathrm{bad}})$.
    - **If $|W| = 4$ ($|Y| = 2$):** Either $W \cong C_4$ ($e(W) = 4 \implies e(W) + e(W, Y) \le 4 + 8 = 12$), or $W$ is acyclic with topological order $w_1, w_2, w_3, w_4$, in which case $\deg^+_{W \cup Y}(w_k) \le \min(4, (4-k) + 2)$ gives $e(W) + e(W, Y) \le 4 + 4 + 3 + 2 = 13$. Hence
      $$e(W, G_0) + e(W, O_{\mathrm{bad}}) \ge 16 - 13 = 3 \qquad (|W| = 4). \tag{1.5}$$
    - **If $|W| = 5$ ($|Y| = 1$):** Either $W$ contains a $C_4$ or $C_5$ (by Step 2, adding a sink to $C_4$ also gives $\le 8$ edges, so $e(W) \le 8 \implies e(W) + e(W, Y) \le 8 + 5 = 13$), or $W$ is acyclic with topological order $w_1, \dots, w_5$, in which case $\deg^+_{W \cup Y}(w_k) \le \min(4, (5-k) + 1)$ gives $e(W) + e(W, Y) \le 4 + 4 + 3 + 2 + 1 = 14$. Hence
      $$e(W, G_0) + e(W, O_{\mathrm{bad}}) \ge 20 - 14 = 6 \qquad (|W| = 5). \tag{1.6}$$

  - **Step 6 (Vertex-wise $G_0$ + triangle-blocking cancellation for $|W| \in \{4, 5\}$).** For every $g \in G_0$, we have the two vertex-wise bounds:
    $$\deg^-_W(g) \le |W| - \deg^+_W(g) = |W| - 5 + \deg^+_{G_0}(g) + \deg^+_O(g) \quad\text{(no digons with }W\text{)}, \tag{B1}$$
    $$\deg^-_W(g) \le 6 - \deg^-_O(g) - \deg^-_{G_0}(g) \quad\text{(since }\deg^-(g) \le 6\text{)}. \tag{B2}$$
    Furthermore, **triangle-blocking inside $O \to G_0 \to G_0$:** if $u \in O_{\mathrm{bad}}$ hits $h \in G_0$ and $h \to m \in G_0$, then $m \not\to u$ (else $u \to h \to m \to u$ is a triangle). Write $M := G_0 \setminus H$.

    - **Type I ($\Delta \in \{0, 1, 2, 3\}$, $|H| = 4 - \Delta \ge 1$, $|M| = \Delta$).** Sum $2 \times \text{(B2)}$ over $h \in H$ ($\deg^-_O(h) = 5$) and $\text{(B1)} + \text{(B2)}$ over $m \in M$ ($\deg^-_O(m) = 4$). Since internal edges of $M$ cancel in $\sum_{m \in M}(\deg^+_{G_0}(m) - \deg^-_{G_0}(m)) = e(M, H) - e(H, M)$ and $\sum_{h \in H} \deg^-_{G_0}(h) = e(H) + e(M, H)$, we obtain
      $$2 e(W, G_0) \le 2(4 - \Delta) + \Delta(|W| - 3) - e(H, M) - e(M, H) - 2e(H) + e(M, \{u^*\}). \tag{1.7}$$
      By triangle-blocking, $e(M, \{u^*\}) \le \Delta - |O(H) \cap M|$. Choose $h_1 \in H$ minimizing $d_1 := \deg^+_{G_0}(h_1)$. Then $e(W, \{u^*\}) \le d_1 + |W| - 5$. Moreover, $e(H, M) + e(H) \ge (4 - \Delta)d_1$ and $|O(H) \cap M| + e(H) \ge |O(h_1) \cap M| + \deg^+_H(h_1) = d_1$, so
      $$e(H, M) + 2e(H) + |O(H) \cap M| \ge (5 - \Delta)d_1 \ge 2 d_1 \qquad (\text{since } \Delta \le 3). \tag{1.8}$$
      Substituting (1.8) into (1.7) and adding $2 e(W, \{u^*\}) \le 2d_1 + 2(|W| - 5)$ cancels $2d_1$:
      $$2\bigl(e(W, G_0) + e(W, \{u^*\})\bigr) \le 8 + \Delta(|W| - 4) + 2(|W| - 5) - e(M, H) - (3 - \Delta)d_1. \tag{1.9}$$
      - For $|W| = 5$: (1.9) gives $2(e(W, G_0) + e(W, \{u^*\})) \le 8 + \Delta \le 11 < 12$, contradicting (1.6) for **all** $\Delta \in \{0, 1, 2, 3\}$ simultaneously!
      - For $|W| = 4$: (1.9) gives $2(e(W, G_0) + e(W, \{u^*\})) \le 6 - e(M, H) - (3 - \Delta)d_1$. Since $\deg^+_W(h_1) = 5 - d_1 \le |W| = 4$, we have $d_1 \ge 1$. Thus to match $2 \cdot 3 = 6$ in (1.5), equality must hold throughout: $\Delta = 3$ (so $H = \{h_1\}$, $|M| = 3$), $e(M, \{h_1\}) = 0$, $\deg^-_W(h_1) = 1$, and every $m \in M$ must satisfy equality in both (B1) and (B2): $-1 + \deg^+_{G_0}(m) + \deg^+_O(m) = \deg^-_W(m) = 2 - \deg^-_{G_0}(m)$. Since $|M| = 3$ is TF, $M$ is acyclic and has a sink $m_{\mathrm{snk}}$ with $\deg^+_{G_0}(m_{\mathrm{snk}}) = \deg^+_M(m_{\mathrm{snk}}) = 0$. Then (B1) gives $\deg^-_W(m_{\mathrm{snk}}) \le -1 + \deg^+_O(m_{\mathrm{snk}}) \le 0$, forcing $\deg^-_W(m_{\mathrm{snk}}) = 0$, $\deg^+_O(m_{\mathrm{snk}}) = 1$ (so $h_1 \not\to m_{\mathrm{snk}}$), $\deg^-_M(m_{\mathrm{snk}}) = 2$ (both other vertices $m_1, m_2 \in M$ send to $m_{\mathrm{snk}}$), and $\deg^+_W(m_{\mathrm{snk}}) = 5 - 1 = 4 = |W|$ ($m_{\mathrm{snk}} \to W$ is complete!). Since $d_1 \ge 1$ and $h_1 \not\to m_{\mathrm{snk}}$, some $m_1 \in O(h_1) \cap M$ has $h_1 \to m_1 \to m_{\mathrm{snk}}$. Because $m_{\mathrm{snk}} \to W$ is complete, triangle-freeness ($m_1 \to m_{\mathrm{snk}} \to w \to m_1$) forces $\deg^-_W(m_1) = 0$. Yet equality in (B2) for $m_1$ requires $\deg^-_{G_0}(m_1) = 2$, so $m_2 \to m_1$, giving $\deg^+_M(m_1) = 1$ and $\deg^+_O(m_1) = 0$ (blocked by $h_1 \to m_1$); then (B1) gives $\deg^-_W(m_1) = -1 + 1 + 0 = 0$, while for $m_2$ (which sends to both $m_1$ and $m_{\mathrm{snk}}$), $m_2 \to m_{\mathrm{snk}} \to W$ ALSO forces $\deg^-_W(m_2) = 0$, whereas $\deg^-_{G_0}(m_2) \le 1$ (only possibly $h_1 \to m_2$) gives $2 - \deg^-_{G_0}(m_2) \ge 1 > 0$, contradicting equality in (B2) for $m_2$!

    - **Type II ($\Delta = 2$, $O_{\mathrm{bad}} = \{u_1, u_2\}$ missing $m_1, m_2 \in G_0$).**
      - *Subcase IIa ($m_1 = m_2 = m$, $|H| = 3$, $|M| = 1$).** Summing $2 \times \text{(B2)}$ on $H$ and $\text{(B1)} + \text{(B2)}$ on $m$ ($\deg^-_O(m) = 3, \deg^+_O(m) \le 2$) gives
        $$2 e(W, G_0) \le 6 + (|W| - 2) - e(H, \{m\}) - e(\{m\}, H) - 2e(H) + \deg^+_O(m).$$
        Let $d_1 = \min_{h \in H} \deg^+_{G_0}(h)$; since $H$ has size $3$ (acyclic), its internal sink $h_s \in H$ satisfies $\deg^+_{G_0}(h_s) = \mathbb{1}_{h_s \to m} \le 1$, so $d_1 \in \{0, 1\}$.
        - If $d_1 = 0$: $\deg^+_W(h_s) = 5 \implies |W| = 5$, $e(W, O_{\mathrm{bad}}) = 0$, and $2e(W, G_0) \le 6 + 3 + 2 = 11 < 12$, contradicting (1.6).
        - If $d_1 = 1$: then $h_s \to m$, which blocks both $u_1$ and $u_2$ ($\deg^+_O(m) = 0$), and $e(H, \{m\}) + 2e(H) \ge e(H, \{m\}) + e(H) \ge 3$. Thus $2e(W, G_0) \le 6 + (|W| - 2) - 3 = |W| + 1$, while $2 e(W, O_{\mathrm{bad}}) \le 4(|W| - 4)$. For $|W| = 4$: $5 + 0 < 6$; for $|W| = 5$: $6 + 4 = 10 < 12$. Contradiction.
      - *Subcase IIb ($m_1 \neq m_2$, $|H| = 2$, $M = \{m_1, m_2\}$).* Summing $2 \times \text{(B2)}$ on $H$ and $\text{(B1)} + \text{(B2)}$ on $M$ ($\deg^-_O(m_j) = 4, \deg^+_O(m_j) \le 1$) gives
        $$2 e(W, G_0) \le 4 + 2(|W| - 3) - e(H, M) - e(M, H) - 2e(H) + e(M, O_{\mathrm{bad}}).$$
        Let $h_s \in H$ be a sink of $H$ ($\deg^+_H(h_s) = 0$), and $d_1 = \min_{h \in H} \deg^+_{G_0}(h) \le \deg^+_{G_0}(h_s) \le |M| = 2$.
        - If $d_1 = 0$: $|W| = 5$, $e(W, O_{\mathrm{bad}}) = 0$, and $2e(W, G_0) \le 4 + 4 + 2 = 10 < 12$.
        - If $d_1 = 1$: then $h_s$ sends an arc into $M$ (blocking $\ge 1$ arc of $M \to O_{\mathrm{bad}}$, so $e(M, O_{\mathrm{bad}}) \le 1$) and $e(H, M) + 2e(H) \ge 2$. Hence $2e(W, G_0) \le 2|W| - 3$ (so $e(W, G_0) \le |W| - 2$), while $e(W, O_{\mathrm{bad}}) \le 2(|W| - 4)$. For $|W| = 4$: $2 + 0 < 3$; for $|W| = 5$: $3 + 2 = 5 < 6$.
        - If $d_1 = 2$: then $h_s \to m_1$ and $h_s \to m_2$, blocking **both** $m_1 \not\to u_1$ and $m_2 \not\to u_2$ (so $e(M, O_{\mathrm{bad}}) = 0$ and $\deg^+_O(m_1) = \deg^+_O(m_2) = 0$), and $e(H, M) + 2e(H) \ge 4$, giving $2e(W, G_0) \le 2|W| - 6$ (i.e. $e(W, G_0) \le |W| - 3$). Relabeling if needed so $m_2 \not\to m_1$, since $h_s \to m_2$ forbids $m_2 \to h_s$, we have $\deg^+_{G_0}(m_2) \le 1$ (only possibly to the other vertex of $H$). Because $u_1 \to m_2$ and $\deg^+_O(m_2) = 0$, $m_2$ sends $\ge 4$ arcs into $W$, forcing $e(W, \{u_1\}) \le |W| - 4$; meanwhile $u_2 \to h_s$ gives $e(W, \{u_2\}) \le |W| - 3$. Thus $e(W, G_0) + e(W, O_{\mathrm{bad}}) \le (|W| - 3) + (|W| - 4) + (|W| - 3) = 3|W| - 10$, which is $2 < 3$ at $|W| = 4$ and $5 < 6$ at $|W| = 5$.

This exhausts all cases and completes the proof. $\square$

*Note on $n = 19$ ($d = 6$).* Together with the earlier `check_n19_d6.py` refutations of the $C_5$ and $C_6$ cases, [verify_door_a.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_door_a_rigidity/verify_door_a.py) exhaustively proves the single densest $C_4$ subcase ($O_0 = TT_2 \to C_4$, $|E(O_0)| = 13$, $\deg^+_{O_0} = (1,1,1,1,4,5)$) `INFEASIBLE` without saturation (`~10s`).

---

### 1.2. PROVED — Exact Identity 1 and Automatic Strict Positivity of $p$ at $n = 3d + 1$

**Theorem 1.2 (Exact Cross-Arc Identity for All $d, z$).** *Let $D$ be any $d$-out-regular TF digraph on $n = 3d + 1$ vertices with maximum in-degree $\deg^-(v) = d + z$ ($z \ge 1$), and partition $V \setminus \{v\} = O \sqcup I \sqcup G_0$. Let $s(G_0) := (d - z)(d + z) - \sum_{g \in G_0} \deg^-(g) \ge 0$ be the in-degree slack of $G_0$. Then*
$$\boxed{\; e(I, O) = \frac{z(z - 1)}{2} + \bar{e}(I) + \bar{e}(O) + e(G_0) + s(G_0) > 0. \;} \tag{1.10}$$
*(On a strict integral lift $D_0$ of order $n_0 = 1 + 3d - \Delta$ with $\Delta \ge 1$, the exact shift $+\Delta(d + z)$ adds to the right side.)*

**Proof.** Using $e(O, I) = 0$ and $\bar{e}(O) = \binom{d}{2} - e(O)$ gives $e(O, G_0) = d^2 - e(O) = \frac{d^2 + d}{2} + \bar{e}(O)$. From $\sum_{g \in G_0} \deg^-(g) = (d - z)(d + z) - s(G_0)$ we get
$$e(I, G_0) = d^2 - z^2 - s(G_0) - e(G_0) - e(O, G_0) = \frac{d^2 - d - 2z^2}{2} - s(G_0) - e(G_0) - \bar{e}(O).$$
On $I$ (size $d + z$), every vertex sends $1$ arc to $v$, so
$$e(I, O) + e(I, G_0) = (d + z)(d - 1) - \binom{d + z}{2} + \bar{e}(I) = \frac{d^2 - d - z^2 - z}{2} + \bar{e}(I).$$
Subtracting the two identities yields (1.10). Finally, any terminal strong component $C \subseteq O$ has $\delta^+(C) \ge z \ge 1$; by unconditional OAI on $C$, $\sum_{u \in C} g_C(u) \ge \sum_{u \in C} d_C(u)$, so $\bar{e}(O) \ge \bar{e}(C) = \frac{1}{2}\sum_{u \in C} g_C(u) \ge \frac{1}{2}|C|z \ge 2 > 0$. $\square$

**Theorem 1.3 (Automatic Strict Positivity of $p$ at $n = 3d + 1$).** *Let $D$ be **any** $d$-out-regular TF digraph on $n = 3d + 1$ vertices (with no saturation or strong-connectivity hypothesis), and let $B = I + 3A$. Then either:*
1. *$v(B) > 1$ (so $D$ itself refutes unrestricted `CH(3)`), or*
2. *$v(B) = 1$, and the unique solution $p = B^{-T}\mathbf{1}$ satisfies $p_i > 0$ **strictly** for every $i \in V$.*

**Proof.** Since $x = \frac{1}{n}\mathbf{1} > 0$ obeys $Bx = \mathbf{1}$, we have $v(B) \ge 1$. Suppose $v(B) = 1$. By finite LP duality, there exists a probability vector $p \in \Delta_n$ ($p \ge 0$, $\mathbf{1}^T p = 1$) with $B^T p \le \mathbf{1}$. Pairing against $x > 0$ gives
$$1 = p^T \mathbf{1} = p^T B x = x^T B^T p \le x^T \mathbf{1} = 1.$$
Because every $x_i > 0$, equality must hold in every coordinate: $B^T p = \mathbf{1}$. Since $B^T = I + 3A^T \equiv I \pmod 3$, we have $D := \det(B^T) \equiv 1 \pmod 3 \neq 0$, so $p = B^{-T}\mathbf{1} = u / D$ is unique, where $u = \operatorname{adj}(B^T)\mathbf{1} \in \mathbb{Z}^n$ satisfies $u \equiv B^T u = D\mathbf{1} \equiv \mathbf{1} \pmod 3$. Thus $u_i \not\equiv 0 \pmod 3$, so $p_i \neq 0$ for all $i$. Combined with $p \ge 0$, this forces $p_i > 0$ strictly for every $i \in V$. $\square$

**Exact Diagnosis of Negative $p$ at $n = 3d + 2$ (`PROVED` + Verified).** Theorem 1.3 explains why every non-Eulerian saturated $n = 3d + 2$ graph discovered in our CP-SAT probes (`n = 11, 14`) had negative coordinates in $p = \lambda B^{-T}\mathbf{1}$ ($\min(p) = -2.18, -4.15$, or $-0.0327$ at min-variance $n = 14$): at $n = 3d + 2$, the uniform row score is $\lambda = \frac{3d + 1}{3d + 2} < 1$, so a non-Eulerian graph can satisfy $v(B) \in (\lambda, 1]$ **without violating `CH(3)`**! Whenever $v(B) > \lambda$, the uniform vector $x = \frac{1}{n}\mathbf{1}$ is suboptimal for $v(B)$, so $B^T p = \lambda \mathbf{1}$ cannot admit a nonnegative solution $p \ge 0$ (else $v(B) \le \lambda$). Indeed, in [verify_door_a.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_door_a_rigidity/verify_door_a.py), at $n = 11$ ($d = 3$), $z = 2$ is `INFEASIBLE`, and **25/25** enumerated saturated non-Eulerian $z = 1$ graphs satisfy $\min(p) < 0$ (worst $\min(p) = -0.3919$) and $v(B) \ge 0.945951 > 10/11 = 0.909091$.

---

### 1.3. PROVED & BARRIERS — 4-Block Conservation Law and Limits of Door A's Local / Cut Tools

**Proposition 1.4 (Exact 4-Block Conservation Law & $\eta = 1$ Modular Obstruction — `PROVED`).** *Consider any 4-block graph $C_4[B_0, B_1, B_2, B_3]$ of order $n = \sum_{j=0}^3 w_j = 3d + 1 + \eta$ where each block $B_j$ is $k_j$-out-regular ($k_j = d - w_{j+1}$) with shortfall $f_j := w_j - (1 + 3k_j)$. Then:*
1. *$\sum_{j=0}^3 f_j = 4\eta$.*
2. *If every block satisfies `CH(3)` ($f_j \ge 0$ for all $j$), then:*
   - *At $\eta = 0$ ($n = 3d + 1$): $f_0 = f_1 = f_2 = f_3 = 0$ and $w_0 = w_1 = w_2 = w_3$ (Eulerian).*
   - *At $\eta = 1$ ($n = 3d + 2$): there are **zero** non-Eulerian integer solutions! Indeed writing $\delta_j = w_j - n/4$ gives $(I + 3A_{C_4})\delta = f - \mathbf{1}$ with $\sum f_j = 4$, whose unique solution $\delta_0 = \frac{1}{-80}(1, -3, 9, -27)\cdot(f - \mathbf{1})$ is integral for **none** of the $34$ nontrivial nonnegative integer compositions of $4$ (verified exhaustively in `verify_door_a.py`).*
   - *For general $\eta \ge 0$: $\max_j |\delta_j| \le 2\eta$, so $\operatorname{Var}_x(l) = O((\eta/n)^2) \to 0$ whenever $\eta = o(n)$.*

**BARRIER A1 (Why local $O \to G_0 \to I$ degree counting fails at large $d$).** On Astra Theorem 2's 4-block construction $C_4[B_0, B_1, B_2, B_3]$ at $n = 3d + 1$ (and already on the Eulerian $C_4$ fractal), a vertex $v \in B_3$ has $O_v = B_0 \cup O_3$, $G_v = B_1 \cup G_3$, $I_v = B_2 \cup I_3$ with $|B_j| \approx \frac{3}{4}d$ and $|O_3|, |I_3|, |G_3| \approx \frac{1}{4}d$. Here $B_2 \to O_3$ and $I_3 \to B_0$ are complete joins unblocked by $B_0 \to B_1 \to B_2$, giving $e(I_v, O_v) \approx (\frac{3}{16} + \frac{3}{16} + \frac{1}{32})d^2 = \frac{13}{32}d^2$, which matches $\bar{e}(I_v) + \bar{e}(O_v) + e(G_v) \approx (\frac{3}{32} + \frac{3}{32} + \frac{7}{32})d^2 = \frac{13}{32}d^2$ in (1.10) to leading order. Thus $n = 13, 16, 19$ die only because $|O_v| \le 6$ forces $O_v$'s terminal core to have size $\ge 4$ leaving too few vertices in $O_3$ to carry $e(I_v, O_v)$.

**BARRIER A2 (Why Astra §7 `(13)` dual-law pairings alone do not close Door A).** In Astra §7 `(13)`, the four dual laws $(q^+_{\mathrm{in}}, q^+_{\mathrm{out}}, q^-_{\mathrm{in}}, q^-_{\mathrm{out}})$ paired against $(x, p)$ yield $3(q^+_{\mathrm{in}})^T A_{+-} x_{P_-} \ge \beta - \eta/n$ and its three counterparts. On Astra's 4-block model ($P_+ = B_3 \cup 0_+$, $P_- = 0_- \cup B_1 \cup B_2$, with $x(0_+) = \theta/4$), the terminal block of $P_+$ is $0_+$ (sending all of $B_1$, mass $\approx 1/4$, plus internal arcs $0_+ \to 0_-$ into $P_-$), giving $3(q^+_{\mathrm{in}})^T A_{+-} x_{P_-} \ge 3/4 > 3/4 - \theta/4 = \beta$, and the other three pairings similarly hold with $\Theta(1)$ slack ($\ge \theta/4$ or $\ge 1/4$).

**BARRIER A3 (Why Directed Coffee Drop `R ≤ B` cannot close Door A).** On Astra Theorem 2's non-prime 4-block graph at $n = 3d + 1$ ($\delta = 0$), the outer $C_4$ structure has zero external pruning slack, while each regular shortfall block $B_j$ ($j \in \{1, 2, 3\}$, shortfall $f_j \approx \frac{a}{3} w_j > 0$) contributes internal pruning slack $+x(B_j)^2 (f_j / w_j) > 0$ (matching the exact block-slack calculation of [astra_directed_cd_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop/astra_directed_cd_report.md) §4 on `Sat14`), and Block 0 has nonnegative internal pruning slack by OAI. Hence $\mathcal{R} - B = \delta + \frac{1}{2}(\Delta_{\mathrm{prune}} + \Delta_{\mathrm{prune}}^T) \ge \sum_{j=1}^3 x(B_j)^2 (f_j / w_j) > 0$ even at $\delta = 0$. Therefore Directed Coffee Drop **requires primality** and cannot refute Door A's non-prime 4-block graphs.

---

## Part 2 (Door C): Exact Falling Prime-Saturated Counterexample & Sharpest Rising Boundary of Directed Coffee Drop

Recall from [astra_directed_cd_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop/astra_directed_cd_report.md) §§1–3 and [astra_sat_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_sat_closure/astra_sat_report.md) §6.1 that for positive equalizers $C_t x = C_t^T p = \lambda \mathbf{1}$ ($\delta = \lambda - 1$, $s = \lambda' = p^T L x$),
$$\delta \le \mathcal{R} - B, \qquad \mathcal{R} = \tfrac{1}{2}\bigl(R_A(x, p; p) + R_{A^T}(p, x; x)\bigr), \qquad B = \frac{(1 - t)s}{3} + \frac{\|p - x\|^2}{6}. \tag{2.1}$$

### 2.1. BARRIER (PROVED) — First Exact Rational Counterexample to Falling Prime Saturated Directed Coffee Drop (`PrimeStair14`)

Decoding the leading 12-vertex rising extremizer `prime[0]` from [attack2_p4_checkpoint.json](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/gpu_attack2_sat_rigidity/attack2_p4_checkpoint.json) reveals a general self-converse 4-block staircase construction with blocks $B_0 = TT_3 = \{0 \to 1 \to 2,\ 0 \to 2\}$, $B_1$ (self-converse, split $L_1 \sqcup H_1$), $B_2 = TT_3 = \{c_0 \to c_1 \to c_2,\ c_0 \to c_2\}$, and $B_3$ (self-converse, split $L_3 \sqcup H_3$), with block joins modified so that $0$ skips $H_1$, $L_1$ skips $c_2$, $c_0$ skips $H_3$, $L_3$ skips $2$, plus the two transitive-triangle diagonal arcs $2 \to c_0$ and $c_2 \to 0$. Choosing $B_1 = C_4, B_3 = K_2$ reproduces `prime[0]`.

**Theorem 2.1 (Exact Falling Counterexample — `PROVED`).** *Let `PrimeStair14` be the 14-vertex staircase graph with $B_1 = C_4$ ($H_1 = \{5, 6\}$) and $B_3 = C_4$ ($H_3 = \{12, 13\}$). Then:*
1. *`PrimeStair14` is triangle-free, 4-cycle-saturated, strongly connected, **prime**, and self-converse under the involution $\tau = (9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 13, 12, 11, 10)$.*
2. *At both $t = 11/24$ and $t = 229/500$, `PrimeStair14` has strictly positive bilateral equalizers $x > 0, p = \tau^* x > 0$ with $\lambda < 1$, falling derivative $s < 0$, and negative allowance $B < 0$.*
3. *The explicit rational primal feasible point $(P, Q, U, V)$ defined by setting $P = 1$ on the 22 arcs*
   $$\{(0,1),(0,2),(1,2),(1,3..6),(2,3..6),(7,8),(7,9),(8,9),(8,10..13),(9,10..13)\},$$
   *setting $Q_{is} = b_s / p_i$ on the 6 arcs $(12,0),(0,1),(1,2),(6,7),(6,8),(8,9)$ (where $b_s = \max_{T \subseteq I_s}[p(T) - x(Y_s(T))]$) and $0$ elsewhere, and taking minimal coverages $U_{ik} = \max_{i \to j \to k} P_{ij}$, $V_{ik} = \max_{i \to j \to k} Q_{ij}$, satisfies every box, coverage, conflict ($U_{ik} + V_{ki} \le 1$), and all $2^{|I_s|}$ incoming subset cuts in every column $s$, proving in exact rational arithmetic:*
   $$\mathcal{R} - B \;\ge\; \frac{3798774167}{1578828535062578} \approx +2.406071 \times 10^{-6} > 0 \qquad (t = 11/24),$$
   $$\mathcal{R} - B \;\ge\; \frac{7922375500874210039}{2238595529699287391490722} \approx +3.538994 \times 10^{-6} > 0 \qquad (t = 229/500).$$

**Proof & Exact Mechanism.** Verified completely in exact `sympy.Rational` arithmetic by `verify_primestair14()` in [verify_door_a.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_door_a_rigidity/verify_door_a.py) (by $\tau$-symmetry, $R_{A^T}(p, x; x) = R_A(x, p; p) = \mathcal{R}$). On this falling branch ($s \approx -0.009633 < 0$), $B = (1-t)s/3 + \|p-x\|^2/6$ becomes strictly negative ($B \approx -3.5395 \times 10^{-6}$ at $t = 229/500$), whereas $\mathcal{R} \approx -4.59 \times 10^{-10}$ sits above $B$. $\square$

**Consequence (`BARRIER`).** Even for prime, 4-cycle-saturated, strongly connected, self-converse, binary, full-support TF digraphs, **$\mathcal{R} \le B$ is FALSE without the rising hypothesis $s > 0$**. Any proof of Directed Coffee Drop MUST explicitly exploit $s > 0$ (as well as primality, which rules out `Sat14`).

---

### 2.2. PROVED (Finite) & CONJECTURED-PROMISING — Prime Saturated *Rising* Directed Coffee Drop Survives `Sat14`-Graft Attacks (`PrimeGraft16`)

To stress-test the **rising ($s > 0$)** prime saturated conjecture, we systematically attempted to port `Sat14`'s internal shortfall slack ($C_8^{1,3}$, $f = 1$) into a prime, saturated, rising graph via four mechanisms:
1. **Staircase shortfall grafts into `prime[0]`:** Replacing $B_1 = C_4$ in `prime[0]` by saturated regular shortfall circulants $C_8^{1,3}$ (all 35 size-4 subsets $H$ containing $0$), $C_{11}^{1,2,4}$, $C_{12}^{1,3,5}$, $C_{14}^{1,2,3,5}$, $C_{16}^{1,3,5,7}$, plus 23 single-arc-swap prime saturated neighbors of the sharpest $n = 16$ graft.
2. **Ultra-minimal 1-diagonal self-converse prime family ($n = N + 5$):** $B_0 = \{0 \to 1\}, B_1 = D, B_2 = \{c_0 \to c_1\}, B_3 = K_1$ with single diagonal $c_1 \to 0$, for $D \in \{C_4, C_8, C_{11}, C_{12}, C_{14}, C_{16}, C_{20}\}$.
3. **1-vertex and 2-vertex self-converse prime extensions** of `Sat14` (120 prime saturated extensions) and `Sat11 = C4[K1,K1,K1,C8]` (272 prime saturated extensions).
4. **Diagonal-arc prime-breaking surgeries** on $C_4[C_m, K_1, C_m, C_8]$ ($m \in \{4, 7, 10\}$; 254 subsets $X \subset C_8$ at $m=4$ plus regular splits at $m=4,7,10$).

**Verdict:** **ZERO** prime, 4-cycle-saturated, rising ($s > 0$) counterexamples were found across all families.

**Theorem 2.2 (New Sharpest Rising Prime Saturated Record — `PROVED`).** *Let `PrimeGraft16` be the 16-vertex staircase graph with $B_0 = B_2 = TT_3$, $B_1 = C_8^{1,3}$ ($H_1 = \{0,1,2,3\}$), $B_3 = K_2$ ($H_3 = \{1\}$), and the two diagonals. Then `PrimeGraft16` is TF, 4-cycle-saturated, strongly connected, **prime**, and self-converse. At $t = 19/50$, it has strictly positive bilateral equalizers with $\lambda \approx 0.989841$, rising slope $s \approx +0.001371 > 0$, $B \approx +0.003938$, pruning slack consuming `93.9%` of $-\delta$ (versus `85.6%` on `prime[0]`), and exact rational LP dual prices certify*
$$\mathcal{R} - B \;\le\; -0.0006240747 \;<\; -\frac{6}{10000} \;<\; 0.$$
*(Verified in exact `Fraction` / `sympy.Rational` arithmetic by `verify_primegraft16()` in [verify_door_a.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_door_a_rigidity/verify_door_a.py), with pruning slack `≤ 93.86%` of $-\delta$, cutting `prime[0]`'s `-0.000903` gap by `31%` while remaining strictly negative.)*

**Structural Diagnosis of Why Primality Protects Rising `R ≤ B` (`CONJECTURED-PROMISING`).** Across all four attack families, whenever a prime-breaking perturbation to `Sat14` is small (e.g., breaking only a small fraction of the join into $C_8^{1,3}$), the perturbed vertices are strictly dominated by unbroken neighbors and lose $x > 0$ or $p > 0$. Conversely, any prime-breaking bridge large enough to preserve $x > 0, p > 0$ and $s > 0$ injects transitive-triangle structure whose positive $B$ and $-\delta$ margin absorb the grafted internal shortfall slack (indeed escalating $f/N$ from $C_8^{1,3}$ to $C_{12}^{1,3,5}$ and $C_{16}^{1,3,5,7}$ made $\mathcal{R} - B$ *more* negative: $-0.000624 \to -0.000893 \to -0.001600$ on `prime[0]` grafts, and $-0.00177 \to -0.00267 \to -0.00322$ on the $N+5$ family).

---

## Part 3 (Door B): Exact Complementation & Strict Cut Consequences on Astra Theorem 1's Core $(U, T, F)$

Return to the least-order saturated weighted counterexample $(G, x)$ of [astra_sat_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_sat_closure/astra_sat_report.md) §§1–2 (or its strict integral lift $D_0$ of §3.1, where $x = \frac{1}{n_0}\mathbf{1}$, $|U| > 1$ automatically, and minimality holds inside $O_v$). At a Theorem 1 root $v$, we have $O_v = S \sqcup E$, $G_v = X \sqcup T$, $e(S, T) = 0$, $a_v = x(S) - x(X) \ge \delta/2 > 0$, $e_v = x(T) - x(E) > 0$, $E = O_v \cap I(T) \neq \emptyset$, and an inclusion-minimal boundary minimizer $U \subseteq S$ (strongly connected) with $F = \partial U = O(U) \setminus U \subseteq (S \setminus U) \cup E \cup X$ satisfying the strict cut inequalities `(7)`:
$$x(F \setminus O(W)) < x\bigl((O(W) \cap U) \setminus W\bigr) \qquad (\forall \emptyset \neq W \subsetneq U). \tag{3.1}$$

### 3.1. PROVED — Exact Saturation Complementation Across $(U, T, F)$

**Theorem 3.1.** *For every $u \in U$ and every $t \in T$,*
$$\boxed{\; t \to u \quad \Longleftrightarrow \quad (O_u \cap F) \cap (I_t \cap F) = \emptyset. \;} \tag{3.2}$$

**Proof.**
- ($\Rightarrow$) Suppose $t \to u$. For any $k \in O_u \cap F$, we have $t \to u \to k$, so $k \not\to t$ by triangle-freeness; hence $k \notin I_t \cap F$.
- ($\Leftarrow$) Suppose $t \not\to u$. Since $u \in U \subseteq S$, $t \in T$, and $e(S, T) = 0$, we also have $u \not\to t$, so $(u, t)$ is a gap. By 4-cycle saturation there exists $k \in V$ with $u \to k \to t$. Since $O_u \subseteq U \cup F$ and $e(U, T) = 0$, we cannot have $k \in U$, so $k \in F$. Thus $k \in (O_u \cap F) \cap (I_t \cap F) \neq \emptyset$. $\square$

### 3.2. PROVED — Reverse-Hall Domination and Structural Corollaries of `(7)`

**Theorem 3.2.** *For every nonempty $Y \subseteq F$ whose in-neighborhood in $U$ is proper ($I(Y) \cap U \subsetneq U$),*
$$\boxed{\; x(I(Y) \cap U) > x(Y). \;} \tag{3.3}$$
*Consequently:*
1. **(Private-target bound & degree $\ge 2$ on $D_0$):** *Whenever $|U| > 1$, for every $u \in U$ the private target set $P_u := \{s \in F : I_s \cap U = \{u\}\}$ satisfies $x(P_u) < x_u$. In particular, on the uniform integral lift $D_0$, $P_u = \emptyset$ and **every** $s \in F$ receives at least $2$ arcs from $U$ ($|I_s \cap U| \ge 2$).*
2. **(Non-common target domination):** *Let $Z := \bigcap_{u \in U} O_u$ (strictly proper in $F$ by Astra §2.5 when $|U| > 1$). Then every $s \in F \setminus Z$ satisfies $x(I_s \cap U) > x_s$.*
3. **(Gap domination across $T \to U$):** *For every $t \in T$, write $W_t := O_t \cap U$.*
   - *If $W_t = U$, then $I_t \cap F = \emptyset$ (impossible whenever $E \subseteq F$, since saturation forces $I_t \cap E \neq \emptyset$).*
   - *If $\emptyset \neq W_t \subsetneq U$, then*
     $$x(I_t \cap F) < x\bigl(I(I_t \cap F) \cap U\bigr) \le x(G_t \cap U). \tag{3.4}$$

**Proof.** Let $B := I(Y) \cap U$. Since $Y \subseteq F = O(U) \setminus U$ is nonempty, $B \neq \emptyset$; by hypothesis $B \subsetneq U$, so $W := U \setminus B$ is nonempty and proper in $U$. No vertex of $W$ hits any vertex of $Y$, so $Y \subseteq F \setminus O(W)$, while $(O(W) \cap U) \setminus W \subseteq U \setminus W = B$. Applying (3.1) to $W$ gives
$$x(Y) \le x(F \setminus O(W)) < x\bigl((O(W) \cap U) \setminus W\bigr) \le x(B) = x(I(Y) \cap U),$$
proving (3.3). Now:
1. If $P_u \neq \emptyset$, then $I(P_u) \cap U = \{u\} \subsetneq U$ (as $|U| > 1$), so (3.3) gives $x(P_u) < x_u$; on $D_0$ ($x_i = 1/n_0$), $|P_u| < 1 \implies P_u = \emptyset$.
2. For $s \in F \setminus Z$, $I_s \cap U \subsetneq U$, so (3.3) applied to $Y = \{s\}$ gives $x(I_s \cap U) > x_s$.
3. By Theorem 3.1, if $W_t = U$ then $I_t \cap F$ is disjoint from $\bigcup_{u \in U} (O_u \cap F) = F$, so $I_t \cap F = \emptyset$. If $\emptyset \neq W_t \subsetneq U$ and $I_t \cap F \neq \emptyset$, Theorem 3.1 implies $I(I_t \cap F) \cap U \subseteq U \setminus W_t \subsetneq U$ (and every $u \in U \setminus W_t$ satisfies $(t, u) \in G$ since $e(S, T) = 0$, so $U \setminus W_t = G_t \cap U$); applying (3.3) to $Y = I_t \cap F$ gives (3.4) (and if $I_t \cap F = \emptyset$, $0 < x(G_t \cap U)$ holds trivially since $W_t \subsetneq U$). $\square$

---

## Part 4 (OPEN): Sharpest Remaining Closure Paths for Unrestricted `CH(3)`

1. **Prime Saturated *Rising* Directed Coffee Drop (`CONJECTURED-PROMISING / OPEN`):**
   - Survived all 24 Astra tests, all 101 prior GPU waves, and all 400+ new `Sat14`-graft / staircase prime-breaking attacks (`PrimeGraft16` reaches `93.9%` of $-\delta$, still strictly $< 0$).
   - **Key lesson from `PrimeStair14`:** Because `R ≤ B` **fails** on falling prime saturated graphs when $B < 0$, any proof of rising `R ≤ B` MUST bound $\mathcal{R}$ directly using **both** $s > 0$ (keeping $B > 0$) and primality (forbidding decoupled shortfall modules like $C_8^{1,3}$ in `Sat14`).
2. **Door B Multi-Root / Integral-Lift Obstruction (`OPEN`):**
   - On the strict integral lift $D_0$, Theorem 3.1–3.2 now gives a tight bipartite incidence structure between $U_v$ ($|U_v| \ge 1 + 3 a_v$), $F_v$ (every $s \in F_v$ hit $\ge 2$ times by $U_v$), and $T_v$ ($|T_v| > |E_v| \ge 1$, exact complementation across $F_v$). Coupling these across all roots $v$ (or ruling out the $W_t = \emptyset$ vertices of $T_v$ whose $I_t \cap F_v$ must form a hitting set of $\{O_u \cap F_v : u \in U_v\}$) remains the sharpest direct `hMin` attack.
3. **Door A Tight-Balance Rigidity (`OPEN`):**
   - Theorem 1.3 shows that at $n = 3d + 1$, assuming $v(B) = 1$ automatically yields $p > 0$ strictly everywhere. However, Barriers A1–A3 show that neither local $O_v \to G_v \to I_v$ counting, nor Astra §7 `(13)`'s four dual-law pairings, nor non-prime Coffee Drop distinguishes Astra's 4-block construction from an Eulerian $C_4$ fractal without invoking primality or ruling out the hidden strict failure inside Block 0.

---

## Reproduction Command

Run from repository root:
```bash
python -B -W error research/dag_ch/neon_door_a_rigidity/verify_door_a.py
```
Expected result: `EXIT=0`, zero warnings, verifying exact rational certificates for `PrimeStair14` ($t = 11/24, 229/500$), `PrimeGraft16` ($t = 19/50$), the 4-block $\eta = 1$ modular obstruction, all 9 $O_5$ types and 65 $G_0$ configs for $n = 16$, the $n = 11$ negative-$p$ diagnosis, and the $n = 19$ densest $O_6[0]$ refutation.
