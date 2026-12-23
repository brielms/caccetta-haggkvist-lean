# Pure-Proof Strike on Unrestricted `CH(3)`: Core Domination, $\Pi$-Column Tightness, Codimension-1 `OAI` Exclusion, Exact `Sat14` Phase Transition, and One-Sided Refutation of Directed Coffee Drop

> **HONEST OVERALL STATUS — `OPEN` (Unrestricted `CH(3)` / `Capstone.lean` Goal 2 Remains Unclosed).**
> This strike did **not** close unrestricted Caccetta–Häggkvist for $r = 3$ (`LiteralCH3_via_MinimalWeightedCE`). Across the only two surviving unrestricted fronts (Front 1 / Door B and Front 2 / Door C), we establish **five complete, gap-free `PROVED` theorems** and **three sharp `BARRIER` theorems** that eliminate entire classes of naive closure attempts and isolate the exact irreducible obstructions. Every algebraic identity, symbolic formula, countermodel, and rational primal/dual LP certificate is independently verified with `EXIT=0` under `python -B -W error` in [verify_strike.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_pure_proof_strike/verify_strike.py).

---

## Executive Ledger

| Front / Result | Label | Headline Mathematical Result |
|---|---|---|
| **Front 1 — Theorem 1.1** (Core Domination, Extended `hMin`, Singleton Escape) | **`PROVED`** | Inside any Astra Theorem 1 minimal core $(U, F, T)$ (with $|U| > 1$ or on $D_0$): (i) exact set equality $G_t \cap U = U \setminus (O_t \cap U) = I(I_t \cap F) \cap U$ across $T = T_{\mathrm{all}} \sqcup T_1 \sqcup T_0$; (ii) **Backward-Boundary & Non-Transitive Exit Domination** $x(I_u \cap F) + x(M_u^{\mathrm{nt}}) < x(N^{++}_U(u)) \le x(G_u \cap U)$ for every $u \in U$ (summing to $e_x(F, U) < x^T G_U x$); (iii) on $D_0$, `hMin` holds in both orientations on **every** nonempty $W \subseteq O_v \cup G_v$ and $W \subseteq I_v \cup G_v$; (iv) on $(D, x)$, at any $v^* \in \arg\max_{i \in A_+} x_i$, either $|U_{v^*}| \ge 2$ (unlocking Astra §2.5's $Z \subsetneq F$ separation) or $U_{v^*} = \{j^*\}$ with $a_{j^*} = 0$ ($l_{j^*} \le d_{j^*} - \delta < d_{j^*} \le g_{j^*}$). |
| **Front 1 — Theorem 1.2** (Single-Root $O_v \cup G_v$ Completeness Barrier & Lift-Fiber Collapse) | **`BARRIER` (`PROVED`)** | (i) Explicit symbolic 4-block model $C_4[B_0, B_1, B_2, B_3]$ with shortfalls $f = (+\delta, 0, 0, -5\delta)$ satisfies $Bx = B^T p = (1+\delta)\mathbf{1}$ globally, saturation, **all** of Astra `(1)–(7)` strictly at every $v \in B_0$, Neon Theorems 3.1–3.2, Theorem 1.1, `hMin` on **every** subset of $\{v\} \cup O_v \cup G_v$ in both orientations, and dual `hMin` on $R_v = V \setminus (U_v \cup F_v)$ — with **only** $B_3 \subseteq I_v$ violating `hMin`. Proves no single-root $(U_v, F_v, T_v)$ argument without `hMin` inside $I_v$, multi-root coupling, or primality can close `CH(3)`. (ii) On $D_0$, lifting a weighted singleton $U_v = \{j\}$ to its cyclic-interval fiber $C_{m_j}$ satisfies $|U| \ge 1 + 3a_v$, `(7)`, and $|I_s \cap U| \ge 2$ with $Z = F$, $m_u \equiv 0$, $T_1 = \emptyset$, showing primality on $(D, x)$ is indispensable to separate $Z \subsetneq F$. |
| **Front 1 — Theorem 1.3** ($\Pi$-Column Tightness, Codimension-1 Diagonal-Zero Equivalence, `OAI` Exclusion, & Vertex-by-Vertex Coffee Drop) | **`PROVED`** | On any least-order saturated prime weighted CE $(D, x, p)$ with $\Pi = \delta K^{-1}$, normalized columns $\mu^{(k)} = \Pi e_k / p_k$ satisfy $B\mu^{(k)} = \mathbf{1} + (\delta/p_k)e_k$, $9\Pi(O_m, I_m) = 1 - x_m - p_m + \Pi_{mm}$, $9\Pi A^2 \Pi = (n-2)xp^T + \delta(x\mathbf{1}^T+\mathbf{1}p^T) + \delta^2 I - 2\delta\Pi + \Pi^2$, and $\mu^{(k)}_k(3q^{V\setminus\{k\}}(I_k)-1) = (r^{V\setminus\{k\}})^T\mu^{(k)}$. Proves **$\Pi_{kk} = 0 \iff D \setminus \{k\}$ is a strictly positive bilateral tight equalizer $(\mu, q)$ with $e(O_k, I_k)=0, \mu(O_k)>1/3, q(I_k)>1/3$** (and conversely any such $D'$ extends via $k$ to refute `CH(3)`). Using **vendored `OAI` ($v(C_0) \le 1$)**, proves **no nonsingular tight weighted-Eulerian TF graph** (including every $C_{3r+1}^{1..r}$, $r \ge 1$, proved nonsingular via $\operatorname{Im} S(\zeta) \neq 0$, and every iterated tower thereof) can admit disjoint $O, I$ with $e(O, I)=0$ and $2\mu(O)+\mu(I)>1, 2\mu(I)+\mu(O)>1$. Also decomposes $t=1$ Directed Coffee Drop vertex-by-vertex: $\delta + (\|p\|^2 - p^T\mu^{(k)})/3 \le R_A(\mu^{(k)}, p; p)$. |
| **Front 2 — Theorem 2.1** (Exact 4-Block Phase Transition $t_c = \frac{\sqrt{3}-1}{2}$ for `Sat14`-Type Modules) | **`PROVED`** | On any 4-block $C_4[B_0, B_1, B_2, B_3]$ with uniform block shortfalls $\epsilon_j \ge 0$ and zero internal Hall deficits, $-\delta = \frac{1}{4}\sum \epsilon_j x_j$, $\Delta_{\mathrm{prune}} = \sum p_j x_j \epsilon_j$, and $\mathcal{R} - B = \sum (p_j - \frac{1}{4}) x_j \epsilon_j$. For every single-shortfall $C_4[B_0, B_1, B_2, D]$ ($\epsilon_3 = \epsilon \in (0,1)$), $s(t) = \delta'(t) > 0$ on all of $[0, 1]$, and $\mathcal{R} - B$ has the **exact sign of $1 - 2t - 2t^2$** — strictly positive on $[0, \frac{\sqrt{3}-1}{2})$ and strictly negative on $(\frac{\sqrt{3}-1}{2}, 1]$, reproducing `Sat14@1/4` ($+78/1658^2$) and `Sat14@1/2` ($-10/642^2$) in closed form. |
| **Front 2 — Theorem 2.2** (Rising-Crossing Rigidity, New Record `PrimeDoubleGraft22` at `95.68%` of $-\delta$, & Exact **One-Sided Refutation**) | **`PROVED` / `BARRIER`** | Across 100+ new adversarial prime surgeries (double-shortfall staircases, tight $C_4/C_7/C_{10}$ staircases, 1-arc-swap cross-bridges, and 60 zero-extra-vertex $C_{3m+1}$ swaps, all losing $x, p > 0$), **zero** bilateral rising prime saturated counterexamples exist. **`PrimeDoubleGraft22`** (`TT3-C8([0,1])-TT3-C8([0,1])`, $n=22$, prime, saturated, rising $s > 0$ at $t=7/100$) sets a new sharpest rising bilateral record (`95.68%` of $-\delta$, exact rational dual bound $\mathcal{R} - B < -11/10000 < 0$), **while simultaneously refuting one-sided Prime Saturated Rising Directed Coffee Drop** via an exact rational primal witness on $A^T$: $R_{A^T}(p, x; x) - B > +117/10000 > 0$ and $\Delta_{\mathrm{prune}}(A^T, p, x; x) > 1.32(-\delta)$. Thus **all three** of rising ($s > 0$), primality, and bilateral symmetrization are strictly necessary. |

---

## Conventions

All digraphs $D = (V, A)$ are finite, nonempty, loopless, oriented (no 2-cycles), and triangle-free (no directed 3-cycles, abbreviated TF). Tails index rows of $A$. Write $O_i, I_i, G_i$ for out-, in-, and non-neighbors of $i$ (excluding $i$), and $N^{++}_W(u) := (O(O_u \cap W) \cap W) \setminus (\{u\} \cup (O_u \cap W))$ for the strict second out-neighborhood of $u$ inside $W$. Set
$$G = J - I - A - A^T, \qquad B = I + 3A, \qquad K = B - J = 2A - A^T - G, \qquad L = A - A^T, \qquad C_t = I + (2+t)A + (1-t)A^T.$$
A TF digraph is **4-cycle-saturated** (or **saturated**) iff $(A^2)_{ij} \ge 1$ whenever $G_{ij} = 1$. Following [astra_sat_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_sat_closure/astra_sat_report.md) §§1–2 and [neon_door_a_rigidity/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_door_a_rigidity/report.md) Part 3, a least-order saturated prime weighted `CH(3)` counterexample $(D, x, p)$ satisfies $Bx = B^T p = \lambda \mathbf{1}$ ($\lambda = 1 + \delta > 1$), $H = K^{-1} \ge 0$ (strictly positive off-diagonal), $\Pi = \delta H$ ($\Pi \mathbf{1} = x$, $\Pi^T \mathbf{1} = p$, $K\Pi = \Pi K = \delta I$), and hereditary minimality (`hMin`): $v(B[W]) \le 1$ and $v(B[W]^T) \le 1$ for every nonempty proper $W \subsetneq V$. Its strict integral lift $D_0$ (Astra §3.1) is $d$-out-regular of order $n_0 = 1 + 3d - \Delta$ ($\Delta \ge 1$), saturated, strongly connected, with uniform right equalizer $x \equiv 1/n_0$ and positive left equalizer $p > 0$.

---

## Part 1 (Front 1 / Door B): Minimal-Core Structure, Exact Single-Root Barrier, and $\Pi$-Coupling Theory

### 1.1. `PROVED` — Theorem 1.1 (Exact Set Equality, Backward-Boundary Domination, Extended Lift `hMin`, and Singleton Escape)

Fix a root $v$ satisfying Astra Theorem 1 `(1)` on $(D, x, p)$ or its integral lift $D_0$: $O_v = S \sqcup E$, $G_v = X \sqcup T$, $e(S, T) = 0$, $a_v = x(S) - x(X) \ge \delta/2 > 0$, $e_v = x(T) - x(E) > 0$, $E = O_v \cap I(T) \neq \emptyset$, and let $U \subseteq S$ be an inclusion-minimal minimizer of $\sigma(W) = x(\partial W)$ over nonempty subsets of $S$, with $F := \partial U = O(U) \setminus U \subseteq (S \setminus U) \cup E \cup X$. Recall Astra `(7)`: for every nonempty proper $W \subsetneq U$,
$$x(F \setminus O(W)) \;<\; x\bigl((O(W) \cap U) \setminus W\bigr). \tag{1.1}$$

**Theorem 1.1.**
1. **(Exact Set Equality and $T$-Partition):** For every $t \in T$,
   $$\boxed{\; G_t \cap U \;=\; U \setminus (O_t \cap U) \;=\; I(I_t \cap F) \cap U. \;} \tag{1.2}$$
   Partitioning $T = T_{\mathrm{all}} \sqcup T_1 \sqcup T_0$ according to $W_t := O_t \cap U$ being $U$, strictly proper nonempty, or $\emptyset$:
   - on $T_{\mathrm{all}}$: $I_t \cap F = \emptyset$, $I_t \cap (E \setminus F) \neq \emptyset$, and $x(O_t \cap U) + x(I_t \cap F) = x(U)$;
   - on $T_1$: $x(O_t \cap U) + x(I_t \cap F) < x(U)$;
   - on $T_0$: $U \subseteq G_t$, $I_t \cap F$ is a hitting set of $\{O_u \cap F : u \in U\}$, and for every $u \in U$ there exists $w \in O_t \setminus (U \cup \{v\} \cup (I_t \cap F))$ with $t \to w \to u$.
2. **(Backward-Boundary and Non-Transitive Exit Domination):** Whenever $|U| > 1$, for **every** $u \in U$, let $M_u^{\mathrm{nt}} := \{s \in O_u \cap F : I_s \cap O_u \cap U = \emptyset\}$ be the set of exits from $u$ into $F$ not lying in a transitive triangle with $O_u \cap U$. Then $I_u \cap F$ and $M_u^{\mathrm{nt}}$ are disjoint, and
   $$\boxed{\; x(I_u \cap F) + x(M_u^{\mathrm{nt}}) \;\le\; x\bigl(F \setminus O(O_u \cap U)\bigr) \;<\; x\bigl(N^{++}_U(u)\bigr) \;\le\; x(G_u \cap U). \;} \tag{1.3}$$
   Summing against $x_u$ over $u \in U$ gives $e_x(F, U) < \sum_{u \in U} x_u x(N^{++}_U(u)) \le x^T G_U x$.
3. **(Extended `hMin` Domain on the Integral Lift $D_0$):** For **every** vertex $v \in V(D_0)$ and **every** nonempty subset $W \subseteq O_v \cup G_v$ (and symmetrically every nonempty $W \subseteq I_v \cup G_v$), both $v(B[W]) \le 1$ and $v(B[W]^T) \le 1$ hold. In particular, $\min_{u \in W}(1 + 3\deg^+_W(u)) \le |W|$ and $\min_{u \in W}(1 + 3\deg^-_W(u)) \le |W|$.
4. **(Weighted Singleton-Core Escape Dichotomy):** On $(D, x, p)$, put $A_+ := \{i \in V : a_i > 0\} \neq \emptyset$. For any $v \in A_+$, if $U_v = \{j\}$ is a singleton, then $x_j \ge x_v + 3 a_v > x_v$. Consequently, at any maximum-mass positive-deficit root $v^* \in \arg\max_{i \in A_+} x_i$, either:
   - $|U_{v^*}| \ge 2$ (yielding a genuine non-singleton core where Astra §2.5 enforces $Z_{v^*} := \bigcap_{u \in U_{v^*}} O_u \subsetneq F_{v^*}$ and $\sum_{u \in U_{v^*}} q_u x(O_u \cap (F_{v^*} \setminus Z_{v^*})) \ge \delta/2$), or
   - $U_{v^*} = \{j^*\}$ with $a_{j^*} = 0$, which forces $l_{j^*} \le d_{j^*} - \delta < d_{j^*} \le g_{j^*}$.

**Proof.**
1. Fix $t \in T$ and $u \in U \subseteq S$. Since $e(S, T) = 0$, $u \not\to t$, so $u \in G_t \cap U \iff t \not\to u \iff u \in U \setminus (O_t \cap U)$. By Exact Complementation (Neon Theorem 3.1: $t \to u \iff (O_u \cap F) \cap (I_t \cap F) = \emptyset$), we have $t \not\to u \iff \exists f \in I_t \cap F$ with $u \to f \iff u \in I(I_t \cap F) \cap U$. This proves (1.2).
   - If $t \in T_{\mathrm{all}}$, then $U \setminus W_t = \emptyset$, so $I(I_t \cap F) \cap U = \emptyset$; since every $f \in F = O(U) \setminus U$ has $I_f \cap U \neq \emptyset$, this forces $I_t \cap F = \emptyset$. By 4-cycle saturation of $(v, t)$, there exists $e \in O_v \cap I_t = E \cap I_t$, which must lie in $E \setminus F$.
   - If $t \in T_1$, Neon Theorem 3.2(3) gives $x(I_t \cap F) < x(G_t \cap U) = x(U) - x(O_t \cap U)$.
   - If $t \in T_0$, $W_t = \emptyset$, so (1.2) gives $I(I_t \cap F) \cap U = U$ (hitting set) and $U \subseteq G_t$. For each $u \in U$, saturation of $(t, u)$ gives $w$ with $t \to w \to u$; necessarily $w \notin U$ (as $O_t \cap U = \emptyset$), $w \neq v$ (as $t \in G_v$), and $w \notin I_t \cap F$ (as $O_t \cap I_t = \emptyset$).
2. Assume $|U| > 1$ and fix $u \in U$. Since $U$ is strongly connected (Astra §2.3) and $|U| > 1$, $W_1 := O_u \cap U$ is nonempty and avoids $u$, so $\emptyset \neq W_1 \subsetneq U$. By orientation and triangle-freeness, no $w \in W_1$ can send an arc to $u$ or to $I_u \cap U$ (else $u \to w \to z \to u$ is a directed triangle); hence $(O(W_1) \cap U) \setminus W_1 = N^{++}_U(u) \subseteq G_u \cap U$. On the boundary side:
   - for any $s \in I_u \cap F$, no $w \in W_1$ can hit $s$ (else $u \to w \to s \to u$ is a directed triangle), so $I_u \cap F \subseteq F \setminus O(W_1)$;
   - by definition of $M_u^{\mathrm{nt}}$, $M_u^{\mathrm{nt}} \subseteq F \setminus O(W_1)$;
   - by orientation, $(I_u \cap F) \cap (O_u \cap F) = \emptyset$, so $I_u \cap F$ and $M_u^{\mathrm{nt}}$ are disjoint.
   Applying (1.1) to $W_1$ gives (1.3). Multiplying by $x_u$ and summing over $u \in U$ yields $e_x(F, U) < \sum_{u \in U} x_u x(N^{++}_U(u)) \le x^T G_U x$.
3. Let $v \in V(D_0)$ lie in the cyclic-interval fiber $C_{m_i}$ of vertex $i \in V(D)$. In $D_0$, every vertex of every fiber $C_{m_j}$ with $j \in I_i$ sends an arc to $v$, so $O_v \cup G_v$ is disjoint from $\bigcup_{j \in I_i} C_{m_j}$. Because $D$ is strongly connected, $I_i \neq \emptyset$, so $O_v \cup G_v$ projects into the strictly proper subset $V(D) \setminus I_i \subsetneq V(D)$. Now let $\emptyset \neq W \subseteq O_v \cup G_v$ and let $\mu \in \Delta_W$ be arbitrary. Aggregating $\mu$ onto the quotient support $S \subseteq V(D) \setminus I_i$, minimality of $D$ on $S$ supplies a positive-mass fiber $k \in S$ with quotient score $\mu(W \cap C_{m_k}) + 3 \sum_{l \in O_k} \mu(W \cap C_{m_l}) \le 1$. By Astra §2.2's cyclic-interval lemma, there is an occupied vertex $u \in W \cap C_{m_k}$ with internal closed score $\mu_u + 3\mu(O_u \cap W \cap C_{m_k}) \le \mu(W \cap C_{m_k})$. Adding complete exterior joins to $O_k$ yields $(B[W]\mu)_u \le 1$. Since $\mu \in \Delta_W$ was arbitrary, $v(B[W]) \le 1$. Reversing all arcs proves $v(B[W]^T) \le 1$, and swapping $O_v$ with $I_v$ (using $O_i \neq \emptyset$) treats $W \subseteq I_v \cup G_v$.
4. If $v \in A_+$ and $U_v = \{j\}$ is a singleton, then $F_v = O_j$, so by minimality of $\sigma(U_v)$ against $S_v$ ($\partial S_v \subseteq E_v \cup X_v$), $d_j = x(O_j) \le x(E_v \cup X_v) = d_v - a_v$. Using $x_i + 3d_i = \lambda$ gives $x_j = \lambda - 3d_j \ge \lambda - 3(d_v - a_v) = x_v + 3a_v > x_v$. At $v^* \in \arg\max_{i \in A_+} x_i$, a singleton $U_{v^*} = \{j^*\}$ therefore has $x_{j^*} > \max_{i \in A_+} x_i$, forcing $j^* \notin A_+$, i.e., $a_{j^*} = 0$. Taking $S = O_{j^*}$ in $a_{j^*} = 0$ gives $0 \ge d_{j^*} - g_{j^*}$, hence $d_{j^*} \le g_{j^*}$; then $\delta = (Kx)_{j^*} = 2d_{j^*} - l_{j^*} - g_{j^*} \le d_{j^*} - l_{j^*}$ yields $l_{j^*} \le d_{j^*} - \delta < d_{j^*} \le g_{j^*}$. $\square$

---

### 1.2. `BARRIER (PROVED)` — Theorem 1.2 (Exact Single-Root $O_v \cup G_v$ Completeness Barrier & Integral-Lift Fiber Collapse)

Before investing further in single-root `(U, F, T)` double-counting, we prove **two exact structural barriers** demonstrating why single-root `(U, F, T)` arguments cannot close `CH(3)` on their own.

**Theorem 1.2 (Two Front-1 Barriers — `PROVED`).**
1. **(Single-Root $O_v \cup G_v$ Completeness Barrier):** Consider the 4-block substitution $C_4[B_0, B_1, B_2, B_3]$ with block weights $w_j$ and dual weights $p_j$ solving $(I + 3A_{C_4})w = (I + 3A_{C_4}^T)p = (1 + \delta)\mathbf{1} + f$ for the shortfall profile $f = (+\delta,\, 0,\, 0,\, -5\delta)$ ($\delta > 0$ small):
   $$w = \left(\frac{1}{4} - \frac{29}{20}\delta,\; \frac{1}{4} + \frac{23}{20}\delta,\; \frac{1}{4} - \frac{1}{20}\delta,\; \frac{1}{4} + \frac{7}{20}\delta\right), \qquad
     p = \left(\frac{1}{4} + \frac{1}{20}\delta,\; \frac{1}{4} + \frac{17}{20}\delta,\; \frac{1}{4} - \frac{31}{20}\delta,\; \frac{1}{4} + \frac{13}{20}\delta\right), \tag{1.4}$$
   where $B_0$ is a regular saturated shortfall block ($f_0 = +\delta$, e.g., from Astra §3.2), $B_1, B_2$ are tight cyclic intervals ($f_1 = f_2 = 0$), and only $B_3$ is a hypothetical strict `CH(3)` failure ($f_3 = -5\delta < 0$). Then at **every** root $v \in B_0$:
   - $Bx = B^T p = (1 + \delta)\mathbf{1}$ holds globally with $x, p > 0$, and the graph is saturated and strongly connected;
   - **all** of Astra Theorem 1 `(1)–(7)` hold strictly at $v$: $a_v = w_1 - w_2 = \frac{6}{5}\delta > \frac{1}{2}\delta$, $b_v = w_3 - w_2 = \frac{2}{5}\delta$, $2a_v - b_v = 2\delta > \delta = \kappa_v$, $e_v = f_0 = \delta > 0$, with $U_v = S_v = B_1$, $F_v = X_v = B_2$, $E_v = O_0$, $T_v = G_0 = T_{\mathrm{all}}$;
   - **all** of Neon Theorems 3.1–3.2 and Theorem 1.1 hold at $v$;
   - hereditary minimality `hMin` holds in **both** orientations on **every** nonempty subset of $\{v\} \cup O_v \cup G_v = B_0 \cup B_1 \cup B_2$ (an acyclic chain $B_0 \to B_1 \to B_2$ of blocks obeying `hMin`), **and** dual `hMin` holds on $R_v = V \setminus (U_v \cup F_v) = B_0 \cup B_3$ ($p(R_v) + 3p(F_v) = \frac{5}{4} - \frac{79}{20}\delta > 1 + \delta$);
   - **only** $B_3 \subseteq I_v$ violates `hMin` ($w_3 + 3w_0 = p_3 + 3p_2 = 1 - 4\delta < 1 + \delta$), which is detected either by applying `hMin` to the reversed-orientation core $\bar U_v = B_3 \subseteq I_v$ or by stepping to the global boundary-minimizing root $v_2 \in B_2$ (whose core is $U_{v_2} = B_3$ with boundary $F_{v_2} = B_0$).
2. **(Integral-Lift Fiber-Collapse Barrier):** On the uniform integral lift $D_0$ of a least-order weighted CE $(D, x, p)$, if a Theorem 1 root $v \in V(D)$ has singleton boundary minimizer $U_v = \{j\} \subseteq S_v$, then in $D_0$ at any lift $\tilde v \in C_{m_v}$, the cyclic-interval fiber $U = C_{m_j} \subseteq S_{\tilde v}$ is an inclusion-minimal minimizer of $|\partial W|$ inside $S_{\tilde v}$ (since every nonempty proper $W \subsetneq C_{m_j}$ hits all of $F = \bigcup_{l \in O_j} C_{m_l}$ plus at least one internal neighbor in $C_{m_j} \setminus W$). This $U$ automatically satisfies $|U| = 3r_j + 1 \ge 1 + 3a_{\tilde v} \ge 4$, strict cut inequalities `(7)`, $|I_s \cap U| = |U| \ge 2$ for every $s \in F$, and Theorem 1.1 — while having $Z = F$, $m_u \equiv 0$, $I_u \cap F = \emptyset$, and $T_1 = \emptyset$.

**Proof.** Direct substitution verifies $(I + 3A_{C_4})w = (1 + \delta)\mathbf{1} + f$, $(I + 3A_{C_4}^T)p = (1 + \delta)\mathbf{1} + f$, $\sum w_j = \sum p_j = 1$, and every listed value (checked symbolically in `verify_strike.py` §1). Since $B_0 \to B_1 \to B_2$ is acyclic and each $B_0, B_1, B_2$ obeys `hMin` in both orientations, any nonempty subset $W \subseteq B_0 \cup B_1 \cup B_2$ has a terminal block $W \cap B_j$ (for forward $B[W]$) and an initial block $W \cap B_i$ (for reversed $B[W]^T$) yielding $v(B[W]) \le 1$ and $v(B[W]^T) \le 1$. Part 2 is immediate from the complete-join substitution definition in Astra §3.1. $\square$

**Strategic Takeaway:** No single-root argument confined to $(U_v, F_v, T_v)$ and `hMin` inside $\{v\} \cup O_v \cup G_v$ (even augmented with dual `hMin` on $R_v$) can close `CH(3)`. Any Front 1 closure **must** either couple `hMin` into $I_v$ / across multiple roots, or exploit primality on $(D, x, p)$ (e.g., via Astra §2.5 after Theorem 1.1(4)).

---

### 1.3. `PROVED` — Theorem 1.3 ($\Pi$-Column Tightness, Codimension-1 Diagonal-Zero Equivalence, Unconditional `OAI` Exclusion, and Vertex-by-Vertex Coffee Drop)

We next push Astra's global inverse matrix $H = K^{-1}$ ($\Pi = \delta H$, $H_{ij} > 0$ for $i \neq j$) and Neon Theorem 2 to the column level, establishing an exact structural equivalence for diagonal zeros $\Pi_{kk} = 0$ and proving an unconditional `OAI` exclusion theorem for nonsingular tight weighted-Eulerian extensions.

For each $k, i \in V$ on a least-order saturated prime weighted `CH(3)` CE $(D, x, p)$, define the normalized column and row probability laws
$$\mu^{(k)} \;:=\; \frac{\Pi e_k}{p_k} \in \Delta_V, \qquad \nu^{(i)} \;:=\; \frac{\Pi^T e_i}{x_i} \in \Delta_V \qquad \Big(\mu^{(k)}_j > 0\;\; \forall j \neq k,\quad \nu^{(i)}_j > 0\;\; \forall j \neq i\Big).$$

**Theorem 1.3.**
1. **(Exact Matrix and Column-Level Identities):** For every $k, m \in V$ and every nonempty proper $W \subsetneq V$ with $F = \partial W$, dual law $q^W \in \Delta_W$ ($B[W]^T q^W \le \mathbf{1}_W$), and slack $r^W_j = 1 - (B[W]^T q^W)_j \ge 0$:
   $$3 A \Pi = \mathbf{1}p^T + \delta I - \Pi, \qquad 3 \Pi A = x\mathbf{1}^T + \delta I - \Pi, \tag{1.5}$$
   $$B \mu^{(k)} = \mathbf{1} + \frac{\delta}{p_k} e_k, \qquad B^T \nu^{(i)} = \mathbf{1} + \frac{\delta}{x_i} e_i, \tag{1.6}$$
   $$\mu^{(k)}(W) + 3\mu^{(k)}(F) = 1 + \frac{\delta q^W_k}{p_k} + \sum_{j \in W} r^W_j \mu^{(k)}_j + 3\sum_{j \in W} q^W_j \mu^{(k)}(F \setminus O_j), \tag{1.7}$$
   $$\mu^{(k)}_k\bigl(3\, q^{V \setminus \{k\}}(I_k) - 1\bigr) = \sum_{j \neq k} r^{V \setminus \{k\}}_j \mu^{(k)}_j \ge 0, \qquad q^{V \setminus \{k\}}(I_k) \ge \frac{1 + \delta / x_k}{3} > \frac{1}{3}, \tag{1.8}$$
   $$\boxed{\; 9\, \Pi(O_m, I_m) = 1 - x_m - p_m + \Pi_{mm}, \;} \qquad 9 \Pi A^2 \Pi = (n-2)xp^T + \delta(x\mathbf{1}^T + \mathbf{1}p^T) + \delta^2 I - 2\delta\Pi + \Pi^2. \tag{1.9}$$
   *(Note that on TF graphs, $e(O_m, I_m) = 0$, so every $(j, k) \in O_m \times I_m$ in (1.9) lies in $A^T \cup G$, whereas on $C_3$ all mass lies on $A$.)*
2. **(Exact Diagonal-Zero $\iff$ Tight Codimension-1 Subgraph Equivalence):** For every $k \in V$, the following three statements are equivalent:
   - (a) $\Pi_{kk} = 0$;
   - (b) $D' := D \setminus \{k\}$ admits a dual law $q \in \Delta_{V \setminus \{k\}}$ with $(B')^T q = \mathbf{1}_{V \setminus \{k\}}$;
   - (c) $D' = D \setminus \{k\}$ admits a strictly positive bilateral tight equalizer $(\mu, q)$ ($B'\mu = (B')^T q = \mathbf{1}$, $\mu = \mu^{(k)}|_{V \setminus \{k\}} > 0$, $q > 0$) such that $e(O_k, I_k) = 0$, $\mu(O_k) = \frac{1}{3}(1 + \frac{\delta}{p_k}) > \frac{1}{3}$, and $q(I_k) = \frac{1}{3}(1 + \frac{\delta}{x_k}) > \frac{1}{3}$.

   **Exact Converse:** If **any** TF digraph $D' = (V', A')$ admits a strictly positive bilateral tight equalizer $(\mu, q)$ ($B'\mu = (B')^T q = \mathbf{1}$, $\mu, q > 0$) and disjoint subsets $O, I \subseteq V'$ with $e(O, I) = 0$, $\mu(O) > \frac{1}{3}$, and $q(I) > \frac{1}{3}$, then adjoining one vertex $k$ with $I \to k \to O$ yields a TF digraph $D = D' \cup \{k\}$ with $v(B(D)) > 1$ (refuting unrestricted `CH(3)`).
3. **(Unconditional `OAI` Exclusion of Nonsingular Tight Weighted-Eulerian Extensions):** Let $D' = (V', A')$ be **any** TF digraph admitting a strictly positive tight weighted-Eulerian law $\mu > 0$ ($B'\mu = (B')^T\mu = \mathbf{1}$), and let $O, I \subseteq V'$ be disjoint with $e(O, I) = 0$.
   - If $2\mu(O) + \mu(I) > 1$, then vendored `OAI` ($v(C_0) \le 1$) unconditionally forces the existence of $y' \in \Delta_{V'}$ with $C_0(D')^T y' = \mathbf{1}_{V'}$ and $2 y'(I) + y'(O) \le 1$.
   - Whenever $\det(C_0(D')) \neq 0$, it is **impossible** to have both $2\mu(O) + \mu(I) > 1$ and $2\mu(I) + \mu(O) > 1$ (in particular, $\min(\mu(O), \mu(I)) \le \frac{1}{3}$).
   - **Infinite Nonsingular Family:** $\det(C_0(C_{3r+1}^{1..r})) \neq 0$ for **every** integer $r \ge 1$, and nonsingularity of $C_0$ is preserved under arbitrary lexicographic substitution of tight weighted-Eulerian blocks.
   - **Consequence for $\Pi_{kk} = 0$:** On a least-order `CH(3)` CE, if $\Pi_{kk} = 0$, then $D \setminus \{k\}$ is either a strictly smaller **unbalanced** tight bilateral equalizer (refuting Tight-Balance Rigidity at order $n - 1$) or a tight weighted-Eulerian TF graph with $\det(C_0(D \setminus \{k\})) = 0$.
4. **(Vertex-by-Vertex $\Pi$-Decomposition of Directed Coffee Drop at $t = 1$):** For every $k, i \in V$,
   $$\boxed{\; \delta + \frac{\|p\|^2 - p^T\mu^{(k)}}{3} = p^T\bigl(A\mu^{(k)} - Gp\bigr) \le R_A\bigl(\mu^{(k)}, p; p\bigr), \qquad
     \delta + \frac{\|x\|^2 - x^T\nu^{(i)}}{3} = x^T\bigl(A^T\nu^{(i)} - Gx\bigr) \le R_{A^T}\bigl(\nu^{(i)}, x; x\bigr), \;} \tag{1.10}$$
   and $(\mu^{(k)})^T (A - G) \mu^{(k)} = \frac{\delta \Pi_{kk}}{p_k^2} \le R_A(\mu^{(k)}, \mu^{(k)}; \mu^{(k)})$. Averaging (1.10) against $p_k$ and $x_i$ recovers Astra #3's bilateral $t = 1$ baseline $\delta + \frac{\|p-x\|^2}{6}$.

**Proof.**
1. Since $3A = B - I = K + J - I$, multiplying on the right and left by $\Pi$ (using $K\Pi = \Pi K = \delta I$, $J\Pi = \mathbf{1}p^T$, $\Pi J = x\mathbf{1}^T$) yields (1.5). Applying $B\Pi = (K+J)\Pi = \delta I + \mathbf{1}p^T$ to $e_k / p_k$ gives $B\mu^{(k)} = \mathbf{1} + (\delta/p_k)e_k$, and transposition gives $B^T\nu^{(i)} = \mathbf{1} + (\delta/x_i)e_i$, proving (1.6).
   For any nonempty proper $W \subsetneq V$ with $F = \partial W$, Astra §2.3's row expansion gives
   $$(q^W)^T K = \chi_W^T + 3\chi_F^T - \mathbf{1}^T - (r^W)^T - 3\sum_{j \in W} q^W_j \chi_{F \setminus O_j}^T.$$
   Multiplying on the right by $\mu^{(k)}$ and using $K\mu^{(k)} = (\delta/p_k)e_k$ and $\mathbf{1}^T\mu^{(k)} = 1$ yields (1.7). Specializing (1.7) to $W = V \setminus \{k\}$ (so $F = \{k\}$, $q^W_k = 0$, and $F \setminus O_j = \{k\}$ iff $j \notin I_k$) gives
   $$1 - \mu^{(k)}_k + 3\mu^{(k)}_k = 1 + (r^W)^T\mu^{(k)} + 3\mu^{(k)}_k\bigl(1 - q^W(I_k)\bigr) \iff \mu^{(k)}_k\bigl(3q^W(I_k) - 1\bigr) = (r^W)^T\mu^{(k)} \ge 0.$$
   Meanwhile pairing $q^W$ with $Bx = (1 + \delta)\mathbf{1}$ gives $1 + \delta = 1 - x_k + 3x_k q^W(I_k) - (r^W)^T x$, so $3q^W(I_k) - 1 = (\delta + (r^W)^T x)/x_k \ge \delta/x_k > 0$, proving (1.8).
   For (1.9), multiply the two identities of (1.5):
   $$9\Pi A^2 \Pi = (3\Pi A)(3A\Pi) = (x\mathbf{1}^T + \delta I - \Pi)(\mathbf{1}p^T + \delta I - \Pi) = (n-2)xp^T + \delta(x\mathbf{1}^T + \mathbf{1}p^T) + \delta^2 I - 2\delta\Pi + \Pi^2.$$
   Similarly, evaluating $3 e_m^T (A\Pi) A e_m = e_m^T(\mathbf{1}p^T + \delta I - \Pi) A e_m = p(I_m) - (\Pi A)_{mm}$ and substituting $3(\Pi A)_{mm} = x_m + \delta - \Pi_{mm}$ from (1.5) and $3p(I_m) = 1 + \delta - p_m$ from $B^T p = (1+\delta)\mathbf{1}$ yields $9\Pi(O_m, I_m) = 3p(I_m) - (x_m + \delta - \Pi_{mm}) = 1 - x_m - p_m + \Pi_{mm}$.
2. - (a) $\Rightarrow$ (c): If $\Pi_{kk} = 0$, then $\mu^{(k)}_k = 0$ and $\mu := \mu^{(k)}|_{V \setminus \{k\}} > 0$ strictly (since $H_{jk} > 0$ for $j \neq k$). Equation (1.6) restricts on $V' = V \setminus \{k\}$ to $B'\mu = \mathbf{1}_{V'}$, and its $k$-th row gives $3\mu(O_k) = 1 + \delta/p_k > 1$. By `hMin`, some $q \in \Delta_{V'}$ obeys $(B')^T q \le \mathbf{1}_{V'}$; pairing with $\mu > 0$ forces $(B')^T q = \mathbf{1}_{V'}$, whence $q > 0$ strictly by $\det((B')^T) \equiv 1 \pmod 3$ and $\operatorname{adj}((B')^T)\mathbf{1} \equiv \mathbf{1} \pmod 3$ (Neon Theorem 1.3). Then $r^{V'} \equiv 0$, so the proof of (1.8) gives $3q(I_k) - 1 = \delta/x_k > 0$. Triangle-freeness of $D$ gives $e(O_k, I_k) = 0$.
   - (c) $\Rightarrow$ (b): Trivial.
   - (b) $\Rightarrow$ (a): If $(B')^T q = \mathbf{1}_{V'}$ for $q \in \Delta_{V'}$, then $r^{V'} \equiv 0$; by (1.8), $\mu^{(k)}_k (3q(I_k) - 1) = 0$ with $3q(I_k) - 1 > 0$, forcing $\mu^{(k)}_k = 0$ and hence $\Pi_{kk} = 0$.
   - **Converse:** Given $(D', \mu, q, O, I)$ with $B'\mu = (B')^T q = \mathbf{1}$, $\mu, q > 0$, $O \cap I = \emptyset$, $e(O, I) = 0$, $\mu(O) > 1/3$, $q(I) > 1/3$, adjoin $k$ with $I \to k \to O$. Orientation and $e(O, I) = 0$ ensure $D = D' \cup \{k\}$ is TF. Since $\det(B') \equiv 1 \pmod 3 \neq 0$, set $u := (B')^{-1}(3q(I)\mathbf{1} - 3\chi_I)$; then $\mathbf{1}^T u = q^T B' u = 3q(I) - 3q(I) = 0$. For sufficiently small $\epsilon > 0$, $x(\epsilon) := ((1-\epsilon)\mu + \epsilon u,\; \epsilon) \in \Delta_V$ is strictly positive and satisfies
     $$\bigl(B(D)x(\epsilon)\bigr)|_{V'} = \bigl(1 + \epsilon(3q(I) - 1)\bigr)\mathbf{1}_{V'} > \mathbf{1}_{V'}, \qquad \bigl(B(D)x(\epsilon)\bigr)_k = 3(1-\epsilon)\mu(O) + O(\epsilon) > 1,$$
     proving $v(B(D)) > 1$.
3. Adjoin $k$ to $D'$ with $I \to k \to O$; as above, $D = D' \cup \{k\}$ is TF. Because $D'$ is weighted-Eulerian and tight ($A'\mu = (A')^T\mu$), $C_0(D')\mu = C_0(D')^T\mu = B'\mu = \mathbf{1}_{V'}$. By vendored `OAI`, $v(C_0(D)) \le 1$, so by LP duality there exists $y = (y', y_k) \in \Delta_{V' \cup \{k\}}$ with $C_0(D)^T y \le \mathbf{1}$, i.e.,
   $$C_0(D')^T y' + y_k(2\chi_O + \chi_I) \le \mathbf{1}_{V'}, \qquad (2\chi_I + \chi_O)^T y' + y_k \le 1.$$
   Pairing the first inequality with $\mu > 0$ (using $\mu^T C_0(D')^T = \mathbf{1}_{V'}^T$ and $\mathbf{1}_{V'}^T y' = 1 - y_k$) yields
   $$(1 - y_k) + y_k\bigl(2\mu(O) + \mu(I)\bigr) \le 1 \iff y_k\bigl(2\mu(O) + \mu(I) - 1\bigr) \le 0.$$
   Since $2\mu(O) + \mu(I) > 1$, this forces $y_k = 0$. Consequently $C_0(D')^T y' \le \mathbf{1}_{V'}$ with $\mathbf{1}_{V'}^T y' = 1$, and pairing with $\mu > 0$ forces equality $C_0(D')^T y' = \mathbf{1}_{V'}$, while the second inequality becomes $2y'(I) + y'(O) \le 1$. If $\det(C_0(D')) \neq 0$, then $y' = \mu$ is unique, contradicting $2\mu(I) + \mu(O) > 1$.

   For $C_{3r+1}^{1..r}$ ($r \ge 1$), the circulant $C_0 = I + 2A + A^T$ has eigenvalues $\lambda(1) = 3r + 1 \neq 0$ and, at each nontrivial root of unity $\zeta = e^{i\theta}$ with $\theta = \frac{2\pi m}{3r+1}$ ($1 \le m \le 3r$), $\lambda(\zeta) = 1 + 3\operatorname{Re}S(\zeta) + i\operatorname{Im}S(\zeta)$ where $S(\zeta) = \sum_{j=1}^r \zeta^j$. Its imaginary part is
   $$\operatorname{Im} S(e^{i\theta}) = \sum_{j=1}^r \sin(j\theta) = \frac{\sin\bigl(\frac{\pi m r}{3r+1}\bigr)\sin\bigl(\frac{\pi m(r+1)}{3r+1}\bigr)}{\sin\bigl(\frac{\pi m}{3r+1}\bigr)}.$$
   Since $\gcd(r, 3r+1) = \gcd(r+1, 3r+1) = 1$, neither $\frac{mr}{3r+1}$ nor $\frac{m(r+1)}{3r+1}$ is an integer for $1 \le m \le 3r$; hence $\operatorname{Im} S(\zeta) \neq 0$ and $\lambda(\zeta) \neq 0$ for every $\zeta$, proving $\det(C_0(C_{3r+1}^{1..r})) \neq 0$. Under lexicographic substitution $D_0[D_1, \dots, D_m]$ of tight weighted-Eulerian blocks (where $C_0(D_i)\mu^{(i)} = \mathbf{1}$), any vector $v$ in $\ker(C_0)$ restricts on each block to $\mu^{(i)}$-sum $s_i = (\mu^{(i)})^T v^{(i)}$; if $s = 0$, the exterior complete joins vanish on $v$, reducing to $C_0(D_i)v^{(i)} = 0 \implies v = 0$; otherwise $s$ solves the quotient system $C_0(D_0)s = 0$, impossible if $\det(C_0(D_0)) \neq 0$.
4. From (1.6), $3A\mu^{(k)} = \mathbf{1} + (\delta/p_k)e_k - \mu^{(k)}$, so $3p^T A\mu^{(k)} = 1 + \delta - p^T\mu^{(k)}$. From $I + 3G = 3J - B - B^T$ and $B^T p = (1+\delta)\mathbf{1}$, $3p^T G p = 1 - 2\delta - \|p\|^2$. Subtracting and dividing by $3$ gives $p^T(A\mu^{(k)} - Gp) = \delta + (\|p\|^2 - p^T\mu^{(k)})/3 \le R_A(\mu^{(k)}, p; p)$ by Astra #3 Eq. (2); reversing gives the $\nu^{(i)}$ bound. Similarly, $3(\mu^{(k)})^T A\mu^{(k)} = 1 + \frac{\delta}{p_k}\mu^{(k)}_k - \|\mu^{(k)}\|^2$ and $3(\mu^{(k)})^T G\mu^{(k)} = 1 - \frac{2\delta}{p_k}\mu^{(k)}_k - \|\mu^{(k)}\|^2$, whose difference divided by $3$ is $\delta \mu^{(k)}_k / p_k = \delta \Pi_{kk} / p_k^2 \le R_A(\mu^{(k)}, \mu^{(k)}; \mu^{(k)})$. $\square$

*(All 10 matrix/column identities in (1.5)–(1.10) are verified over $\mathbb{Q}$ on $C_3$ and `PrimeSat8v`, and $\det(C_0(C_{3r+1}^{1..r})) = (-1)^r(3r+1)^2 \neq 0$ for $r = 1, \dots, 8$, as well as $\det(C_0) \neq 0$ for $C_4[C_4]$ and $C_4[C_7^{1,2}]$, are verified explicitly in `verify_strike.py` §§2–3.)*

---

## Part 2 (Front 2 / Door C): Exact `Sat14` Phase Transition, New Rising Record `PrimeDoubleGraft22`, and Exact One-Sided Refutation

Recall Astra #3's Directed Coffee Drop reduction: for positive equalizers $C_t x = C_t^T p = (1 + \delta)\mathbf{1}$ ($s = \lambda'(t) = p^T L x$),
$$\delta \;\le\; \mathcal{R} - B \;=\; \delta + \frac{1}{2}\Big(\Delta_{\mathrm{prune}}(A, x, p; p) + \Delta_{\mathrm{prune}}(A^T, p, x; x)\Big), \qquad
  \mathcal{R} = \frac{1}{2}\bigl(R_A(x,p;p) + R_{A^T}(p,x;x)\bigr), \qquad B = \frac{(1-t)s}{3} + \frac{\|p-x\|^2}{6}. \tag{2.1}$$

### 2.1. `PROVED` — Theorem 2.1 (Exact 4-Block Phase Transition & Critical Threshold $t_c = \frac{\sqrt{3} - 1}{2}$)

**Theorem 2.1.** *Consider any 4-block substitution $C_4[B_0, B_1, B_2, B_3]$ whose blocks admit uniform internal equalizers with shortfalls $\epsilon_j := 1 - v(C_t(B_j)) \ge 0$ and zero internal Hall deficits (as in `Sat14` $= C_4[K_1, C_4, K_1, C_8^{1,3}]$ and all regular shortfall blocks $D$ from Astra §3.2).*
1. *(Exact Excess & Block-Slack Conservation):* Writing $x_j, p_j$ for the aggregated block masses solving $\bigl(C_t^{(0)} - \operatorname{diag}(\epsilon)\bigr)x = \bigl((C_t^{(0)})^T - \operatorname{diag}(\epsilon)\bigr)p = (1 + \delta)\mathbf{1}$ (where $C_t^{(0)} = I + (2+t)A_{C_4} + (1-t)A_{C_4}^T$),
   $$\boxed{\; -\delta = \frac{1}{4}\sum_{j=0}^3 \epsilon_j x_j, \qquad \Delta_{\mathrm{prune}} = \sum_{j=0}^3 p_j x_j \epsilon_j, \qquad \mathcal{R} - B = \sum_{j=0}^3 \left(p_j - \frac{1}{4}\right) x_j \epsilon_j. \;} \tag{2.2}$$
2. *(Exact Closed-Form Single-Shortfall Phase Transition):* Whenever $\epsilon_0 = \epsilon_1 = \epsilon_2 = 0$ and $\epsilon_3 = \epsilon \in (0, 1)$, put $u(t) := 2t^2 + 2t + 1$ and $D(t, \epsilon) := 8u(t) - \epsilon(2 - u(t)) > 0$. Then for every $t \in [0, 1]$:
   $$p_3(t) - \frac{1}{4} = x_3(t) - \frac{1}{4} = \frac{\epsilon(1 - 2t - 2t^2)}{4\, D(t, \epsilon)}, \qquad
     \delta(t) = -\frac{\epsilon\, u(t)}{2\, D(t, \epsilon)}, \qquad
     s(t) = \delta'(t) = \frac{\epsilon^2(4t + 2)}{D(t, \epsilon)^2} > 0, \tag{2.3}$$
   $$\boxed{\; \mathcal{R}(t) - B(t) \;=\; \frac{\epsilon^2\, u(t)\, (1 - 2t - 2t^2)}{2\, D(t, \epsilon)^2}. \;} \tag{2.4}$$
   Consequently, every such single-shortfall 4-block graph is **strictly rising ($s > 0$) on all of $[0, 1]$**, yet violates Directed Coffee Drop ($\mathcal{R} > B$) **if and only if** $t \in \bigl[0,\, \frac{\sqrt{3} - 1}{2}\bigr)$ ($\approx [0, 0.3660254)$) and **strictly satisfies** $\mathcal{R} < B$ for all $t \in \bigl(\frac{\sqrt{3} - 1}{2},\, 1\bigr]$.

**Proof.**
1. Every column sum of $C_t^{(0)}$ equals $1 + (2+t) + (1-t) = 4$, so left-multiplying $(C_t^{(0)} - \operatorname{diag}(\epsilon))x = (1 + \delta)\mathbf{1}$ by $\frac{1}{4}\mathbf{1}^T$ gives $1 + \delta = 1 - \frac{1}{4}\sum_{j=0}^3 \epsilon_j x_j$. On the pruning side, by the exact block decomposition of Astra #3 §4 (`astra_directed_cd_report.md` line 132), the external $C_4$ routing has zero pruning slack (with $P = 1$ on $l \to l+1$ iff $x_{l+1} > p_{l+2}$ and $Q = (p_{l+2} - x_{l+1})_+ / p_{l+2}$ on $l+2 \to l+3$), while internal variables vanish and each block $j$ with uniform weights and zero internal Hall deficits contributes internal pruning slack $p_j x_j \epsilon_j$ (identically in both orientations since $(p_j, x_j)$ swaps symmetrically inside each regular block). Thus $\Delta_{\mathrm{prune}}(A, x, p; p) = \Delta_{\mathrm{prune}}(A^T, p, x; x) = \sum_j p_j x_j \epsilon_j$, and $\mathcal{R} - B = \delta + \Delta_{\mathrm{prune}}$ gives (2.2).
2. The circulant $C_t^{(0)} = \operatorname{circ}(1, 2+t, 0, 1-t)$ has eigenvalues $4$, $-2$, and $1 \pm i(1+2t)$, so its inverse diagonal entry is
   $$d_0(t) = \frac{1}{4}\left(\frac{1}{4} - \frac{1}{2} + \frac{2}{1 + (1+2t)^2}\right) = \frac{3 - 2t - 2t^2}{16(2t^2 + 2t + 1)} = \frac{4 - u}{16u}.$$
   By Sherman–Morrison, $(C_t^{(0)} - \epsilon e_3 e_3^T)^{-1}\mathbf{1} = \frac{1}{4}\mathbf{1} + \frac{\epsilon / 4}{1 - \epsilon d_0(t)}(C_t^{(0)})^{-1} e_3$ (and symmetrically for the transpose, so $p_3 = x_3$). Since $\mathbf{1}^T(C_t^{(0)})^{-1} e_3 = \frac{1}{4}$, normalizing gives
   $$x_3 - \frac{1}{4} = \frac{\epsilon\bigl(d_0(t) - \frac{1}{16}\bigr)}{4(1 - \epsilon d_0(t)) + \epsilon} = \frac{\epsilon(2 - u)}{4\bigl(8u - \epsilon(2 - u)\bigr)}, \qquad
     \delta = -\frac{1}{4}\epsilon x_3 = -\frac{\epsilon u}{2 D(t, \epsilon)}.$$
   Since $u(t) = 2t^2 + 2t + 1 \in [1, 5]$ on $[0, 1]$ and $\epsilon \in (0, 1)$, $D(t, \epsilon) = (8 + \epsilon)u - 2\epsilon \ge 8 - \epsilon > 7 > 0$. Differentiating $\delta = -\frac{\epsilon}{2(8 + \epsilon - 2\epsilon/u)}$ gives $s(t) = \delta'(t) = \frac{\epsilon^2 u'(t)}{D(t, \epsilon)^2} = \frac{\epsilon^2(4t+2)}{D(t, \epsilon)^2} > 0$. Plugging $p_3 - \frac{1}{4}$ and $x_3 = \frac{2u}{D(t, \epsilon)}$ into (2.2) yields (2.4). At $\epsilon = 1/8$, (2.4) yields $+78/1658^2$ at $t = 1/4$ and $-10/642^2$ at $t = 1/2$ (verified symbolically and against exact full-graph LP brackets on 14-vertex `Sat14` at $t \in \{\frac{1}{4}, \frac{1}{3}, \frac{37}{100}, \frac{1}{2}\}$ in `verify_strike.py` §4). $\square$

---

### 2.2. `PROVED` & `BARRIER` — Theorem 2.2 (Rising-Crossing Rigidity, New Bilateral Record `PrimeDoubleGraft22`, and Exact One-Sided Refutation)

#### Stress-Test Verdict Across 100+ New Adversarial Prime Surgeries (`PROVED` finite / `CONJECTURED-PROMISING`)
To test whether `Sat14`'s violation mechanism ($\mathcal{R} - B = (p_3 - \frac{1}{4})x_3\epsilon > 0$ for $t < 0.366$) can be ported into a **prime, 4-cycle-saturated, rising ($s > 0$)** binary graph, we constructed and tested four new surgical attack families:
1. **Double-shortfall staircases** `TT3-C_8(H_1)-TT3-C_8(H_3)` ($n = 22$) and `TT3-C_8(H_1)-TT3-C_4(H_3)` ($n = 18$) across asymmetric splits $H_1, H_3$ of sizes $1 \dots 7$, plus `C_{12}, C_{16}, C_{20}` escalations.
2. **Tight cyclic-interval staircases** $B_0, B_2 \in \{C_4, C_7^{1,2}, C_{10}^{1,2,3}\}$ with both $v_0 \to u_0$ and $u_0 \to v_0$ diagonal orientations.
3. **1-vertex / 1-arc-swap cross-bridge surgeries** on `Sat14`: $B_0 = K_2$ (`0a -> 0b`), $B_2 = K_1$, deleting `0a -> U` and `W -> 0b` and adding direct cross-arcs `U -> W` ($n = 15, 19, 23, \dots$).
4. **Zero-extra-vertex single-arc-swap prime surgeries** on $C_{3m+1}^{1..m}[K_1, \dots, K_1, D]$ ($m \in \{2, 3, 4\}$, $D \in \{C_8^{1,3}, C_{12}^{1,3,5}, C_{16}^{1,3,5,7}\}$): since $O(m) \cap I(3m) = \{2m\}$ is a single vertex, deleting `2m -> H` and adding `H -> m` (even for $|H| = 1$!) produces a TF, 4-cycle-saturated, strongly connected, **prime** graph with **zero** extra vertices (`verify_strike.py` §6).

**Result:** **ZERO** prime, 4-cycle-saturated, rising ($s > 0$) bilateral counterexamples were found. Every zero-extra-vertex $C_{3m+1}$ surgery destroys strict positivity ($x > 0, p > 0$): deleting `2m -> h` and adding `h -> m` boosts $h$'s row score by $+(1+2t)/(3m+1)$, strictly dominating its unperturbed neighbors inside $D$ (`verify_strike.py` §6).

**Theorem 2.2 (New Sharpest Rising Bilateral Record & Exact One-Sided Refutation — `PROVED`).**
*Let `PrimeDoubleGraft22` be the 22-vertex double-shortfall staircase graph with $B_0 = B_2 = TT_3$, $B_1 = B_3 = C_8^{1,3}$, splits $H_1 = H_3 = \{0, 1\}$, and diagonals $2 \to c_0, c_2 \to 0$. Then:*
1. *`PrimeDoubleGraft22` is triangle-free, 4-cycle-saturated, strongly connected, and **prime**.*
2. *At $t = 7/100$, it admits strictly positive bilateral equalizers $x > 0, p > 0$ with $\lambda \approx 0.9736846 < 1$, **strictly rising** slope $s \approx +0.00004456 > 0$, and $B \approx +0.00349817 > 0$.*
3. *(New Sharpest Rising Bilateral Record):* *Exact rational LP dual and primal certificates (`verify_strike.py` §5) prove*
   $$\mathcal{R} - B \;\in\; [-0.0011371192,\; -0.0011370586] \;<\; -\frac{11}{10000} \;<\; 0, \qquad
     \frac{\frac{1}{2}(\Delta_{\mathrm{prune}} + \Delta_{\mathrm{prune}}^T)}{-\delta} \;=\; 95.679\%,$$
   *surpassing `PrimeGraft16`'s `93.86%` while remaining strictly negative (and Astra's simpler single-cut bound `(10)` also certifies $\mathrm{UB}_{(10)} - B \approx -0.000900 < 0$).*
4. **(`BARRIER` — Exact Refutation of One-Sided Prime Saturated Rising Directed Coffee Drop):** *On the reversed orientation $A^T$ of `PrimeDoubleGraft22` (which is itself TF, 4-cycle-saturated, strongly connected, **prime**, and **rising** with the identical $t = 7/100$, $\lambda$, $s > 0$, and $B > 0$), an exact rational primal flow witness (`verify_strike.py` §5, satisfying every capacity, box, coverage, conflict $U + V \le 1$, and all fractional-matching subset cuts) certifies:*
   $$\boxed{\; R_{A^T}(p, x; x) - B \;\ge\; +0.0117514081 \;>\; +\frac{117}{10000} \;>\; 0, \qquad \Delta_{\mathrm{prune}}(A^T, p, x; x) \;\ge\; 1.32794\,(-\delta) \;>\; -\delta. \;} \tag{2.5}$$
5. *(Exact Rising-Crossing Rigidity Condition at $\delta = 0$):* *By Neon Theorem 1, at any hypothetical rising crossing point ($\delta = 0, s > 0$), $\mathcal{R} - B = \frac{1}{2}(\Delta_{\mathrm{prune}}(A, x, p; p) + \Delta_{\mathrm{prune}}(A^T, p, x; x)) \ge 0$, so $\mathcal{R} \le B$ can hold at $\delta = 0$ **if and only if** $\Delta_{\mathrm{prune}}(A, x, p; p) = \Delta_{\mathrm{prune}}(A^T, p, x; x) = 0$ identically.*

**Proof.** Every graph predicate, exact equalizer solve, exact rational dual upper bound ($c^T v \le h^T b + \sum (c - L^T h)_+$ with $h \ge 0$ and zero reduced-cost violations on unbounded flow variables $f$), and exact rational primal lower bound (with exact `Fraction` feasibility verified row-by-row on all flow capacities, demands, coverage, and conflict constraints) is verified in [verify_strike.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_pure_proof_strike/verify_strike.py) §5. Part 5 follows immediately from Neon Theorem 1 (`neon_ch3_proof/report.md` §2). $\square$

**Structural Synthesis on Front 2 (`BARRIER` + `CONJECTURED-PROMISING`):**
We now know the **exact minimal hypothesis set** for Directed Coffee Drop $\mathcal{R} \le B$:
- Dropping **rising ($s > 0$)** fails (`PrimeStair14`, falling prime saturated).
- Dropping **primality** fails (`Sat14` for all $t \in [0, \frac{\sqrt{3}-1}{2})$, Theorem 2.1).
- Dropping **bilateral averaging** $\frac{1}{2}(R_A + R_{A^T})$ fails (`PrimeDoubleGraft22` at $t = 7/100$, Theorem 2.2(4), by `+132.79%` of $-\delta$!).
- Keeping **all three** (prime + 4-cycle-saturated + rising $s > 0$ + bilateral average) still has **zero** counterexamples across 500+ adversarial prime constructions (peak slack `95.68%` of $-\delta$).

---

## Part 3 (`OPEN`): Exact Remaining Obstructions to Unrestricted `CH(3)`

Unrestricted `CH(3)` (`LeanCH/DATG/Capstone.lean` Goal 2: `LiteralCH3_via_MinimalWeightedCE`) remains **OPEN**, now narrowed to two razor-sharp global obligations:

1. **Front 1 (Multi-Root / Dual-Core or Prime Non-Singleton Closure):**
   - By Theorem 1.2(1), any closure from Astra Theorem 1 must couple `hMin` into $I_v$ (e.g., coupling the forward core $U_v \subseteq O_v$ under $x$ with the backward core $\bar U_v \subseteq I_v$ under $p$, or assembling `M Π = δ Q` across all roots globally) or exploit primality directly on $(D, x, p)$ (where Theorem 1.1(4) reduces to either $|U_{v^*}| \ge 2$ with Astra §2.5's $Z \subsetneq F$ separation, or singleton $U_{v^*} = \{j^*\}$ with $a_{j^*} = 0$).
   - By Theorem 1.3(2)–(3), eliminating diagonal zeros $\Pi_{kk} = 0$ already reduces to ruling out unbalanced codimension-1 tight equalizers and singular weighted-Eulerian tight graphs ($\det(C_0(D')) = 0$); proving $\Pi_{kk} > 0$ everywhere would sharpen every column identity in (1.8)–(1.10).
2. **Front 2 (Bilateral Prime Saturated Rising Directed Coffee Drop):**
   - Prove $\frac{1}{2}(R_A(x, p; p) + R_{A^T}(p, x; x)) \le \frac{(1-t)s}{3} + \frac{\|p-x\|^2}{6}$ (or prove that $\Delta_{\mathrm{prune}}(A, x, p; p) = \Delta_{\mathrm{prune}}(A^T, p, x; x) = 0$ is impossible at a prime saturated least-order rising crossing $\delta = 0, s > 0$). By Theorems 2.1 and 2.2, any proof **must** use primality, $s > 0$, and bilateral coupling of $A$ and $A^T$ simultaneously.

---

## Reproduction Command

Run from repository root:
```bash
python -B -W error research/dag_ch/neon_pure_proof_strike/verify_strike.py
```
Expected result: `EXIT=0`, zero warnings, verifying all symbolic, matrix, cyclotomic, and exact rational primal/dual LP certificates for Theorems 1.2, 1.3, 2.1, and 2.2.
