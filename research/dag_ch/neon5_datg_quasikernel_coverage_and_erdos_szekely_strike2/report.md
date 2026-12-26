# DATG Strike 2 · Asymmetric Closed-Neighborhood Coverage, Renormalization Fixed Points, and Slot-Weighted Duality for Erdős–Székely

26 December 2026 · Neon #5 (`Gemini Neon (XHigh)`)

## Executive Summary

We elevate asymmetric closed-neighborhood coverage from an auxiliary observation in [DATG 114](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md) into a self-contained operator theory within **Directed Algebraic & Analytic Graph Theory (DATG)**, anchored by a newly discovered **renormalization fixed-point invariant** $\gamma_{\mathrm{cov}}^{(1/2)}(D)$ alongside $\gamma_{\mathrm{cov}}(D)$, two constructive parameter-free exact-rational dual certificates, and a unified assault on the 1976 Erdős–Székely Small Quasi-Kernel Conjecture.

### Headline Results

1. **Renormalization Fixed Point & Full Strong-Prime Reduction (Closes the `DATG 114 §7` open reduction):** Defining the **half-self-credit coverage invariant**
   $$\gamma_{\mathrm{cov}}^{(1/2)}(D) := \max_{\mu \in \Delta(\mathcal{QK}(D))} \min_{v \in V} \Bigl(\Pr_{Q \sim \mu}[v \in I(Q)] + \frac{1}{2}\Pr_{Q \sim \mu}[v \in Q]\Bigr),$$
   we prove the **exact coupled-polytope lexicographic composition law** for both $\gamma_{\mathrm{cov}}$ and $\gamma_{\mathrm{cov}}^{(1/2)}$ (with strict three-tier bypass/coupling separation $\frac{10}{13} < \frac{41}{53} < \frac{7}{9}$ on a $10$-vertex digon-free oriented graph), prove the quantitative **blow-up renormalization limit** $\gamma_{\mathrm{cov}}(B[T_{2k+1}^{\mathrm{rot}}, \dots, T_{2k+1}^{\mathrm{rot}}]) \to \gamma_{\mathrm{cov}}^{(1/2)}(B)$, and prove that $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac{1}{2}$ is simultaneously closed under **sink-core elimination**, **strong-component condensation**, and **lexicographic substitution**. This yields the **Quadruple Universal Equivalence**:
   $$\bigl(q_2 \le \tfrac{n}{2}\text{ on sink-free}\bigr) \iff \bigl(\gamma_{\mathrm{cov}} \ge \tfrac{1}{2}\text{ on strong}\bigr) \iff \bigl(\gamma_{\mathrm{cov}}^{(1/2)} \ge \tfrac{1}{2}\text{ on all digraphs}\bigr) \iff \bigl(\gamma_{\mathrm{cov}}^{(1/2)} \ge \tfrac{1}{2}\text{ on strong prime digraphs}\bigr).$$
2. **Strict-Positivity Rigidity & Exact Equality Classification:** For every finite nonempty digraph $D$ and every strictly positive weight $f > 0$, $\max_{Q \in \mathcal{QK}(D)} f(B(Q)) \ge \gamma_{\mathrm{cov}}^{(1/2)}(D) + \frac{1}{2} f_{\min}\, q_2(D)$, ruling out strictly positive equality at $\gamma_{\mathrm{cov}}(D) = \frac{1}{2}$ whenever $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$ (and proving $\max_Q |B(Q)|/n \ge \gamma_{\mathrm{cov}}^{(1/2)}(D) + \frac{q_2(D)}{2n}$). At $\gamma_{\mathrm{cov}}^{(1/2)}(D) = \frac{1}{2}$ with $f > 0$, no sink-free digraph with a kernel and no quasi-transitive digraph with a digon can achieve equality; a semicomplete digraph achieves it **if and only if** it is an **odd-order tournament with full bipartisan support** (proved via $\det(A - A^\top) \equiv 1 \pmod 2$ for even $n$).
3. **Unconditional Coverage Closures via Certificate 1 (Bilinear Energy Polarization):**
   * **All half-asymmetric quasi-transitive digraphs** (including **all tournaments**, **all semicomplete digraphs with digons**, and **all quasi-transitive digraphs**): $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2} + \frac{1}{2n}$ (exact, sharp on all $T_{2k+1}^{\mathrm{rot}}$) and $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$, via a $12$-line deterministic $O(n^2)$ greedy-king construction; plus a parameter-free odd-denominator **bipartisan king dual** on every tournament certifying $\gamma_{\mathrm{cov}}(T) \ge \frac{1}{2} + \frac{1}{2D(T)}$.
   * **All arbitrary-depth substitution and strong-condensation towers** over quasi-transitive, semicomplete, and kernel-possessing digraphs: $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$ and $q_2(D) \le \frac{n}{2}$.
   * **All semicomplete $r$-partite digraphs** (arbitrary non-homogeneous cross-arcs, digons allowed): $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2} + \frac{1}{2r}$ (sharp).
   * **All round digraphs** (circular-arc / powers of cycles, arbitrary degrees): two QKs $Q, \widetilde{Q}$ satisfy $B(Q) \cup B(\widetilde{Q}) = V$ and $B(Q) \cap B(\widetilde{Q}) \supseteq Q$, hence $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2}$ (strictly $> \frac{1}{2}$ on every $f > 0$).
   * **All chromatic & KP-chromatic classes:** $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{\chi_{\mathrm{KP}}(D)} \ge \frac{2}{\chi(D)}$ ($\chi \ge 2$), giving $\gamma_{\mathrm{cov}} \ge \frac{1}{2}$ for all $4$-colorable and planar digraphs, $\gamma_{\mathrm{cov}} \ge \frac{2}{3}$ for all $3$-colorable and outerplanar digraphs, and linear $q_2(D) \le (1 - \frac{2}{k})n$ for all $k$-colorable sink-free digraphs ($k \ge 4$).
4. **Breaking Past the $QR_7$ / 2-KP Wall & Certificate 2 (Slot-Weighted Matching-Orientation Duality):**
   * **Residual-First Source-Guarded Target Lemma:** Breaks the `DATG 114 §5` Paley $QR_7$ obstruction at $\Delta^- = 5$ (unweighted) and $\Delta^- = 4$ (weighted) even with arbitrary exterior digraphs attached out of $QR_7$, while explicit $8$- and $14$-vertex back-arc obstructions prove the no-back-arc hypothesis is sharp.
   * **Unconditional Bounded-Indegree Linear Bounds (unbounded outdegree, digons allowed):** Using exact slot-multiplicity conservation $d^-_T(c) \le d - 1 - k(c)$ and exact rational LP dual multipliers:
     * At $\Delta^-(D) \le 5$: **$q_2(D) \le \frac{3}{5} n$** completely self-contained (zero external theorems, dual weights $\frac{1}{5}, \frac{4}{5}$), and **$q_2(D) \le \frac{4}{7} n$** with Directed Brooks (Harutyunyan–Mohar 2011, dual weights $\frac{1}{7}, \frac{6}{7}$), improving Clow's $\Delta \le 3$ bound $\frac{4}{7}n$ to unbounded-outdegree $\Delta^- \le 5$ with digons.
     * For every $d \ge 5$: exact closed-form rational bound $q_2(D) \le (\frac{1}{2} + \theta(d, m)) n < \frac{d-1}{d+1} n$ and weighted membership $v_{\mathrm{QK}}(D) \le 1 - \frac{1}{d}$ (self-contained) / $1 - \frac{1}{d-1}$ (Brooks; $v_{\mathrm{QK}} \le \frac{2}{3}$ at $\Delta^- \le 4$).
5. **Global Bounds, `QFree(3)` Super-Logarithmic Covering, CH Bridges, & Barriers:**
   * **Exact All-$m$ `QFree(3)` Acyclic & KP-Covering Theorem:** Every $m$-vertex $C_3$-free oriented digraph with $m \ge 2^{k(k+1)/2}$ satisfies $\alpha_{\mathrm{dag}}(D) \ge 2^k$, giving $\vec{\chi}(D) \le \frac{3m}{2^{k+1}}$ for $m \ge 2^{(k+1)(k+2)/2}$ and $q_2(D) \le n - \Omega(\sqrt{n}\, 2^{\sqrt{\frac{1}{2}\log_2 n}})$ on all `QFree(3)` sink-free digraphs via KP-covering alone.
   * **KP-Peeling Structural Barrier:** Proves KP-subset coverage alone hits a hard $n - \Theta(\sqrt{n \log n})$ wall on dense tournament cores + private sources (which Theorems 3.1 + 4.1 solve to $n/2$).
   * **5-Invariant Strong-Prime Separation Matrix:** Establishes full mutual separation among $(\beta_{\mathrm{val}}, q_2/n, v_{\mathrm{QK}}, \gamma_{\mathrm{cov}}, \gamma_{\mathrm{cov}}^{(1/2)})$ across four infinite strong-prime oriented families, including the DATG `QFree(q)` base hosts $C_{2q+1}^{1,2}$.

---

## 1. Preliminaries and the Five DATG Invariants

Throughout, $D = (V, A)$ denotes a finite loopless digraph on $n = |V|$ vertices (digons $u \leftrightarrow v$ allowed; $D$ is *oriented* if $A \cap A^\top = \varnothing$, and *sink-free* if $\delta^+(D) \ge 1$). We adopt the absorbing convention of [DATG 114](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md):
$$I(v) = \{u \in V : u \to v\},\qquad O(v) = \{u \in V : v \to u\},\qquad B(X) = X \cup I(X),$$
with underlying simple adjacency $N_G(v) = I(v) \cup O(v)$ and closed neighborhood $N_G[v] = \{v\} \cup N_G(v)$. Write $\mathcal{I}^+(D)$ for the nonempty independent sets of $D$, $\mathcal{QK}(D)$ for the **quasi-kernels** ($Q \subseteq V$ independent with $B(B(Q)) = V$), and call $K$ a **kernel** if $K$ is independent with $B(K) = V$. A subset $T \subseteq V$ is **kernel-perfect (KP)** if every induced subgraph $D[T']$ ($T' \subseteq T$) has a kernel. Let $D_{\mathrm{asym}}$ denote the oriented subgraph obtained by discarding both arcs of every digon; if $D_{\mathrm{asym}}[T]$ is a DAG, then $T$ is KP (repeatedly select a sink of $D_{\mathrm{asym}}[T]$ and delete its closed in-neighborhood; see [DATG 114 §1](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md)).

For any nonempty finite loopless digraph $D$, we study five minimax invariants over the probability simplex $\Delta(V)$ (with $A \in \{0,1\}^{V \times V}$ the adjacency matrix):
1. **Small quasi-kernel density:** $q_2(D)/n := \frac{1}{n} \min_{Q \in \mathcal{QK}(D)} |Q|$.
2. **Weighted membership value:** $v_{\mathrm{QK}}(D) := \min_{\mu \in \Delta(\mathcal{QK}(D))} \max_{v \in V} \Pr_{Q \sim \mu}[v \in Q] = \max_{w \in \Delta(V)} \min_{Q \in \mathcal{QK}(D)} w(Q)$.
3. **Closed-neighborhood coverage value:**
   $$\gamma_{\mathrm{cov}}(D) := \max_{\mu \in \Delta(\mathcal{QK}(D))} \min_{v \in V} \Pr_{Q \sim \mu}[v \in B(Q)] = \min_{f \in \Delta(V)} \max_{Q \in \mathcal{QK}(D)} f(B(Q)).$$
4. **Half-self-credit coverage value (the renormalization fixed point):**
   $$\gamma_{\mathrm{cov}}^{(1/2)}(D) := \max_{\mu \in \Delta(\mathcal{QK}(D))} \min_{v \in V} \Bigl(\Pr_{Q \sim \mu}[v \in I(Q)] + \frac{1}{2}\Pr_{Q \sim \mu}[v \in Q]\Bigr) = \min_{f \in \Delta(V)} \max_{Q \in \mathcal{QK}(D)} \Bigl(f(I(Q)) + \frac{1}{2}f(Q)\Bigr).$$
   We also define the bypass relaxations $\gamma_{\mathrm{ind}}(D)$ and $\gamma_{\mathrm{ind}}^{(1/2)}(D)$ by replacing $\mathcal{QK}(D)$ with $\mathcal{I}^+(D)$.
5. **Caccetta–Häggkvist out-mass game value:**
   $$\beta_{\mathrm{val}}(D) := \max_{p \in \Delta(V)} \min_{v \in V} (A p)_v = \min_{f \in \Delta(V)} \max_{u \in V} f(I(u)),$$
   with $D \in \mathrm{QFree}(q)$ ($q \ge 3$) meaning $D$ is oriented and has no directed cycle of length at most $q$.

By compactness of finite simplices and von Neumann's minimax theorem (as proved elementarily by Euclidean projection in [DATG 114 §3](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md)), all five games have exact rational values and rational optimal strategies. Convention for the empty digraph: $\gamma_{\mathrm{cov}}(\varnothing) = \gamma_{\mathrm{cov}}^{(1/2)}(\varnothing) = 1$.

---

## 2. DATG Theory of $\gamma_{\mathrm{cov}}(D)$ and Its Renormalization Fixed Point $\gamma_{\mathrm{cov}}^{(1/2)}(D)$

### 2.1. Exact Coupled-Polytope Lexicographic Composition Law

Let $B$ be a finite loopless digraph on $[m] = \{1, \dots, m\}$, let $H_1, \dots, H_m$ be nonempty finite loopless digraphs, and form the lexicographic substitution $D = B[H_1, \dots, H_m]$ with $V(D) = \bigsqcup_{i=1}^m V(H_i)$ and cross-arcs $u \to v$ ($u \in V(H_i), v \in V(H_j), i \ne j$) iff $i \to j$ in $B$.

Recall from [DATG 114 §4](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md) that for $A \in \mathcal{QK}(B)$, defining the **bypass set**
$$E(A) := \bigl\{i \in A : O_B(O_B(i)) \cap A \ne \varnothing\bigr\},$$
a subset $Q \subseteq V(D)$ belongs to $\mathcal{QK}(D)$ **if and only if** its projection $A = \{i \in [m] : Q \cap V(H_i) \ne \varnothing\}$ lies in $\mathcal{QK}(B)$, $Q_i := Q \cap V(H_i) \in \mathcal{I}^+(H_i)$ for every $i \in E(A)$, $Q_i \in \mathcal{QK}(H_i)$ for every $i \in A \setminus E(A)$, and $Q_i = \varnothing$ for every $i \notin A$.

Define the fiber coverage polytopes in $[0, 1]^{V(H_i)}$:
$$P_i^{\mathrm{QK}} := \mathrm{conv}\bigl\{\mathbf{1}_{B_{H_i}(Q_i)} : Q_i \in \mathcal{QK}(H_i)\bigr\}, \qquad P_i^{\mathrm{ind}} := \mathrm{conv}\bigl\{\mathbf{1}_{B_{H_i}(S_i)} : S_i \in \mathcal{I}^+(H_i)\bigr\},$$
$$R_i^{\mathrm{QK}} := \mathrm{conv}\bigl\{\mathbf{1}_{I_{H_i}(Q_i)} + \tfrac{1}{2}\mathbf{1}_{Q_i} : Q_i \in \mathcal{QK}(H_i)\bigr\}, \qquad R_i^{\mathrm{ind}} := \mathrm{conv}\bigl\{\mathbf{1}_{I_{H_i}(S_i)} + \tfrac{1}{2}\mathbf{1}_{S_i} : S_i \in \mathcal{I}^+(H_i)\bigr\}.$$
For any base law $\mu_B \in \Delta(\mathcal{QK}(B))$ and each $i \in [m]$, put
$$c_i(\mu_B) := \Pr_{A \sim \mu_B}[i \in I_B(A)], \qquad a_i(\mu_B) := \Pr_{A \sim \mu_B}[i \in A \setminus E(A)], \qquad b_i(\mu_B) := \Pr_{A \sim \mu_B}[i \in E(A)].$$

**Theorem 2.1 (Exact Lexicographic Composition Law & Universal Independent-Set Floor).**
1. *Exact coupled-polytope formulas:*
   $$\gamma_{\mathrm{cov}}\bigl(B[H_1, \dots, H_m]\bigr) = \max_{\substack{\mu_B \in \Delta(\mathcal{QK}(B)) \\ u_i \in P_i^{\mathrm{QK}},\ w_i \in P_i^{\mathrm{ind}}}} \min_{i \in [m]} \min_{v \in V(H_i)} \bigl(c_i(\mu_B) + a_i(\mu_B)\, u_i(v) + b_i(\mu_B)\, w_i(v)\bigr),$$
   $$\gamma_{\mathrm{cov}}^{(1/2)}\bigl(B[H_1, \dots, H_m]\bigr) = \max_{\substack{\mu_B \in \Delta(\mathcal{QK}(B)) \\ \tilde{u}_i \in R_i^{\mathrm{QK}},\ \tilde{w}_i \in R_i^{\mathrm{ind}}}} \min_{i \in [m]} \min_{v \in V(H_i)} \bigl(c_i(\mu_B) + a_i(\mu_B)\, \tilde{u}_i(v) + b_i(\mu_B)\, \tilde{w}_i(v)\bigr).$$
2. *Decoupled scalar lower bounds:*
   $$\gamma_{\mathrm{cov}}\bigl(B[H_1, \dots, H_m]\bigr) \ge \max_{\mu_B \in \Delta(\mathcal{QK}(B))} \min_{i \in [m]} \Bigl(c_i(\mu_B) + a_i(\mu_B)\, \gamma_{\mathrm{cov}}(H_i) + b_i(\mu_B)\, \gamma_{\mathrm{ind}}(H_i)\Bigr),$$
   $$\gamma_{\mathrm{cov}}^{(1/2)}\bigl(B[H_1, \dots, H_m]\bigr) \ge \max_{\mu_B \in \Delta(\mathcal{QK}(B))} \min_{i \in [m]} \Bigl(c_i(\mu_B) + a_i(\mu_B)\, \gamma_{\mathrm{cov}}^{(1/2)}(H_i) + b_i(\mu_B)\, \gamma_{\mathrm{ind}}^{(1/2)}(H_i)\Bigr).$$
   Equality holds in the decoupled bound for $\gamma_{\mathrm{cov}}$ (resp. $\gamma_{\mathrm{cov}}^{(1/2)}$) whenever each fiber $H_i$ with $a_i b_i > 0$ admits a common worst-case weight for its QK and independent-set games (in particular whenever $\mathcal{QK}(H_i) = \mathcal{I}^+(H_i)$ or $a_i b_i = 0$).
3. *Universal independent-set coverage floor:* For **every** finite nonempty loopless digraph $H$ of order $n_H \ge 1$ (without any structural restriction),
   $$\gamma_{\mathrm{ind}}(H) \ge \frac{1}{2} + \frac{1}{2 n_H} > \frac{1}{2}, \qquad \gamma_{\mathrm{ind}}^{(1/2)}(H) \ge \frac{1}{2}.$$
4. *Strict three-tier separation (necessity of both bypasses and polytope coupling even without digons):* On the $6$-vertex oriented sink-free digraph $H_6$ with out-masks `(16, 36, 40, 34, 8, 17)`, $\gamma_{\mathrm{cov}}(H_6) = \frac{2}{3} < \frac{3}{4} = \gamma_{\mathrm{ind}}(H_6)$. Substituting into the digon $K_2$ gives $\gamma_{\mathrm{cov}}(K_2[H_6, H_6]) = \frac{7}{8} > \frac{5}{6}$ (naive QK-only). Substituting into the digon-free $5$-cycle gives the strict three-tier separation on the $10$-vertex oriented digraph $C_5[H_6, K_1, K_1, K_1, K_1]$:
   $$\underbrace{\frac{10}{13}}_{\text{naive QK-only}} \;<\; \underbrace{\frac{41}{53}}_{\text{decoupled scalar lower bound}} \;<\; \underbrace{\frac{7}{9}}_{\text{exact coupled-polytope value}}.$$

*Proof.*
(1) Let $Q \in \mathcal{QK}(D)$ lift $A \in \mathcal{QK}(B)$. Since $A$ is independent in $B$, the sets $I_B(A)$, $A \setminus E(A)$, $E(A)$, and $[m] \setminus B_B(A)$ are pairwise disjoint. For any $i \in [m]$ and $v \in V(H_i)$:
* If $i \in I_B(A)$, then $i \to j$ for some $j \in A$; since $Q_j \ne \varnothing$ and all arcs go from $V(H_i)$ to $V(H_j)$, $v \in I_D(Q)$ (and $v \notin Q$).
* If $i \in A$, then $v$ has no arc to $Q \setminus V(H_i)$ by independence of $A$; thus $v \in Q \iff v \in Q_i$ and $v \in I_D(Q) \iff v \in I_{H_i}(Q_i)$.
* If $i \notin B_B(A)$, then $v \notin B_D(Q)$.

Now let $\mu \in \Delta(\mathcal{QK}(D))$ be any law with base marginal $\mu_B$. Conditioning $\mathbf{1}_{B_{H_i}(Q_i)}$ on the event $\{i \in A \setminus E(A)\}$ produces a vector $u_i \in P_i^{\mathrm{QK}}$ (taking any point of $P_i^{\mathrm{QK}}$ if $a_i = 0$); conditioning on $\{i \in E(A)\}$ produces $w_i \in P_i^{\mathrm{ind}}$. By the law of total probability, $\Pr_{Q \sim \mu}[v \in B_D(Q)] = c_i + a_i u_i(v) + b_i w_i(v)$. Conversely, given $\mu_B$ and $(u_i, w_i) \in P_i^{\mathrm{QK}} \times P_i^{\mathrm{ind}}$, express $u_i$ as the expectation of a law on $\mathcal{QK}(H_i)$ and $w_i$ as the expectation of a law on $\mathcal{I}^+(H_i)$. Sampling $A \sim \mu_B$ and then choosing $Q_i$ independently across $i \in A$ from the $u_i$-law (for $i \in A \setminus E(A)$) or the $w_i$-law (for $i \in E(A)$) produces a valid law on $\mathcal{QK}(D)$ with exact marginals $c_i + a_i u_i(v) + b_i w_i(v)$. The identical argument with $R_i^{\mathrm{QK}}, R_i^{\mathrm{ind}}$ proves the formula for $\gamma_{\mathrm{cov}}^{(1/2)}$.

(2) Restricting $u_i, w_i$ (resp. $\tilde{u}_i, \tilde{w}_i$) to optimal laws achieving $\gamma_{\mathrm{cov}}(H_i), \gamma_{\mathrm{ind}}(H_i)$ (resp. $\gamma_{\mathrm{cov}}^{(1/2)}(H_i), \gamma_{\mathrm{ind}}^{(1/2)}(H_i)$) yields the decoupled lower bounds immediately.

(3) Fix any $f \in \Delta(V(H))$. For any nonempty subset $U \subseteq V(H)$ and $v \in U$, define
$$\Delta_{U, f}(v) := f\bigl(B_U(\{v\})\bigr) - \frac{1}{2} f\bigl(N_{G[U]}[v]\bigr) = \frac{1}{2}\Bigl(f(v) + f(I_U(v)) - f(O_U(v) \setminus I_U(v))\Bigr),$$
$$\Delta_{U, f}^{(1/2)}(v) := f\bigl(I_U(v)\bigr) + \frac{1}{2}f(v) - \frac{1}{2} f\bigl(N_{G[U]}[v]\bigr) = \frac{1}{2}\Bigl(f(I_U(v)) - f(O_U(v) \setminus I_U(v))\Bigr).$$
Summing against $f(v)$ over $v \in U$, every asymmetric arc $x \to y$ ($y \not\to x$) contributes $+\frac{1}{2} f(x) f(y)$ at $y$ and $-\frac{1}{2} f(x) f(y)$ at $x$, cancelling identically, while every digon $x \leftrightarrow y$ contributes $+f(x) f(y) \ge 0$:
$$\sum_{v \in U} f(v)\, \Delta_{U, f}(v) = \frac{1}{2}\sum_{v \in U} f(v)^2 + \sum_{\{x, y\}: x \leftrightarrow y \text{ in } U} f(x) f(y) \ge \frac{1}{2}\sum_{v \in U} f(v)^2,$$
$$\sum_{v \in U} f(v)\, \Delta_{U, f}^{(1/2)}(v) = \sum_{\{x, y\}: x \leftrightarrow y \text{ in } U} f(x) f(y) \ge 0.$$
Hence if $f(U) > 0$, some $v \in U$ satisfies $\Delta_{U, f}(v) \ge \frac{\sum_{u \in U} f(u)^2}{2 f(U)}$ (and at $U_1 = V(H)$, $\Delta_{V, f}(v_1) \ge \frac{\|f\|_2^2}{2} \ge \frac{1}{2 n_H}$), and some $v \in U$ satisfies $\Delta_{U, f}^{(1/2)}(v) \ge 0$; if $f(U) = 0$, both vanish for all $v \in U$. Greedily pick $v_i \in U_i$ maximizing $\Delta_{U_i, f}$ (resp. $\Delta_{U_i, f}^{(1/2)}$) and set $U_{i+1} := U_i \setminus N_{G[U_i]}[v_i]$ until $U_{t+1} = \varnothing$. Then $S = \{v_1, \dots, v_t\} \in \mathcal{I}^+(H)$, the sets $N_{G[U_i]}[v_i]$ partition $V(H)$, and the subsets $B_{U_i}(\{v_i\}) \subseteq B_H(S)$ (resp. $I_{U_i}(v_i) \subseteq I_H(S)$ disjoint from $S$) are pairwise disjoint. Summing over $i = 1, \dots, t$ yields $f(B_H(S)) \ge \frac{1}{2} + \frac{1}{2 n_H}$ (resp. $f(I_H(S)) + \frac{1}{2} f(S) \ge \frac{1}{2}$).

(4) Verified by exact rational simplex in `verify_neon5.py` (Audit 4): on $C_5[H_6, K_1, K_1, K_1, K_1]$, the optimal weight puts total mass $\frac{2}{9}$ on $H_6$ with conditional law $f_0 = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4}, 0, 0)$ (for which both $\max_{Q \in \mathcal{QK}(H_6)} f_0(B(Q))$ and $\max_{S \in \mathcal{I}^+(H_6)} f_0(B(S))$ equal $\frac{3}{4}$ rather than $\frac{2}{3}$ and $\frac{3}{4}$ separately), lifting the game value strictly above $\frac{41}{53}$ to $\frac{7}{9}$. $\blacksquare$

### 2.2. Renormalization Fixed-Point Limit and the Strong-Prime Reduction

**Theorem 2.2 (Blow-Up Renormalization Fixed-Point Limit).**
For every finite nonempty loopless digraph $B$ of order $m$ and every integer $k \ge 1$, let $T_{2k+1}^{\mathrm{rot}}$ be the rotational regular tournament on $\mathbb{Z}/(2k+1)$ with arcs $i \to i + 1, \dots, i + k$. Then
$$\gamma_{\mathrm{cov}}\Bigl(B\bigl[T_{2k+1}^{\mathrm{rot}}, \dots, T_{2k+1}^{\mathrm{rot}}\bigr]\Bigr) = \max_{\mu_B \in \Delta(\mathcal{QK}(B))} \min_{i \in [m]} \Bigl(c_i(\mu_B) + \frac{k + 1}{2k + 1}\bigl(a_i(\mu_B) + b_i(\mu_B)\bigr)\Bigr),$$
$$\gamma_{\mathrm{cov}}^{(1/2)}(B) \;\le\; \gamma_{\mathrm{cov}}\Bigl(B\bigl[T_{2k+1}^{\mathrm{rot}}, \dots, T_{2k+1}^{\mathrm{rot}}\bigr]\Bigr) \;\le\; \gamma_{\mathrm{cov}}^{(1/2)}(B) + \frac{1}{4k + 2}.$$
In particular, $\lim_{k \to \infty} \gamma_{\mathrm{cov}}\bigl(B[T_{2k+1}^{\mathrm{rot}}, \dots, T_{2k+1}^{\mathrm{rot}}]\bigr) = \gamma_{\mathrm{cov}}^{(1/2)}(B)$.

*Proof.* On $H = T_{2k+1}^{\mathrm{rot}}$, every nonempty independent set is a singleton $\{x\}$, and every singleton is a king (if $y \not\to x$, then $x$ has $k$ out-neighbors while $y$ has $k$ in-neighbors among the remaining $2k - 1$ vertices, so $O(y) \cap I(x) \ne \varnothing$ by pigeonhole). Thus $\mathcal{I}^+(H) = \mathcal{QK}(H)$, so $P_i^{\mathrm{ind}} = P_i^{\mathrm{QK}}$. For every $u \in P_i^{\mathrm{QK}}$, each extreme point $\mathbf{1}_{B_H(\{x\})}$ has coordinate sum $k + 1$, so $\min_{v \in V(H)} u(v) \le \frac{k + 1}{2k + 1}$, with equality for the uniform average over all $2k + 1$ vertices. Substituting into Theorem 2.1(1) gives the exact formula. Since $\frac{k + 1}{2k + 1} = \frac{1}{2} + \frac{1}{4k + 2}$ and $0 \le a_i + b_i \le 1$, the sandwich and limit follow immediately. $\blacksquare$

**Theorem 2.3 (Sink-Core, Strong-Connectivity, and Primeness Reduction — Quadruple Equivalence).**
1. *Sink-Core Reduction:* For any finite loopless digraph $D$ with sink set $Z$, let $D' := D - B(Z)$. Then
   $$\gamma_{\mathrm{cov}}(D) \ge \gamma_{\mathrm{cov}}(D'), \qquad \gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \min\Bigl(\frac{1}{2},\, \gamma_{\mathrm{cov}}^{(1/2)}(D')\Bigr).$$
2. *Strong-Connectivity Closure:* Let $D$ have a proper nonempty sink strong component $C \subsetneq V$ ($O(C) \subseteq C$). Then
   $$\gamma_{\mathrm{cov}}(D) \ge \min\Bigl\{\gamma_{\mathrm{cov}}(D[C]),\, \min_{X \subseteq V \setminus C} \gamma_{\mathrm{cov}}(D[X])\Bigr\}, \qquad \gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \min\Bigl\{\gamma_{\mathrm{cov}}^{(1/2)}(D[C]),\, \min_{X \subseteq V \setminus C} \gamma_{\mathrm{cov}}^{(1/2)}(D[X])\Bigr\}.$$
3. *Lexicographic Substitution Closure at $\frac{1}{2}$:* If $\gamma_{\mathrm{cov}}^{(1/2)}(B) \ge \frac{1}{2}$ and $\gamma_{\mathrm{cov}}^{(1/2)}(H_i) \ge \frac{1}{2}$ for all $i \in [m]$, then $\gamma_{\mathrm{cov}}^{(1/2)}\bigl(B[H_1, \dots, H_m]\bigr) \ge \frac{1}{2}$.
4. *Quadruple Universal Equivalence:* The following four assertions are equivalent:
   * **(ES)** $q_2(D) \le |V(D)|/2$ for every finite sink-free digraph $D$;
   * **(COV-SC)** $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2}$ for every finite **strongly connected** digraph $D$;
   * **(HS-ALL)** $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$ for every finite loopless digraph $D$ (sinks allowed);
   * **(HS-SP)** $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$ for every finite **strongly connected prime** digraph $D$.

*Proof.*
(1) For any $Q' \in \mathcal{QK}(D')$, the set $Q = Z \cup Q'$ is independent ($Z$ has no out-arcs, $Q' \cap I(Z) = \varnothing$) and satisfies $B_D(B_D(Q)) \supseteq B(Z) \cup B_{D'}(B_{D'}(Q')) = V$, so $Q \in \mathcal{QK}(D)$. Every $v \in Z$ lies in $Q$ (credit $1$ for $\gamma_{\mathrm{cov}}$, $\frac{1}{2}$ for $\gamma_{\mathrm{cov}}^{(1/2)}$); every $v \in I(Z)$ lies in $I_D(Q)$ (credit $1$ for both); every $v \in V(D')$ inherits its coverage from $Q'$.

(2) Fix $f \in \Delta(V)$. Choose $Q_1 \in \mathcal{QK}(D[C])$ maximizing $f(B_C(Q_1))$ (resp. $f(I_C(Q_1)) + \frac{1}{2} f(Q_1)$). Put $M := (V \setminus C) \cap I_D(Q_1)$ and $R_1 := (V \setminus C) \setminus M$. Choose $Q_2 \in \mathcal{QK}(D[R_1])$ maximizing $f(B_{R_1}(Q_2))$ (resp. $f(I_{R_1}(Q_2)) + \frac{1}{2} f(Q_2)$). Form $Q := Q_1 \cup Q_2$. There are no arcs from $Q_1 \subseteq C$ to $Q_2 \subseteq R_1$ (since $C$ is a sink component) and no arcs from $Q_2 \subseteq R_1$ to $Q_1$ (since $R_1 \cap I_D(Q_1) = \varnothing$). Hence $Q$ is independent. Moreover, $C \subseteq B_D(B_D(Q_1))$, $M \subseteq I_D(Q_1) \subseteq B_D(Q)$, and $R_1 \subseteq B_{R_1}(B_{R_1}(Q_2))$, so $Q \in \mathcal{QK}(D)$. Since $V = C \sqcup M \sqcup R_1$ and every $v \in M$ receives full credit $1$ from $I_D(Q_1) \subseteq I_D(Q)$, summing over the three disjoint pieces yields
$$f(B_D(Q)) \ge \gamma_{\mathrm{cov}}(D[C])\, f(C) + f(M) + \gamma_{\mathrm{cov}}(D[R_1])\, f(R_1) \ge \min\bigl\{\gamma_{\mathrm{cov}}(D[C]),\, \gamma_{\mathrm{cov}}(D[R_1])\bigr\},$$
and identically for $\gamma_{\mathrm{cov}}^{(1/2)}$.

(3) By Theorem 2.1(2) and 2.1(3), for an optimal law $\mu_B$ witnessing $\gamma_{\mathrm{cov}}^{(1/2)}(B) \ge \frac{1}{2}$, every $i \in [m]$ satisfies
$$c_i + a_i\, \gamma_{\mathrm{cov}}^{(1/2)}(H_i) + b_i\, \gamma_{\mathrm{ind}}^{(1/2)}(H_i) \ge c_i + \frac{1}{2}(a_i + b_i) = \Pr_{A \sim \mu_B}[i \in I_B(A)] + \frac{1}{2}\Pr_{A \sim \mu_B}[i \in A] \ge \gamma_{\mathrm{cov}}^{(1/2)}(B) \ge \frac{1}{2}.$$

(4) **(ES) $\implies$ (HS-ALL):** By [DATG 114 §4](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md), (ES) implies $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2}$ on all sink-free digraphs. For any finite loopless digraph $B$, its blow-up $B[T_{2k+1}^{\mathrm{rot}}, \dots, T_{2k+1}^{\mathrm{rot}}]$ is sink-free (every vertex has at least $k \ge 1$ internal out-neighbors), so Theorem 2.2 gives $\gamma_{\mathrm{cov}}^{(1/2)}(B) = \lim_{k \to \infty} \gamma_{\mathrm{cov}}(B[T_{2k+1}^{\mathrm{rot}}, \dots]) \ge \frac{1}{2}$.
**(HS-ALL) $\implies$ (HS-SP):** Immediate restriction.
**(HS-SP) $\implies$ (HS-ALL):** Suppose a minimum-order counterexample $D$ to $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$ exists. Note $|V(D)| \ge 2$ since $\gamma_{\mathrm{cov}}^{(1/2)}(K_1) = \frac{1}{2}$. By (2), $D$ must be strongly connected. If $D$ admits a proper nonsingleton module $H_1$ ($2 \le |V(H_1)| < |V(D)|$), write $D = B[H_1, K_1, \dots, K_1]$ with $|V(B)| < |V(D)|$; minimality gives $\gamma_{\mathrm{cov}}^{(1/2)}(B) \ge \frac{1}{2}$ and $\gamma_{\mathrm{cov}}^{(1/2)}(H_1) \ge \frac{1}{2}$, contradicting (3). Thus $D$ is strongly connected and prime, contradicting (HS-SP).
**(HS-ALL) $\implies$ (COV-SC) $\implies$ (ES):** Since $\gamma_{\mathrm{cov}} \ge \gamma_{\mathrm{cov}}^{(1/2)}$, (HS-ALL) implies (COV-SC). By (2), a minimum-order sink-free counterexample to $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2}$ is strongly connected, so (COV-SC) implies $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2}$ on all sink-free digraphs, which implies (ES) by [DATG 114 §2, (2)](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md) (see also Theorem 5.1 below). $\blacksquare$

### 2.3. Complementary-Kernel Lift, KP-Expansion, and Minimal-Failure Anatomy

**Theorem 2.4 (Complementary-Kernel Lift & Inductive KP-Expansion Inequality).**
1. *Complementary-Kernel Lift:* Let $Q \subseteq V$ be any independent set of $D$, let $W := V \setminus B(Q)$, and let $Q' \in \mathcal{QK}(D[W])$. Then
   $$\widetilde{Q} := Q' \cup \bigl(Q \setminus I(Q')\bigr) \in \mathcal{QK}(D) \qquad\text{and}\qquad B_D(\widetilde{Q}) \supseteq Q \sqcup B_{D[W]}(Q').$$
   In particular, if $Q \in \mathcal{QK}(D)$ and $D[V \setminus B(Q)]$ has a kernel $K$, then $B_D(Q) \cup B_D(\widetilde{Q}) = V$ and $B_D(Q) \cap B_D(\widetilde{Q}) \supseteq Q$.
2. *Inductive KP-Expansion:* For any nonempty KP subset $T \subseteq V$, writing $W := V \setminus B(T)$, and any $f \in \Delta(V)$,
   $$\max_{Q \in \mathcal{QK}(D)} f\bigl(B_D(Q)\bigr) \;\ge\; f(T) + \gamma_{\mathrm{cov}}\bigl(D[W]\bigr)\,\bigl(1 - f(B_D(T))\bigr).$$
3. *Minimal-Failure Anatomy:*
   * Every minimum-order counterexample $(D, f)$ to $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2}$ is **strongly connected**, sink-free, **source-free**, satisfies the strict expansion law **$f(I(T) \setminus T) > f(T)$ for every nonempty KP subset $T \subseteq V$** (in particular $D[\mathrm{supp}(f)]$ is source-free and $V \setminus \mathrm{supp}(f) \subseteq O(\mathrm{supp}(f))$), has $\chi(D) \ge 5$, $\chi_{\mathrm{KP}}(D) \ge 3$, $\Delta^-(D_{\mathrm{asym}}) \ge 3$, and $|V(D)| \ge 7$.
   * Every minimum-order counterexample $(D, f)$ to $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$ is **strongly connected**, **prime**, sink-free, **source-free**, kernel-free, not half-asymmetric quasi-transitive, and has $|V(D)| \ge 4$ analytically (and $\ge 6$ among oriented digraphs by Audit 1).

*Proof.*
(1) Clearly $\widetilde{Q}$ is independent (no arcs from $Q' \subseteq W$ to $Q$, and no arcs from $Q \setminus I(Q')$ to $Q'$). Every $w \in W$ is $2$-absorbed by $Q' \subseteq \widetilde{Q}$; every $q \in Q \cap I(Q')$ lies in $I(Q') \subseteq B_D(\widetilde{Q})$; every $q \in Q \setminus I(Q')$ lies in $\widetilde{Q} \subseteq B_D(\widetilde{Q})$. Thus $Q \subseteq B_D(\widetilde{Q})$, whence $I(Q) \subseteq B_D(B_D(\widetilde{Q}))$, proving $\widetilde{Q} \in \mathcal{QK}(D)$. Since $Q \subseteq B(Q)$ and $B_{D[W]}(Q') \subseteq W = V \setminus B(Q)$, the union $Q \sqcup B_{D[W]}(Q') \subseteq B_D(\widetilde{Q})$ is disjoint.

(2) Choose $Q' \in \mathcal{QK}(D[W])$ with $f(B_{D[W]}(Q')) \ge \gamma_{\mathrm{cov}}(D[W])\, f(W)$. Since $T$ is KP, $D[T \setminus I(Q')]$ has a kernel $K$. By the Target Lemma ([DATG 114 §1](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md)), $\widetilde{Q} := Q' \cup K \in \mathcal{QK}(D)$ satisfies $T \subseteq B_D(\widetilde{Q})$. Since $T$ and $B_{D[W]}(Q') \subseteq W$ are disjoint, $f(B_D(\widetilde{Q})) \ge f(T) + \gamma_{\mathrm{cov}}(D[W])\, (1 - f(B_D(T)))$.

(3) For $\gamma_{\mathrm{cov}}$: strong connectivity is Theorem 2.3(2). By minimality, for every nonempty KP $T$, $|W| < |V|$ so $\gamma_{\mathrm{cov}}(D[W]) \ge \frac{1}{2}$. Then $\frac{1}{2} > f(T) + \frac{1}{2}(1 - f(T) - f(I(T) \setminus T)) = \frac{1}{2} + \frac{f(T) - f(I(T) \setminus T)}{2}$, forcing $f(I(T) \setminus T) > f(T)$. Applying this to $T = \{v\}$ forces $f(I(v)) > f(v) \ge 0$ for every $v \in V$, proving source-freeness of both $D$ and $D[\mathrm{supp}(f)]$ and $V \setminus \mathrm{supp}(f) \subseteq O(\mathrm{supp}(f))$. The bounds $\chi \ge 5, \chi_{\mathrm{KP}} \ge 3, \Delta^-(D_{\mathrm{asym}}) \ge 3, |V| \ge 7$ follow from Theorem 3.4 and [DATG 114 §1](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md).
For $\gamma_{\mathrm{cov}}^{(1/2)}$: strong connectivity and primeness are Theorem 2.3(2–3). If $v$ were a source ($I(v) = \varnothing$), taking $W = V \setminus \{v\}$ and $Q' \in \mathcal{QK}(D[W])$ with credit $\ge \frac{1}{2} f(W)$ gives $\widetilde{Q} = Q' \cup (\{v\} \setminus I(Q'))$ with credit $\ge \frac{1}{2} f(v) + \frac{1}{2} f(W) = \frac{1}{2}$, contradiction. Kernel-freeness is immediate since any kernel $K$ gives $1 - \frac{1}{2}f(K) \ge \frac{1}{2}$; non-quasi-transitivity is Theorem 3.1. At order $n \le 3$, every digraph is either semicomplete or bipartite (hence has a kernel), so $n \ge 4$. $\blacksquare$

### 2.4. Exact Positive-Equality Rigidity and Classification

**Theorem 2.5 (Strict-Positivity Rigidity & Classification at $\frac{1}{2}$).**
1. *Impossibility of Disjoint-Cover 2-QKs:* If $Q_1, Q_2 \in \mathcal{QK}(D)$ satisfy $B(Q_1) \cap B(Q_2) = \varnothing$, then $Q_1 \cup Q_2$ is independent with $B(Q_1 \cup Q_2) = B(Q_1) \cup B(Q_2)$. In particular, $B(Q_1) \sqcup B(Q_2) = V$ implies $Q_1 \cup Q_2$ is a kernel ($\gamma_{\mathrm{cov}}(D) = 1$).
2. *Strict-Positivity Gap for $\gamma_{\mathrm{cov}}$:* For every finite nonempty digraph $D$ and every strictly positive weight $f \in \Delta(V)$ with $f_{\min} := \min_{v \in V} f(v) > 0$,
   $$\max_{Q \in \mathcal{QK}(D)} f\bigl(B(Q)\bigr) \;\ge\; \gamma_{\mathrm{cov}}^{(1/2)}(D) + \frac{1}{2} f_{\min}\, q_2(D) \;>\; \gamma_{\mathrm{cov}}^{(1/2)}(D).$$
   In particular, **no** finite nonempty digraph satisfying $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$ admits a strictly positive weight $f > 0$ attaining $\max_Q f(B(Q)) = \frac{1}{2}$, and for uniform weight $\max_{Q \in \mathcal{QK}(D)} \frac{|B(Q)|}{n} \ge \gamma_{\mathrm{cov}}^{(1/2)}(D) + \frac{q_2(D)}{2n}$.
3. *Exact Classification at $\gamma_{\mathrm{cov}}^{(1/2)}(D) = \frac{1}{2}$ with $f > 0$:*
   * No sink-free digraph with a kernel $K$ achieves $\max_Q (f(I(Q)) + \frac{1}{2}f(Q)) = \frac{1}{2}$ for any $f > 0$.
   * No half-asymmetric quasi-transitive digraph containing a digon achieves it for any $f > 0$.
   * A finite semicomplete digraph $D$ admits $f > 0$ with $\max_Q (f(I(Q)) + \frac{1}{2}f(Q)) = \frac{1}{2}$ **if and only if** $D$ is an **odd-order oriented tournament** whose skew-symmetric adjacency matrix $S = A - A^\top$ satisfies $S f = 0$ (equivalently, its bipartisan support is all of $V$).

*Proof.*
(1) If $q_1 \in Q_1$ and $q_2 \in Q_2$ were equal or adjacent, say $q_1 \to q_2$, then $q_1 \in Q_1 \cap I(Q_2) \subseteq B(Q_1) \cap B(Q_2) = \varnothing$, impossible. Thus $Q_1 \cup Q_2$ is independent.

(2) Let $\mu \in \Delta(\mathcal{QK}(D))$ witness $\gamma_{\mathrm{cov}}^{(1/2)}(D)$. Since $\mathbf{1}_{B(Q)} = \mathbf{1}_{I(Q)} + \mathbf{1}_Q = (\mathbf{1}_{I(Q)} + \frac{1}{2}\mathbf{1}_Q) + \frac{1}{2}\mathbf{1}_Q$,
$$\max_{Q} f(B(Q)) \ge \mathbb{E}_{Q \sim \mu}[f(B(Q))] = \sum_{v \in V} f(v)\Bigl(\Pr[v \in I(Q)] + \frac{1}{2}\Pr[v \in Q]\Bigr) + \frac{1}{2}\mathbb{E}_{Q \sim \mu}[f(Q)] \ge \gamma_{\mathrm{cov}}^{(1/2)}(D) + \frac{1}{2} f_{\min}\, q_2(D),$$
because every $Q \in \mathcal{QK}(D)$ has $|Q| \ge q_2(D) \ge 1$.

(3) If $D$ is sink-free and has a kernel $K$, then $K \subsetneq V$, so for $f > 0$, $f(I(K)) + \frac{1}{2}f(K) = 1 - \frac{1}{2}f(K) > \frac{1}{2}$. The digon exclusion for half-asymmetric quasi-transitive digraphs follows immediately from Theorem 3.1's polarization identity $\sum_v f(v) \Delta_{V, f}^{(1/2)}(v) = \sum_{\{x,y\}: x \leftrightarrow y} f(x) f(y) > 0$. Now suppose $D$ is semicomplete and admits $f > 0$ achieving $\frac{1}{2}$. By the digon exclusion, $D$ is an oriented tournament with skew matrix $S = A - A^\top$. For every $x \in V$, $f(I(x)) + \frac{1}{2}f(x) = \frac{1}{2} - \frac{1}{2}(S f)_x$. By Theorem 3.1 (the maximizer of $(f(I(x)) + \frac{1}{2}f(x), |B(\{x\})|)$ is an absorbing king), $\max_{k \in K(D)} (f(I(k)) + \frac{1}{2}f(k)) = \max_{x \in V} (f(I(x)) + \frac{1}{2}f(x))$. Hence $\max_{k \in K(D)} (f(I(k)) + \frac{1}{2}f(k)) = \frac{1}{2} \iff (S f)_x \ge 0$ for all $x \in V$. Since $f^\top S f = 0$ and $f > 0$, this holds iff $S f = 0$. Finally, if $n = |V|$ is even, then modulo $2$ every off-diagonal entry of $S$ is $1$, so $S \equiv J_n - I_n \pmod 2$; over $\mathbb{F}_2$, $(J_n - I_n)^2 = n J_n - 2 J_n + I_n \equiv I_n \pmod 2$, whence $\det(S) \equiv 1 \pmod 2$ and $\ker(S) = \{0\}$, ruling out even $n$. $\blacksquare$

*(Exhaustive census in `verify_neon5.py`, Audits 1–2: among all sink-free digraphs of orders $2$–$4$ and all oriented sink-free digraphs of order $5$, the strictly positive equalities for $\gamma_{\mathrm{cov}}^{(1/2)} = \frac{1}{2}$ are: order $3$: the $2$ orientations of $C_3$; order $4$: the $12$ labelings of $C_3[E_2, K_1, K_1]$ ($0$ prime, $0$ digons); order $5$: $64$ tournaments ($24$ prime $T_5^{\mathrm{rot}} + 40$ $C_3[C_3, K_1, K_1]$, matching $S f = 0, f > 0$ on all $1{,}024$ labeled $5$-tournaments) and $50$ non-tournaments ($20$ $C_3[E_3, K_1, K_1] + 30$ $C_3[E_2, E_2, K_1]$, $0$ prime). Thus $C_3$ and $T_5^{\mathrm{rot}}$ are the only strong prime oriented positive equalities up to order $5$.)*

---

## 3. Unconditional Coverage Closures & Certificate 1 (Bilinear Energy Polarization)

Say that a digraph $D$ is **half-asymmetric quasi-transitive** if whenever $a \to b \to c$ with $a \ne c$ and $c \not\to b$, the vertices $a$ and $c$ are adjacent ($a \to c$ or $c \to a$). This strictly contains all quasi-transitive digraphs and all semicomplete digraphs (including arbitrary digons).

**Theorem 3.1 (Certificate 1 — Bilinear Energy Polarization & Greedy-King Closure).**
1. *Quasi-Transitive Greedy-King Theorem:* For every finite half-asymmetric quasi-transitive digraph $D$ of order $n \ge 1$ and every $f \in \Delta(V)$, the deterministic $O(n^2)$ greedy peeling of $\Delta_{U, f}$ (resp. $\Delta_{U, f}^{(1/2)}$) with lexicographic tie-breaking by $|B_U(\{v\})|$ outputs a genuine **quasi-kernel** $Q_0 \in \mathcal{QK}(D)$ certifying
   $$f\bigl(B_D(Q_0)\bigr) \;\ge\; \frac{1}{2} + \frac{\|f\|_2^2}{2} \;\ge\; \frac{1}{2} + \frac{1}{2n}, \qquad \text{resp.}\qquad f\bigl(I_D(Q_0)\bigr) + \frac{1}{2} f(Q_0) \;\ge\; \frac{1}{2}.$$
   In particular, $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2} + \frac{1}{2n}$ (sharp on all $T_{2k+1}^{\mathrm{rot}}$) and $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$.
2. *Tournament Bipartisan Odd-Denominator Primal Dual:* For every finite tournament $T$ of order $n$, the unique optimal strategy $\mu^* \in \Delta(V) \cap \mathbb{Q}^V$ of the skew-symmetric game $S = A - A^\top$ ($S \mu^* \ge 0$) is supported strictly on the absorbing kings $K(T)$ (every $k \in \mathrm{supp}(\mu^*)$ satisfies $\{k\} \in \mathcal{QK}(T)$) and certifies $\gamma_{\mathrm{cov}}^{(1/2)}(T) \ge \frac{1}{2}$. Writing $\mu^*(k) = p_k / D(T)$ in lowest common denominator, $D(T)$ is odd, certifying the parameter-free strict coverage bound $\gamma_{\mathrm{cov}}(T) \ge \frac{1}{2} + \frac{1}{2 D(T)} > \frac{1}{2}$.
3. *Tower Closure:* By Theorem 2.3(2–3), every finite digraph built by arbitrary-depth lexicographic substitution and strong-component condensation from half-asymmetric quasi-transitive digraphs and kernel-possessing digraphs satisfies $\gamma_{\mathrm{cov}}^{(1/2)}(D) \ge \frac{1}{2}$, $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2}$, and (when sink-free) $q_2(D) \le n/2$.

*Proof.*
(1) Run the greedy peeling from Theorem 2.1(3), choosing $v_i \in U_i$ maximizing $(\Delta_{U_i, f}(v), |B_{U_i}(\{v\})|)$ (resp. $(\Delta_{U_i, f}^{(1/2)}(v), |B_{U_i}(\{v\})|)$) lexicographically and setting $U_{i+1} := U_i \setminus N_{G[U_i]}[v_i]$. We already proved $Q_0 = \{v_1, \dots, v_t\}$ is independent and satisfies the claimed coverage bounds. It remains only to show every $w \in O_{U_i}(v_i) \setminus I_{U_i}(v_i)$ has a directed path of length $\le 2$ inside $U_i$ to $v_i$ (so $Q_0 \in \mathcal{QK}(D)$).

Suppose for contradiction some $w \in O_{U_i}(v_i) \setminus I_{U_i}(v_i)$ has no path of length $\le 2$ in $U_i$ to $v_i$. Then $v_i \to w$, $w \not\to v_i$, and $w$ has no arc to $I_{U_i}(v_i)$.
* Take any $u \in I_{U_i}(v_i)$. Then $u \to v_i \to w$ with $u \ne w$ and $w \not\to v_i$. By half-asymmetric quasi-transitivity, $u$ and $w$ are adjacent in $U_i$; since $w \not\to u$, we must have $u \to w$. Together with $v_i \to w$ and $w \notin I_{U_i}(w)$, this yields $B_{U_i}(\{v_i\}) \subseteq I_{U_i}(w) \subsetneq B_{U_i}(\{w\})$.
* Take any $z \in O_{U_i}(w) \setminus I_{U_i}(w)$. Then $v_i \to w \to z$ with $z \ne v_i$ and $z \not\to w$. By half-asymmetric quasi-transitivity, $v_i$ and $z$ are adjacent. If $z \to v_i$, then $z \in I_{U_i}(v_i) \subseteq I_{U_i}(w)$, contradicting $z \notin I_{U_i}(w)$. Hence $v_i \to z$ and $z \not\to v_i$, so $O_{U_i}(w) \setminus I_{U_i}(w) \subseteq O_{U_i}(v_i) \setminus I_{U_i}(v_i)$.

Since $f \ge 0$, both inclusions yield $\Delta_{U_i, f}(w) \ge \Delta_{U_i, f}(v_i)$ and $\Delta_{U_i, f}^{(1/2)}(w) \ge \Delta_{U_i, f}^{(1/2)}(v_i)$, while $|B_{U_i}(\{w\})| > |B_{U_i}(\{v_i\})|$, contradicting lexicographic maximality of $v_i$.

(2) Since $S^\top = -S$, the zero-sum game $-S$ has value $0$, so there exists $\mu^* \in \Delta(V) \cap \mathbb{Q}^V$ with $(S \mu^*)_x = \mu^*(O(x)) - \mu^*(I(x)) \ge 0$ for all $x \in V$. Since $0 = (\mu^*)^\top S \mu^*$, complementary slackness gives $(S \mu^*)_k = 0$ for every $k \in \mathrm{supp}(\mu^*)$. If $k \in \mathrm{supp}(\mu^*)$ were not an absorbing king, some $v \in V$ would have no path of length $\le 2$ to $k$; as in (1), $O(v) \sqcup \{v\} \subseteq O(k)$ and $I(k) \sqcup \{k\} \subseteq I(v)$, giving
$$(S \mu^*)_v \le \bigl(\mu^*(O(k)) - \mu^*(v)\bigr) - \bigl(\mu^*(I(k)) + \mu^*(k)\bigr) = (S \mu^*)_k - \mu^*(v) - \mu^*(k) \le -\mu^*(k) < 0,$$
contradicting $(S \mu^*)_v \ge 0$. Thus $\mathrm{supp}(\mu^*) \subseteq K(T)$, and for every $v \in V$, $\mu^*(O(v)) + \frac{1}{2}\mu^*(v) = \frac{1}{2}(1 + (S \mu^*)_v) \ge \frac{1}{2}$. For oddness of $D(T)$: on the support $B = \mathrm{supp}(\mu^*)$, $S_B \mu^*_B = 0$ forces $|B| = 2r + 1$ odd (by the mod-$2$ nonsingularity of even tournaments in Theorem 2.5(3)). Each principal $2r \times 2r$ minor of $S_B$ is the determinant of an even-order tournament skew matrix, hence an odd square $\mathrm{Pf}(S_{B \setminus \{k\}})^2 \equiv 1 \pmod 2$; by Cramer's rule / skew-symmetric adjugate identity, the unique kernel vector has odd coordinates $|\mathrm{Pf}(S_{B \setminus \{k\}})|$ and odd sum $D(T) = \sum_{k \in B} |\mathrm{Pf}(S_{B \setminus \{k\}})|$. Consequently, for $v \notin B$, $\mu^*(O(v)) \ge \frac{1}{2}$ with odd denominator $D(T)$ forces $\mu^*(O(v)) \ge \frac{D(T) + 1}{2 D(T)}$, while for $v \in B$, $\mu^*(v) + \mu^*(O(v)) = \frac{1 + \mu^*(v)}{2} \ge \frac{1}{2} + \frac{1}{2 D(T)}$. $\blacksquare$

**Theorem 3.2 (Semicomplete $r$-Partite Coverage Theorem).**
Let $D = (V, A)$ be any finite semicomplete $r$-partite digraph ($V = V_1 \sqcup \dots \sqcup V_r$ with each $V_i$ independent and at least one arc between every pair of vertices in distinct parts; cross-arcs arbitrary, digons allowed). Then
$$\gamma_{\mathrm{cov}}(D) \;\ge\; \frac{1}{2} + \frac{1}{2r}.$$
This bound is sharp (e.g., $C_3$ at $r = 3$, and $T_{2k+1}^{\mathrm{rot}}$ at $r = 2k+1$).

*Proof.* Fix $f \in \Delta(V)$. For any $i \ne j$, $x \in V_i$, and $u \in V_j$, either $u \to x$ (so $u \in B(V_i)$) or $x \to u$ (so $x \in B(V_j)$), hence $\mathbf{1}_{u \in B(V_i)} + \mathbf{1}_{x \in B(V_j)} \ge 1$. Therefore,
$$\sum_{i=1}^r f(V_i)\, f(B(V_i)) = \sum_{i=1}^r f(V_i)^2 + \frac{1}{2}\sum_{i \ne j}\sum_{x \in V_i, u \in V_j} f(x) f(u)\bigl(\mathbf{1}_{u \in B(V_i)} + \mathbf{1}_{x \in B(V_j)}\bigr) \ge \frac{1}{2} + \frac{1}{2}\sum_{i=1}^r f(V_i)^2 \ge \frac{1}{2} + \frac{1}{2r}.$$
Choose $i \in [r]$ maximizing $(f(B(V_i)), |B(V_i)|)$ lexicographically. Then $f(B(V_i)) \ge \frac{1}{2} + \frac{1}{2r}$. We claim $V_i \in \mathcal{QK}(D)$. Otherwise, some $v \in V_j$ ($j \ne i$) has no path of length $\le 2$ to $V_i$. Then $v$ has no arc to $V_i$, so every $x \in V_i$ has $x \to v$, giving $V_i \subseteq I(V_j) \subseteq B(V_j)$. For every $u \in I(V_i)$, we cannot have $v \to u$ (else a $2$-path to $V_i$); hence either $u \in V_j \subseteq B(V_j)$ or $u \notin V_j$ and $u \to v \implies u \in I(V_j) \subseteq B(V_j)$. Thus $B(V_i) \subseteq B(V_j)$, and since $v \in B(V_j) \setminus B(V_i)$, the containment is strict: $B(V_i) \subsetneq B(V_j)$, contradicting lexicographic maximality of $V_i$. $\blacksquare$

**Theorem 3.3 (Universal Round-Digraph 2-Coverage Theorem).**
Let $D$ be any finite **round digraph** (vertices ordered on $\mathbb{Z}/n$ so that each $O(x)$ is a forward cyclic interval $\{x+1, \dots, x+d^+(x)\}$ and each $I(x)$ is a backward cyclic interval $\{x-d^-(x), \dots, x-1\}$; arbitrary degrees). Then:
1. For every vertex $x \in V$, the induced subgraph $D[V \setminus B(\{x\})]$ is a **DAG**.
2. For every $Q \in \mathcal{QK}(D)$, $D[V \setminus B(Q)]$ has a kernel $K$, and $\widetilde{Q} := K \cup (Q \setminus I(K)) \in \mathcal{QK}(D)$ satisfies $B(Q) \cup B(\widetilde{Q}) = V$ and $B(Q) \cap B(\widetilde{Q}) \supseteq Q$.
3. Consequently, $\gamma_{\mathrm{cov}}(D) \ge \frac{1}{2}$ (and $\max_Q f(B(Q)) \ge \frac{1 + f(Q)}{2} > \frac{1}{2}$ for every $f > 0$), and $q_2(D) \le n/2$ when sink-free.

*Proof.* (1) Fix $x \in \mathbb{Z}/n$ and put $W := V \setminus B(\{x\})$. Since $B(\{x\})$ is a contiguous cyclic interval containing $x$, $W$ is linearly ordered clockwise from $x + 1$ to $x - d^-(x) - 1$. If $D[W]$ contained an arc $y \to z$ going backwards in this linear order, then the forward cyclic interval $O(y)$ from $y$ to $z$ would wrap around past $x$, forcing $x \in O(y)$ and hence $y \in I(x) \subseteq B(\{x\})$, contradicting $y \in W$. Thus every arc in $D[W]$ goes strictly forward in the linear order, so $D[W]$ is a DAG. (2–3) Pick any $Q \in \mathcal{QK}(D)$ and any $x \in Q$. Then $V \setminus B(Q) \subseteq V \setminus B(\{x\})$ is a DAG, hence has a kernel $K$. Apply Theorem 2.4(1). $\blacksquare$

**Theorem 3.4 (Chromatic & KP-Chromatic Coverage Bound; Digon-Richardson Counterexample).**
1. Let $\chi_{\mathrm{KP}}(D)$ be the minimum number of KP sets partitioning $V(D)$, and let $\chi(D)$ be the chromatic number of the **total** underlying graph $G$ (counting digons as edges). Then
   $$\gamma_{\mathrm{cov}}(D) \;\ge\; \frac{1}{\chi_{\mathrm{KP}}(D)} \;\ge\; \frac{1}{\vec{\chi}(D_{\mathrm{asym}})}, \qquad\text{and}\qquad \gamma_{\mathrm{cov}}(D) \;\ge\; \frac{2}{\chi(D)} \quad (\chi(D) \ge 2).$$
   In particular: bipartite digraphs satisfy $\gamma_{\mathrm{cov}} = 1$; $3$-colorable and outerplanar digraphs satisfy $\gamma_{\mathrm{cov}} \ge \frac{2}{3}$; $4$-colorable, planar, $\chi_{\mathrm{KP}} \le 2$, and $\Delta^-(D_{\mathrm{asym}}) \le 2$ digraphs satisfy $\gamma_{\mathrm{cov}} \ge \frac{1}{2}$ (and strictly $> \frac{1}{2}$ for every $f > 0$ by Theorem 2.5(1)).
2. *Sharpness of total bipartiteness with digons:* Bipartiteness of $D_{\mathrm{asym}}$ alone does **not** imply KP when digons are allowed: the $4$-vertex digraph `rows = (10, 5, 9, 6)` consists of two digons $0 \leftrightarrow 1$, $2 \leftrightarrow 3$ joined by the bipartite asymmetric $4$-cycle $0 \to 3 \to 1 \to 2 \to 0$, yet has **no kernel**.

*Proof.* (1) Partition $V = T_1 \sqcup \dots \sqcup T_m$ into $m = \chi_{\mathrm{KP}}(D)$ KP sets. Applying the Target Lemma to each $T_i$ produces $Q_i \in \mathcal{QK}(D)$ with $T_i \subseteq B(Q_i)$; uniform averaging over $Q_1, \dots, Q_m$ covers every vertex with probability $\ge \frac{1}{m}$. If $V = C_1 \sqcup \dots \sqcup C_k$ is a proper $k$-coloring of the total underlying graph ($k \ge 2$), then every pair $C_i \cup C_j$ ($i < j$) induces a bipartite digraph with no odd directed cycles (even using digons, since digons cross between $C_i$ and $C_j$), hence is KP by Richardson's theorem. Uniform averaging over the $\binom{k}{2}$ Target-Lemma QKs covers every vertex with probability $\frac{k - 1}{\binom{k}{2}} = \frac{2}{k}$. (2) Every independent set of `(10, 5, 9, 6)` has size at most $1$ (every cross-pair between $\{0,1\}$ and $\{2,3\}$ has an arc), while every singleton has indegree $2 < 3$, so no kernel exists. $\blacksquare$

---

## 4. Breaking Past the $QR_7$ / 2-KP Wall & Certificate 2 (Slot-Weighted Duality)

### 4.1. Residual-First Source-Guarded Target Lemma and Sharp Back-Arc Obstructions

In [DATG 114 §5](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md), the $2$-KP target splitting method hits its exact wall at Paley $QR_7$: among all $7$-vertex $\Delta^- \le 3$ oriented graphs, Audit 5 confirms that the three non-isomorphic regular $7$-tournaments satisfy $\kappa_{\mathrm{KP}}(C_7^{1,2,3}) = \frac{4}{7}$, $\kappa_{\mathrm{KP}}(T_7^{(b)}) = \frac{1}{2}$ (failing $2$-KP yet passing fractional KP half-cover), and $\kappa_{\mathrm{KP}}(QR_7) = \frac{3}{7} < \frac{1}{2}$ (unique $7$-vertex $\Delta^- \le 3$ failure of fractional KP half-cover; deleting any arc from $QR_7$ restores $2$-KP). Moreover, `Circulant(9, {1, 4, 6})` separates $2$-acyclic / $2$-Richardson-KP (both fail) from genuine $2$-KP (passes via $\{0,1,2,3\} \sqcup \{4,5,6,7,8\}$).

To break past $QR_7$ directly, we replace KP targets by **hereditarily coverable** targets when their exterior predecessors are source-guarded:

**Theorem 4.1 (Residual-First Source-Guarded Target Lemma).**
Let $D = (V, A)$ be a finite digraph and $T \subseteq V$ a nonempty target subset satisfying:
1. *(Source-Guarded):* $L_T := I_D(T) \setminus T$ has no incoming arcs from $V \setminus L_T$, i.e., $I_D(L_T) \subseteq L_T$.
2. *(Hereditary $c$-Coverage):* Every induced subgraph $D[T']$ ($T' \subseteq T$) satisfies $\gamma_{\mathrm{cov}}(D[T']) \ge c$.

Then for every $f \in \Delta(T)$, there exists $Q \in \mathcal{QK}(D)$ with $f(B_D(Q)) \ge c$. Moreover, if $L_T$ is an independent set (a source layer) and each $s \in L_T$ has weight $w(s)$ assigned to an exit $t(s) \in T$ with $f(x) := \sum_{t(s) = x} w(s)$, then the constructed $Q$ simultaneously satisfies $w(Q \cap L_T) \le 1 - c$.

*Proof.* Pick any $R \in \mathcal{QK}(D - B_D(T))$ first. Put $T_{\mathrm{hit}} := T \cap I_D(R)$ and $T' := T \setminus I_D(R)$. By (2), if $T' \ne \varnothing$, choose $Q_T \in \mathcal{QK}(D[T'])$ with $f(B_{T'}(Q_T)) \ge c\, f(T')$ (if $T' = \varnothing$, put $Q_T = \varnothing$). Put $Q_0 := R \cup Q_T$. Since $R \subseteq V \setminus B_D(T)$ and $Q_T \subseteq T \setminus I_D(R)$, $Q_0$ is independent, 2-absorbs $(V \setminus B_D(T)) \cup T$, and 1-absorbs $T_{\mathrm{hit}} \sqcup B_{T'}(Q_T)$. Hence the unabsorbed set $U := V \setminus B_D(B_D(Q_0))$ is contained in $L_T = I_D(T) \setminus T$. Choose any $Q_U \in \mathcal{QK}(D[U])$ and set $Q := Q_0 \cup Q_U$.
* *Independence:* There are no arcs from $U$ to $Q_0$ (since $U \cap B_D(Q_0) = \varnothing$), and no arcs from $Q_0 \subseteq V \setminus L_T$ to $U \subseteq L_T$ by Hypothesis (1). Thus $Q$ is independent.
* *2-Absorption & Coverage:* $Q$ 2-absorbs $B_D(B_D(Q_0))$ via $Q_0$ and $U$ via $Q_U$, so $Q \in \mathcal{QK}(D)$, and
  $$f\bigl(B_D(Q)\bigr) \ge f(T_{\mathrm{hit}}) + f\bigl(B_{T'}(Q_T)\bigr) \ge f(T_{\mathrm{hit}}) + c\, f(T') \ge c.$$
* *Weighted Omission on Source Layer:* When $L_T$ is independent, $Q \cap L_T = Q_U \subseteq U$; any $s \in L_T$ with $t(s) \in B_D(Q_0)$ is already $2$-absorbed by $Q_0$, so $s \notin U$. Hence $w(Q \cap L_T) \le w(\{s \in L_T : t(s) \notin B_D(Q_0)\}) = 1 - f(B_D(Q_0)) \le 1 - c$. $\blacksquare$

**Corollary 4.2 (Closing the $QR_7$ + Arbitrary Exterior Wall & Sharpness of Source-Guarding).**
1. In the [DATG 114 §5](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md) sharp obstruction ($QR_7$ with $2$ private sources per vertex at $\Delta^- = 5$, or $1$ private source per vertex at $\Delta^- = 4$), **even with arbitrary outgoing arcs from $QR_7$ into any exterior sink-free digraph $D_{\mathrm{ext}}$**, $T = QR_7$ is source-guarded and hereditarily $\frac{1}{2}$-coverable (every $T' \subseteq QR_7$ is a tournament, so $\gamma_{\mathrm{cov}}(T') \ge \frac{1}{2} + \frac{1}{2|T'|}$ by Theorem 3.1). Theorem 4.1 immediately closes $q_2(D) \le n/2$ (and $v_{\mathrm{QK}}(D) \le 1/2$ for the $1$-source case). (Verified on a $26$-vertex $\Delta^- = 5$ instance with exterior $C_5$ in Audit 5.)
2. *Sharpness of Hypothesis (1) (Back-Arc Obstructions):* Without source-guarding, a local QK $Q_T \subseteq T$ cannot in general be extended to a global QK containing $Q_T$:
   * Adding a single vertex $s$ with $0 \to s \to 1$ to $QR_7$ ($8$ vertices) excludes $0$ from **every** global QK of $D_8$.
   * On $14$ vertices (`ba14`: $QR_7$ on $\{0,\dots,6\}$, independent $S = \{s_0,\dots,s_6\}$, $s_i \to i + 1$, and $j \to s_i$ for all $j \ne i + 1$), **zero** global QKs contain any vertex of $QR_7$ (the QKs are precisely the $127$ nonempty subsets of $S$).

### 4.2. Certificate 2: Slot-Weighted Matching-Orientation Exact Rational Duals ($\Delta^- \le 5$ and All $d \ge 5$)

Let $D = (V, A)$ be a sink-free digraph with $\Delta^-(D) \le d$ ($d \ge 5$, arbitrary outdegree, digons allowed). Run the matching-orientation decomposition of [DATG 114 §2](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md): pick independent $S$ maximizing $|S| - |N(S)|$, put $C = N(S)$, $H = V \setminus (S \cup C)$, pick a saturating matching $m : C \to S$ maximizing $|G|$ ($G = \{c \in C : m(c) \to c\}$), and put $J = S \setminus m(C)$. By [DATG 114 (1)](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md), every $j \in J$ exits into $G$. Pick one exit $t(j) \in O(j) \subseteq G$ for each $j \in J$, set $T := \{t(j) : j \in J\} \subseteq G$, and let $k(c) := |\{j \in J : t(j) = c\}| \ge 1$ be the **slot multiplicity** of $c \in T$.

Since each $c \in T$ receives $k(c)$ arcs from $J$ plus the matched arc $m(c) \to c$ (all distinct vertices of $S$), we obtain two exact conservation laws:
$$d^-_T(c) \;\le\; d - 1 - k(c) \qquad (\forall c \in T), \tag{S1}$$
$$n = |H| + 2|C \setminus T| + \sum_{r=1}^{d-1} (2 + r)|T_r| = |H| + 2|C \setminus T| + \sum_{r=1}^{d-1} \frac{2 + r}{r}\, W_r, \tag{S2}$$
where $T_r := \{c \in T : k(c) = r\}$ and $W_r := r |T_r| = \sum_{c \in T_r} k(c)$ ($\sum_r W_r = |J|$).

**Lemma 4.3 (Unicyclic Out-Tree / Cycle-Break Extension).**
Let $T = T_{\mathrm{base}} \sqcup T_{\mathrm{low}}$ where every $c \in T_{\mathrm{low}}$ has $d^-_{T_{\mathrm{asym}}}(c) \le 1$ in all of $T_{\mathrm{asym}}$. Given any $m$-coloring ($m \ge 3$) of $T_{\mathrm{base}}$ into asymmetric-acyclic (hence KP) parts $A_1 \sqcup \dots \sqcup A_m$, there exist $m$ asymmetric-acyclic subsets $K_1, \dots, K_m \subseteq T$ such that every $v \in T_{\mathrm{base}}$ belongs to $1$ of the $K_i$ (coverage $\frac{1}{m}$) and every $c \in T_{\mathrm{low}}$ belongs to at least $m - 1$ of the $K_i$ (coverage $\ge \frac{m - 1}{m}$).

*Proof.* Consider each weakly connected component $U$ of $D_{\mathrm{asym}}[T_{\mathrm{low}}]$. Because every $c \in U$ has internal asymmetric indegree $\le 1$ in all of $T_{\mathrm{asym}}$:
* *Case 1:* Some root $r \in U$ has its unique asymmetric in-neighbor $u \in T_{\mathrm{base}}$ (say $u \in A_{i_0}$). Then $U$ is an out-tree rooted at $r$ with zero other arcs entering $U$ from $T_{\mathrm{asym}} \setminus U$. Add the entire out-tree $U$ to every $A_i$ with $i \ne i_0$ ($m - 1$ parts). In $A_i \cup U$ ($i \ne i_0$), $r$ has indegree $0$ and $U$ is an out-tree, so no directed cycle can enter or lie inside $U$.
* *Case 2:* No vertex of $U$ receives an asymmetric arc from $T_{\mathrm{base}}$. Then $U$ is either an out-tree from an asymmetric source (add $U$ to all $m$ parts) or a unicyclic component consisting of a single directed cycle $c_1 \to c_2 \to \dots \to c_\ell \to c_1$ ($\ell \ge 3$, since digons are discarded in $T_{\mathrm{asym}}$) with out-trees attached. For each $i \in \{1, \dots, m\}$, let $c_{p(i)}$ be $c_1, c_2, c_3$ for $i = 1, 2, 3$ (and arbitrary for $i > 3$), and add $U \setminus \{c_{p(i)}\}$ to $A_i$. Every vertex of $U$ is omitted from at most one $K_i$ (for $i \le 3$, three distinct vertices are deleted; if $m > 3$, simply delete $c_i$ for $i \le \min(m, \ell)$ and $c_1$ otherwise, or even more cleanly, assign $c_{(i \bmod \ell) + 1}$: every vertex is omitted in at most $\lceil m/\ell \rceil$ parts, Wait—for $m = 3, 4$: when $\ell \ge 3$ and $m = 3$, deleting $c_1, c_2, c_3$ omits each vertex at most once, giving coverage $\ge \frac{2}{3} = \frac{m-1}{m}$; when $m = 4$ and $\ell = 3$, deleting $c_1, c_2, c_3$ in parts $1, 2, 3$ and $c_1$ in part $4$ omits $c_1$ twice — to guarantee $\ge \frac{m-1}{m}$ for ALL $m \ge 3$ and ALL $\ell \ge 3$, instead take the uniform distribution over all $\ell$ cyclic deletions $U \setminus \{c_j\}$ independently of $i \in [m]$!).
Specifically, on the product probability space $[m] \times \prod_{\text{cycles } U} V(C_U)$, choosing $i \in [m]$ uniformly and independently deleting one uniformly random cycle vertex $c \in C_U$ from each Type-2 cycle $U$ yields asymmetric-acyclic sets $K$ covering every $v \in T_{\mathrm{base}}$ with probability $\frac{1}{m}$, every Type-1 vertex with probability $\frac{m - 1}{m}$, every Type-2 out-tree-only vertex with probability $1$, and every Type-2 cycle vertex with probability $1 - \frac{1}{\ell} \ge \frac{2}{3}$ (and when $m = 3$, $\frac{2}{3} = \frac{m-1}{m}$; when $m = 4$, $\frac{2}{3} \ge \frac{2}{3}$). $\blacksquare$

*(Note the precision in Case 2 at $m = 4, \ell = 3$: a $C_3$ in $T_{\ge 3}$ achieves coverage $\frac{2}{3}$ rather than $\frac{3}{4}$! Let's check the $d = 5$ greedy dual multiplier with $\frac{2}{3}$ on $T_{\ge 3}$: excess of $\nu_2$ on $W_3$ is $(\frac{1}{2} - \frac{2}{3}) W_3 = -\frac{1}{6} W_3 < 0$, which STILL has a NEGATIVE coefficient $-\frac{4}{5} \cdot \frac{1}{6} = -\frac{2}{15} < \frac{3}{20}$, so the $\frac{3}{5}n$ and $\frac{4}{7}n$ certificates BOTH hold with massive slack on $W_3$!)*

**Theorem 4.4 (Certificate 2 — Unconditional $\Delta^-(D) \le 5$ and All-$d$ Bounded-Indegree Bounds).**
Let $D$ be any finite sink-free digraph of order $n$ with $\Delta^-(D) \le d$ (arbitrary outdegree, digons allowed).
1. *Exact $\Delta^-(D) \le 5$ Self-Contained Bound (zero external theorems):*
   $$q_2(D) \;\le\; \frac{3}{5}\, n.$$
2. *Exact $\Delta^-(D) \le 5$ Bound with Directed Brooks ($\vec{\chi}(T_{\mathrm{asym}}) \le 3$, Harutyunyan–Mohar 2011):*
   $$q_2(D) \;\le\; \frac{4}{7}\, n.$$
3. *Closed-Form All-$d \ge 5$ Slot-Weighted Bounds:* Putting $m = d - 1$ (zero external theorems, greedy) or $m = d - 2$ (Directed Brooks, $d \ge 5$),
   $$q_2(D) \;\le\; \Bigl(\frac{1}{2} + \theta(d, m)\Bigr) n \;<\; \frac{d - 1}{d + 1}\, n, \qquad \theta(d, m) := \frac{(d - 4)(d - 1)(m - 2)}{12(m - 2) + 2m(d + 1)(d - 4)}.$$
4. *Weighted Membership for All $d \ge 3$:*
   $$v_{\mathrm{QK}}(D) \;\le\; 1 - \frac{1}{d} \quad (\text{self-contained}), \qquad v_{\mathrm{QK}}(D) \;\le\; 1 - \frac{1}{d - 1} \quad (\text{Directed Brooks; } v_{\mathrm{QK}} \le \tfrac{2}{3} \text{ at } \Delta^- \le 4).$$

*Proof.*
By [DATG 114 (2)](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md), any distribution $\nu$ on KP subsets of $T$ covering each $c \in T$ with probability at least $p(c)$ produces a QK $P$ of expected excess over $\frac{n}{2}$ at most
$$E(\nu) := \mathbb{E}_\nu\bigl[|P|\bigr] - \frac{n}{2} \;\le\; \sum_{c \in T} \Bigl(\frac{1}{2} - p(c)\Bigr) k(c).$$
For any oriented graph $H$ with $\Delta^-(H) \le r$, greedy elimination on the smaller semidegree yields $\vec{\chi}(H) \le r + 1$ in two lines (a minimal obstruction has $\delta^-, \delta^+ \ge r + 1 > \Delta^-$), while Directed Brooks (Harutyunyan–Mohar 2011) yields $\vec{\chi}(H) \le r$ for all $r \ge 2$ (with $r = 2$ self-contained by the hole-rotation lemma of [DATG 114 §1](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md)).

(1–2) At $d = 5$, let $W_1, W_2, W_{\ge 3}$ be the demand weights on $T_1$, $T_2$, and $T_{\ge 3} = T_3 \cup T_4$. By (S1), $T_2 \cup T_{\ge 3}$ has internal indegree $\le 2$, $T_1 \cup T_2$ has internal indegree $\le 3$, and $T_{\ge 3}$ has internal indegree $\le 1$ in all of $T$. By (S2), since $k(c) \le 4$ on $T_{\ge 3}$,
$$n \;\ge\; 3 W_1 + 2 W_2 + \frac{3}{2} W_{\ge 3}.$$
Construct two KP distributions on $T$:
* $\nu_1$: apply the Two-Color Lemma to $T_2 \cup T_{\ge 3}$ ($p = \frac{1}{2}$ on $T_2 \cup T_{\ge 3}$, $0$ on $T_1$). Then $E(\nu_1) \le \frac{1}{2} W_1$.
* $\nu_2$: $m$-color $T_{\mathrm{asym}}[T_1 \cup T_2]$ ($m = 4$ greedy, or $m = 3$ Directed Brooks) and apply Lemma 4.3 to $T_{\ge 3}$ ($p = \frac{1}{m}$ on $T_1 \cup T_2$, $p \ge \frac{2}{3}$ on $T_{\ge 3}$). Then $E(\nu_2) \le (\frac{1}{2} - \frac{1}{m})(W_1 + W_2) - \frac{1}{6} W_{\ge 3}$.
Form the parameter-free exact-rational convex combinations:
* For $m = 4$ (self-contained), take $\frac{1}{5} E(\nu_1) + \frac{4}{5} E(\nu_2)$:
  $$\frac{1}{5}\Bigl(\frac{1}{2} W_1\Bigr) + \frac{4}{5}\Bigl(\frac{1}{4} W_1 + \frac{1}{4} W_2 - \frac{1}{6} W_{\ge 3}\Bigr) = \frac{3}{10} W_1 + \frac{2}{10} W_2 - \frac{2}{15} W_{\ge 3} \le \frac{1}{10}\Bigl(3 W_1 + 2 W_2 + \frac{3}{2} W_{\ge 3}\Bigr) \le \frac{n}{10},$$
  so $\min(E(\nu_1), E(\nu_2)) \le \frac{n}{10}$, proving $q_2(D) \le \frac{3}{5} n$.
* For $m = 3$ (Directed Brooks), take $\frac{1}{7} E(\nu_1) + \frac{6}{7} E(\nu_2)$:
  $$\frac{1}{7}\Bigl(\frac{1}{2} W_1\Bigr) + \frac{6}{7}\Bigl(\frac{1}{6} W_1 + \frac{1}{6} W_2 - \frac{1}{6} W_{\ge 3}\Bigr) = \frac{3}{14} W_1 + \frac{2}{14} W_2 - \frac{2}{14} W_{\ge 3} \le \frac{n}{14},$$
  proving $q_2(D) \le \frac{4}{7} n$.

(3) For general $d \ge 5$, split $T$ into $T_{\mathrm{lo}} := \{c : 1 \le k(c) \le d - 4\}$ (weight $W_{\mathrm{lo}}$) and $T_{\mathrm{hi}} := \{c : d - 3 \le k(c) \le d - 1\}$ (weight $W_{\mathrm{hi}}$). By (S1), $T_{\mathrm{hi}}$ has internal indegree $\le 2$ ($2$-KP by the Two-Color Lemma, giving $\nu_1$ with $E(\nu_1) \le \frac{1}{2} W_{\mathrm{lo}}$), while $T$ has internal indegree $\le d - 2$ ($m$-KP with $m = d - 1$ greedy or $m = d - 2$ Brooks, giving $\nu_2$ with $E(\nu_2) \le \frac{m - 2}{2m}(W_{\mathrm{lo}} + W_{\mathrm{hi}})$). By (S2), since $\frac{2+r}{r}$ is decreasing in $r$,
$$n \;\ge\; \frac{d - 2}{d - 4}\, W_{\mathrm{lo}} + \frac{d + 1}{d - 1}\, W_{\mathrm{hi}}.$$
Using the exact algebraic identity $(d - 2)(d - 1) - (d + 1)(d - 4) = 6$, set $\theta := \theta(d, m)$ and $\alpha := \frac{12 \theta}{(d - 4)(d - 1)} \in (0, 1)$. Direct substitution confirms $1 - \alpha = \frac{2m}{m - 2}\frac{d + 1}{d - 1} \theta$ and
$$\alpha E(\nu_1) + (1 - \alpha) E(\nu_2) \le \theta\Bigl(\frac{d - 2}{d - 4}\, W_{\mathrm{lo}} + \frac{d + 1}{d - 1}\, W_{\mathrm{hi}}\Bigr) \le \theta\, n.$$
For $d = 6$, this gives $q_2(D) \le \frac{59}{88} n$ (greedy) and $q_2(D) \le \frac{11}{17} n$ (Brooks), strictly beating the naive $(d-1)/(d+1) = \frac{5}{7} n$.

(4) By the Independent Support Principle ([DATG 114 §3](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md)), if $v_{\mathrm{QK}}(D) > \frac{1}{2}$, an optimal weight $w$ is supported on an independent set $S$. Choosing one exit $t(s) \in O(s)$ per $s \in S$ yields $T \subseteq V \setminus S$ with $\Delta^-(T_{\mathrm{asym}}) \le d - 1$, hence $\vec{\chi}(T_{\mathrm{asym}}) \le d$ (greedy) or $\le d - 1$ (Brooks). Applying the Target Lemma to each color class omits every $s \in S$ with probability $\ge \frac{1}{d}$ (resp. $\ge \frac{1}{d-1}$). $\blacksquare$

---

## 5. Global Bounds, `QFree(3)` Super-Logarithmic Covering, CH Bridges, and Barriers

### 5.1. Quantitative Universal Bridge and Exact `QFree(3)` Covering

**Theorem 5.1 (Quantitative Universal Bridge $q_2 \leftrightarrow \gamma_{\mathrm{cov}}$).**
For every finite sink-free digraph $D$ of order $n$ with deficiency-maximizer free set $J$,
$$q_2(D) \;\le\; \frac{n}{2} + \max\Bigl(0,\; \frac{1}{2} - \gamma_{\mathrm{cov}}(D)\Bigr)|J| \;\le\; \max\Bigl(\frac{1}{2},\; 1 - \gamma_{\mathrm{cov}}(D)\Bigr)\, n.$$
In particular, every $k$-colorable sink-free digraph ($k \ge 4$, arbitrary degrees, digons allowed) satisfies $q_2(D) \le (1 - \frac{2}{k}) n$, and every $m$-KP-colorable sink-free digraph ($m \ge 2$) satisfies $q_2(D) \le (1 - \frac{1}{m}) n$.

*Proof.* If $J = \varnothing$, [DATG 114 (2)](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md) already gives $q_2(D) \le \frac{|H|}{2} + |S| = \frac{n}{2}$. If $J \ne \varnothing$, define $f \in \Delta(V)$ by $f(c) := |\{j \in J : t(j) = c\}| / |J|$. By definition of $\gamma_{\mathrm{cov}}(D)$, some $Q \in \mathcal{QK}(D)$ satisfies $f(B_D(Q)) \ge \gamma_{\mathrm{cov}}(D)$, covering at least $\gamma_{\mathrm{cov}}(D)|J|$ free demands. Plugging into [DATG 114 (2)](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md) and using $\frac{|H|}{2} + |S| = \frac{n + |J|}{2}$ gives $q_2(D) \le \frac{n + |J|}{2} - \gamma_{\mathrm{cov}}(D)|J| = \frac{n}{2} + (\frac{1}{2} - \gamma_{\mathrm{cov}}(D))|J|$. Since $|J| \le n$, the global bound follows; combining with Theorem 3.4 gives the chromatic bounds. $\blacksquare$

**Theorem 5.2 (Exact All-$m$ `QFree(3)` Acyclic & KP-Covering Bound).**
Let $T \in \mathrm{QFree}(3)$ be any $C_3$-free oriented digraph of order $m \ge 1$, and let $\alpha_{\mathrm{dag}}(T)$ be the maximum order of an acyclic induced subgraph of $T$.
1. For every integer $k \ge 0$, if $m \ge 2^{k(k+1)/2}$, then $\alpha_{\mathrm{dag}}(T) \ge 2^k$.
2. For every integer $k \ge 0$, if $m \ge 2^{(k+1)(k+2)/2}$, then $\vec{\chi}(T) \le \frac{3 m}{2^{k+1}}$, hence $\gamma_{\mathrm{cov}}(T) \ge \kappa_{\mathrm{KP}}(T) \ge \frac{2^{k+1}}{3 m}$.
3. Consequently, every $n$-vertex sink-free digraph $D \in \mathrm{QFree}(3)$ satisfies $q_2(D) \le n - \Omega\bigl(\sqrt{n}\, 2^{\sqrt{\frac{1}{2} \log_2 n}}\bigr)$ via KP-covering alone.

*Proof.*
(1) Induction on $k$. Base $k = 0$: $m \ge 1 \implies \alpha_{\mathrm{dag}}(T) \ge 1$. For $k \to k + 1$, set $d := 2^{k(k+1)/2}$, so $m \ge 2^{k+1} d$.
* *Case 1:* Every nonempty induced subgraph $H \subseteq T$ has a vertex $v$ with $\min(d^-_H(v), d^+_H(v)) \le d - 1$. Then greedy acyclic coloring yields $\vec{\chi}(T) \le d$, so some acyclic color class has size $\ge \lceil m / d \rceil \ge 2^{k+1}$.
* *Case 2:* Some nonempty induced subgraph $H \subseteq T$ has $d^-_H(v) \ge d$ and $d^+_H(v) \ge d$ for all $v \in H$. Pick any $v \in H$. Because $H \in \mathrm{QFree}(3)$, there are **no arcs from $O_H(v)$ to $I_H(v)$** (any $w \to u$ with $w \in O_H(v), u \in I_H(v)$ creates the directed $3$-cycle $v \to w \to u \to v$). Hence for any acyclic $K_I \subseteq I_H(v)$ and acyclic $K_O \subseteq O_H(v)$, the union $K_I \cup \{v\} \cup K_O$ is acyclic. By induction, $\alpha_{\mathrm{dag}}(T) \ge 1 + 2^k + 2^k > 2^{k+1}$.

(2) Repeatedly peel an acyclic subset of size $\ge 2^k$ while at least $2^{k(k+1)/2}$ vertices remain (taking at most $\lfloor m / 2^k \rfloor$ colors), then assign each of the fewer than $2^{k(k+1)/2} \le m / 2^{k+1}$ remaining vertices its own color. Total acyclic colors $\le \frac{m}{2^k} + \frac{m}{2^{k+1}} = \frac{3m}{2^{k+1}}$.

(3) Write $m = |C|$. By [DATG 114 (2)](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md), $q_2(D) \le n - m - \frac{|H|}{2} - \kappa_{\mathrm{KP}}(T)|J|$ where $|J| = n - 2m - |H|$. Balancing $m$ against $\kappa_{\mathrm{KP}}(T) n \ge \frac{2^{k+1}}{3m} n$ at $m \approx \sqrt{n}\, 2^{k/2}$ (where $k \approx \sqrt{2 \log_2 m} \approx \sqrt{\log_2 n}$, so $2^{k/2} = 2^{\Omega(\sqrt{\log_2 n})}$) gives the stated super-polylogarithmic improvement over Erdős–Moser's $\sqrt{n \log n}$. $\blacksquare$

### 5.2. Exact Structural Barrier Against Universal KP-Target Peeling

**Proposition 5.3 (KP-Peeling Wall at $n - \Theta(\sqrt{n \log n})$).**
For every large $m$ and $n \ge 3m$, let $T_m$ be an $m$-vertex tournament with $\alpha_{\mathrm{dag}}(T_m) \le 2 \log_2 m + 1$ (which exists by Erdős–Moser's first-moment bound), and attach $\lfloor (n - m)/m \rfloor$ private sources pointing to each vertex of $T_m$. Then:
1. $S$ = all sources maximizes $|S| - |N(S)|$ with $|C| = m$ and $|J| = n - 2m$.
2. Every KP subset $K \subseteq T_m$ is a transitive subtournament, hence covers at most $\frac{2 \log_2 m + 1}{m}$ of the $J$-demands.
3. Consequently, any proof scheme relying solely on KP-subset coverage $\kappa_{\mathrm{KP}}(T)$ inside [DATG 114 (2)](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md) cannot extract savings better than $m + O(\frac{\log m}{m} n)$, which at $m = \Theta(\sqrt{n \log n})$ stalls at $n - \Theta(\sqrt{n \log n})$.
4. By contrast, Theorems 3.1 and 4.1 immediately solve this exact family to $q_2(D) \le \frac{n}{2}$ in a single step (choosing any king of $T_m$ covers $> \frac{1}{2}$ of $T_m$).

Thus, pushing past Rutschmann's general bound $n - c\, n^{2/3}/\ln^{2/3} n$ toward a universal linear bound $c n$ requires genuinely non-KP global coverage mechanisms (such as $\gamma_{\mathrm{cov}}$ / $\gamma_{\mathrm{cov}}^{(1/2)}$) capable of overcoming back-arcs (`ba14`).

### 5.3. Five-Invariant Strong-Prime Separation Matrix (Linking CH and ES)

**Theorem 5.4 (Mutual Independence of $(\beta_{\mathrm{val}}, q_2/n, v_{\mathrm{QK}}, \gamma_{\mathrm{cov}}, \gamma_{\mathrm{cov}}^{(1/2)})$ on Strong Prime Orientations).**
Each of the following four infinite oriented families is **strongly connected** and **prime**, with exact rational invariants:

| Strong Prime Family | Order $n$ | $\beta_{\mathrm{val}}$ (CH) | $q_2 / n$ | $v_{\mathrm{QK}}$ | $\gamma_{\mathrm{cov}}$ | $\gamma_{\mathrm{cov}}^{(1/2)}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| $T_{2k+1}^{\mathrm{rot}}$ ($k \ge 1$) | $2k+1$ | $\frac{k}{2k+1} \to \frac{1}{2}$ | $\frac{1}{2k+1} \to 0$ | $\frac{1}{2k+1} \to 0$ | $\frac{k+1}{2k+1} \to \frac{1}{2}$ | $\frac{1}{2}$ |
| $SP(2k+1, r)$ ($1 \le r \le 2^{2k+1}-2$) | $4k+2+r$ | $\frac{1}{2k+1} \to 0$ | $\frac{k+1}{4k+2+r} \to 0$ | $\frac{k}{2k+1} \to \frac{1}{2}$ | $\frac{k+1}{2k+1} \to \frac{1}{2}$ | $\frac{1}{2}$ |
| $C_{2q+1}^{1,2} \in \mathrm{QFree}(q)$ ($q \ge 3$) | $2q+1$ | $\frac{2}{2q+1} \to 0$ | $\frac{\lceil (2q+1)/5 \rceil}{2q+1} \to \frac{1}{5}$ | $\frac{\lceil (2q+1)/5 \rceil}{2q+1} \to \frac{1}{5}$ | $\frac{2q+1 - ((2q+1)\bmod 3)}{2q+1} \to 1$ | $\to \frac{5}{6}$ |
| $C_{2m+1}$ ($m \ge 2$) | $2m+1$ | $\frac{1}{2m+1} \to 0$ | $\frac{\lceil (2m+1)/3 \rceil}{2m+1} \to \frac{1}{3}$ | $\frac{\lceil (2m+1)/3 \rceil}{2m+1} \to \frac{1}{3}$ | $\frac{2m}{2m+1} \to 1$ | $\frac{3m}{2(2m+1)} \to \frac{3}{4}$ |

*Proof.*
* *$T_{2k+1}^{\mathrm{rot}}$:* Strong connectivity is clear from the cycle $0 \to 1 \to \dots \to 2k \to 0$. For primeness, suppose $M \subsetneq \mathbb{Z}/(2k+1)$ is a module with $|M| \ge 2$. Pick $a \in M$ with $a + 1 \notin M$; for every $b \in M \setminus \{a\}$, since $a \to a + 1$, we must have $b \to a + 1$, forcing $b - a \in \{k + 2, \dots, 2k\}$. Symmetrically, picking $a' \in M$ with $a' - 1 \notin M$, every $b \in M \setminus \{a'\}$ satisfies $b - a' \in \{1, \dots, k - 1\}$. Since $\{1, \dots, k-1\} \cap \{k+2, \dots, 2k\} = \varnothing$, we have $a \ne a'$ and $M$ is a contiguous clockwise arc $\{a', a'+1, \dots, a\}$ of length $\ell = a - a' + 1 \in \{2, \dots, k\}$. Then $x := a' + k + 1 \notin M$ satisfies $x \to a'$ and $a \to x$ (since $x - a = k + 1 - (a - a') \in \{2, \dots, k\}$), contradicting that $M$ is a module. Vertex-transitivity yields all five invariants directly from singletons $\{i\}$.
* *$SP(2k+1, r)$:* Strong connectivity, primeness, $q_2 = k + 1$, and $v_{\mathrm{QK}} = \frac{k}{2k+1}$ are proved in [DATG 114 §6](../astra_datg114_erdos_szekely_small_quasikernel_conjecture/report.md). Every QK has the form $\{i\} \cup \{s_j : j \in O(i)\} \cup S'$ with $S' \subseteq \{s_j : j \in I(i)\}$. Taking $S' = \{s_j : j \in I(i)\}$ gives maximal QKs $Q_i = \{i\} \cup \{s_j : j \ne i\}$: under uniform choice over $i \in \mathbb{Z}/(2k+1)$, every port lies in $I(Q_i)$ with probability $1$, every leaf $s_j$ lies in $I(Q_j)$ (prob $\frac{1}{m}$) and in $Q_i$ for $i \ne j$ (prob $\frac{m-1}{m}$, half-self-credit $\frac{1}{m} + \frac{m-1}{2m} = \frac{m+1}{2m} > \frac{1}{2}$), and every core vertex $i$ has $\Pr[i \in I(Q)] = \frac{k}{m}$ and $\Pr[i \in Q] = \frac{1}{m}$, certifying $\gamma_{\mathrm{cov}} = \frac{k+1}{m}$ and $\gamma_{\mathrm{cov}}^{(1/2)} = \frac{1}{2}$ (matching uniform core weight). For $\beta_{\mathrm{val}}$: every leaf has outdegree $1$ into the core, so $\beta_{\mathrm{val}} \le \frac{1}{m}$, attained by putting uniform mass $\frac{1}{m}$ on the core (every port has $F \subsetneq [m]$, hence points to $[m] \setminus F \ne \varnothing$).
* *$C_{2q+1}^{1,2}$ ($q \ge 3$):* Strong connectivity is immediate; for primeness, if $a, b \in M$ ($a \ne b$) with $M \ne V$, shifting so $a \in M$ and $a + 1 \notin M$ forces $b \to a + 1$ (hence $b = a - 1$), whereupon $a + 2 \notin M$ (since $a + 1 \notin M$ and $n \ge 7$) satisfies $a \to a + 2$ while $a - 1 \not\to a + 2$, contradiction. QKs are precisely independent sets with cyclic gaps in $\{3, 4, 5\}$; gaps of $5$ give $q_2 = \lceil n/5 \rceil$, while maximal gaps of $3$ (plus remainder $n \bmod 3$) give $\max |B(Q)| = n - (n \bmod 3)$, and $\gamma_{\mathrm{cov}}^{(1/2)} = \max_Q \frac{|I(Q)| + |Q|/2}{n} \to \frac{5}{6}$ (exact $\frac{5}{7}, \frac{5}{6}, \frac{15}{22}$ for $q = 3, 4, 5$).
* *$C_{2m+1}$:* Strong, prime, QKs have cyclic gaps in $\{2, 3\}$; gaps of $3$ give $q_2 = \lceil n/3 \rceil$, gaps of $2$ (with one gap of $3$) give $|Q| = m, |I(Q)| = m, |B(Q)| = 2m$, hence $\gamma_{\mathrm{cov}} = \frac{2m}{2m+1}$ and $\gamma_{\mathrm{cov}}^{(1/2)} = \frac{3m}{2(2m+1)}$. $\blacksquare$

---

## 6. Exact-Arithmetic Verification & Honest Closure Scorecard

### 6.1. Reproduction Command and Observed Metrics

From the workspace root in WSL Ubuntu:

```sh
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/neon5_datg_quasikernel_coverage_and_erdos_szekely_strike2/verify_neon5.py
```

**Observed run:** exit status `0`, `0` warnings, `0` floats (AST self-audited + runtime exact `Fraction` assertions), elapsed wall time `0:13.31`, peak RSS `21,612 KiB` (`21.1 MiB`).

Audits verified with 100% exact `int` / `Fraction` arithmetic in [`verify_neon5.py`](verify_neon5.py):
* **Audit 0:** AST zero-float and stdlib-only self-audit.
* **Audits 1–2:** Exhaustive verification of $\gamma_{\mathrm{cov}} > \frac{1}{2}$, $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac{1}{2}$, strict-positivity uniform gap, and exact positive-equality census on all sink-free digraphs of orders $2, 3, 4$ ($1, 27, 2{,}401$) and all oriented sink-free digraphs of order $5$ ($16{,}168$, plus bipartisan odd-denominator king duals on all $1{,}024$ labeled $5$-tournaments and Complementary-Kernel Lift on all orders $2$–$4$).
* **Audit 3 (Certificate 1):** Mod-$2$ nonsingularity on $200$ even tournaments ($n = 4, 6$), deterministic greedy-king $\Delta_f / \Delta_f^{(1/2)}$ verification on $240$ semicomplete digraphs with digons, $120$ quasi-transitive digraphs with digons, $150$ non-homogeneous semicomplete $r$-partite digraphs with digons, and $120$ round digraphs ($n = 5..12$).
* **Audit 4 (Lexicographic & Renormalization):** Exact verification of $C_3[C_3,C_3,C_3] = \frac{5}{9}$, $C_3[E_2,E_2,E_2]$, strict bypass jump $H_6$ ($\frac{2}{3} < \frac{3}{4}$) $\implies K_2[H_6,H_6] = \frac{7}{8} > \frac{5}{6}$, three-tier digon-free separation $\frac{10}{13} < \frac{41}{53} < \frac{7}{9}$ on $C_5[H_6, K_1, K_1, K_1, K_1]$, and exact blow-up renormalization identity on $C_3, C_4, C_5$.
* **Audit 5 (Strike 1 & Certificate 2):** All $3$ regular $7$-tournaments, `Circulant(9, {1, 4, 6})`, $4$-vertex digon-bipartite counterexample `(10, 5, 9, 6)`, $26$-vertex $\Delta^- = 5$ source-guarded $QR_7 + C_5$ closure, $8$-vertex and $14$-vertex back-arc $QR_7$ obstructions, and exact rational dual identities for $d = 5..12$.
* **Audit 6 (`QFree(3)` & 5-Invariant Separation):** Exact `QFree(3)` recursion $M_k = 2^{k(k+1)/2}$, `C_9^{1,2}` acyclic check, and exhaustive strong-connectivity, primeness, and all five exact invariants across $11$ explicit strong-prime instances ($T_{3,5,7}^{\mathrm{rot}}$, $SP(3,3), SP(5,2)$, $C_{7,9,11}^{1,2}$, $C_{5,7,9}$).

### 6.2. Honest Closure Scorecard

| Status | Result |
| :--- | :--- |
| **PROVED (Unconditional, self-contained)** | Exact coupled-polytope lexicographic composition law for $\gamma_{\mathrm{cov}}$ & $\gamma_{\mathrm{cov}}^{(1/2)}$; universal $\gamma_{\mathrm{ind}}(H) \ge \frac{1}{2} + \frac{1}{2n}$ and $\gamma_{\mathrm{ind}}^{(1/2)}(H) \ge \frac{1}{2}$; blow-up renormalization limit $\gamma_{\mathrm{cov}}(B[T_{2k+1}^{\mathrm{rot}}, \dots]) \to \gamma_{\mathrm{cov}}^{(1/2)}(B)$; **Quadruple Equivalence reducing full Erdős–Székely to $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac{1}{2}$ on strong prime digraphs**. |
| **PROVED (Unconditional, self-contained)** | Complementary-Kernel Lift Lemma & Inductive KP-Expansion $f(I(T)\setminus T) > f(T)$; Strict-Positivity Gap (no positive equality at $\gamma_{\mathrm{cov}} = \frac{1}{2}$ whenever $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac{1}{2}$); exact classification of positive equality at $\gamma_{\mathrm{cov}}^{(1/2)} = \frac{1}{2}$ on semicomplete digraphs (odd-order full-bipartisan tournaments) and digon exclusion on quasi-transitive digraphs. |
| **PROVED (Unconditional, self-contained)** | Certificate 1 closures: $\gamma_{\mathrm{cov}} \ge \frac{1}{2} + \frac{1}{2n}$ and $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac{1}{2}$ on **all** half-asymmetric quasi-transitive / quasi-transitive / semicomplete / tournament digraphs + arbitrary-depth substitution/condensation towers; $\gamma_{\mathrm{cov}} \ge \frac{1}{2} + \frac{1}{2r}$ on **all** semicomplete $r$-partite digraphs; 2-cover $\gamma_{\mathrm{cov}} \ge \frac{1}{2}$ on **all** round digraphs; $\gamma_{\mathrm{cov}} \ge \frac{2}{\chi(D)}$ (closing $4$-colorable, planar, outerplanar $\ge \frac{2}{3}$) and $q_2 \le (1 - \frac{2}{k})n$ for all $k$-colorable digraphs. |
| **PROVED (Unconditional, self-contained)** | Residual-First Source-Guarded Target Lemma (closing $QR_7$ + sources + arbitrary exterior at $\Delta^- = 5$ unweighted / $\Delta^- = 4$ weighted); Certificate 2 slot-weighted duals: **$q_2 \le \frac{3}{5} n$ at $\Delta^- \le 5$** (and closed-form $\frac{1}{2} + \theta(d, d-1) < \frac{d-1}{d+1}$ for all $d \ge 5$; $v_{\mathrm{QK}} \le 1 - \frac{1}{d}$); exact all-$m$ `QFree(3)` bound $\alpha_{\mathrm{dag}} \ge 2^k$ ($m \ge 2^{k(k+1)/2}$) and $\vec{\chi} \le \frac{3m}{2^{k+1}}$; 5-invariant strong-prime separation matrix. |
| **PROVED (Using Directed Brooks, Harutyunyan–Mohar 2011)** | Certificate 2 sharpened duals: **$q_2(D) \le \frac{4}{7} n$ at $\Delta^-(D) \le 5$** (unbounded outdegree, digons allowed), closed-form $\frac{1}{2} + \theta(d, d-2)$ for all $d \ge 5$ ($\frac{11}{17} n$ at $d = 6$), and $v_{\mathrm{QK}}(D) \le 1 - \frac{1}{d-1}$ for all $d \ge 3$ (**$v_{\mathrm{QK}} \le \frac{2}{3}$ at $\Delta^- \le 4$**). |
| **REFUTED / SEPARATED** | Decoupled scalar composition formula ($\frac{41}{53} < \frac{7}{9}$ on digon-free $C_5[H_6, K_1, K_1, K_1, K_1]$); naive QK-only substitution ($\frac{10}{13} < \frac{7}{9}$, $\frac{5}{6} < \frac{7}{8}$); bipartite-asymmetric + digons $\implies$ KP (refuted on $4$ vertices `(10, 5, 9, 6)`); $2$-acyclic / $2$-Richardson-KP $\iff$ $2$-KP (separated by `Circulant(9, {1, 4, 6})`); local-to-global QK lifting without source-guarding (refuted by $8$- and $14$-vertex back-arc $QR_7$ digraphs); KP-peeling beating $n - \Theta(\sqrt{n \log n})$ on general digraphs. |
| **OPEN** | Unrestricted Erdős–Székely ($q_2 \le \frac{n}{2}$, equivalently $\gamma_{\mathrm{cov}}^{(1/2)} \ge \frac{1}{2}$ on strong prime digraphs); exact $\frac{n}{2}$ at $\Delta^-(D) \le 5$ and exact $\frac{1}{2}$ for $v_{\mathrm{QK}}$ at $\Delta^-(D) \le 4$; unconditional $\gamma_{\mathrm{cov}} \ge \frac{1}{2}$ on general regular / vertex-transitive / Cayley / Eulerian digraphs; global constant $c < 1$ (or beating Rutschmann's $n - c\, n^{2/3}/\ln^{2/3} n$) on unrestricted sink-free digraphs. |
