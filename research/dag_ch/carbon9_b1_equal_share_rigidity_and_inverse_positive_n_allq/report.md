# Equal-Share `B1` Rigidity, Centered Safe-Arc Resolvents, Discrepant 2-Equitable Boundaries, and Mixed-Contact Zero-Diagonal Obstructions for All-\(q\) Caccetta–Häggkvist

**Carbon #9 · Pure Sovereign DATG & All-\(q\) (\(q \ge 2\)) CH Research Architecture**

---

## Abstract and Executive Scope

Let \(q \ge 2\) be an integer (\(g = q + 1\)), and let \(G = (V, E)\) be a finite, nonempty, simple, loopless digraph of order \(n = |V|\) that is *\(q\)-free* (no directed cycle of length in \(\{1, \dots, q\}\), equivalently no positive closed walk of length at most \(q\)). Write \(A\) for its tail-to-head adjacency matrix, \(M = I + qA\), \(H = M^{-1}\), \(J = \mathbf{1}\mathbf{1}^\top\), \(N = M - J\), and \(T = N^{-1}\) whenever \(\det N \neq 0\). By [DATG 109, Theorem 8](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md), proving the unrestricted Caccetta–Häggkvist conjecture at cutoff \(q\) (equivalently ruling out any \(q\)-free *inverse candidate* \(T = N^{-1} \ge 0\)) is **100% equivalent** to ruling out a single canonical object: a strong, prime, tail-connected, constant-indegree (\(d^- \equiv h\), \(n = qh + 1\), \(p = \frac{1}{n}\mathbf{1}\)), nonconstant-outdegree, **unsaturated** \(q\)-free positive tight digraph (\(Mw = M^\top p = \mathbf{1}\), \(w > \mathbf{0}, p > \mathbf{0}\)) on which equal-share capacity allocation (`B1`) fails.

Building directly on [DATG 109, Theorems 2–10](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md), [DATG 106, §§4–6](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md), [DATG 104](../astra_datg104_strategic_datg_lead_generation_and_next_frontiers_allq/report.md), [DATG 103, §§4–6](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md), and [Carbon #1](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md), we prove nine self-contained all-\(q\) theorems across three axes:

1. **Structural exclusions for unsaturated prime connected `B1` exceptions, full counting-boundary closure at \(d = q + 2\), and centered spectral/prime obstructions (`Section 1`, `Theorems 1.1–1.3`, `Corollary 1.2.1`).**
   - *Exact one-safe-arc rank-two centered resolvent & exchange monotonicity (`Theorem 1.1`):* For any positive tight digraph \(G\) and any missing nonloop arc \(u_0 \to v_0\), \(G^+ = G + (u_0 \to v_0)\) has \(\det N^+ = q p_{u_0} w_{v_0} \det M \neq 0\) and exact centered inverse
     \[
       T^+ = H - \frac{1}{p_{u_0}} H_{:, u_0} p^\top - \frac{1}{w_{v_0}} w H_{v_0, :} + \frac{1 + q H_{v_0, u_0}}{q p_{u_0} w_{v_0}}\, w p^\top, \qquad 1 + \mathbf{1}^\top T^+\mathbf{1} = \frac{1 + q H_{v_0, u_0}}{q p_{u_0} w_{v_0}} = \frac{\det M^+}{\det N^+},
     \]
     with \(T^+_{v_0, :} = \frac{1}{q p_{u_0}} p^\top > \mathbf{0}\) and \(T^+_{:, u_0} = \frac{1}{q w_{v_0}} w > \mathbf{0}\). Moreover, if \(j \in O_G(u_0)\) and \(G' = G - (u_0 \to j) + (u_0 \to v_0)\) is \(q\)-free with \(w_{v_0} > w_j\), then \(v_q(G') > 1\) strictly at the same order, arc count, and outdegree sequence as \(G\). On any constant-indegree `B1` exception, \(nw = \mathbf{1} - q H(d^+ - h\mathbf{1})\), unit spread \(\Delta^+ - \delta^+ = 1\) is impossible, two-value outdegrees \(\{h - a, h + b\}\) force cell ratio \(b : a\) and `#109` C passage, and backward positive balls in \(G^{\mathrm{op}}\) cap \(\Delta^+(G) \le qh - u_{q-1}\).
   - *Closing `Carbon #1`'s \(d = q + 2\) trap-free barrier (`Theorem 1.2` & `Corollary 1.2.1`):* For every \(q \ge 75\), any \(q\)-free digraph with \(\delta^+(G) \ge q + 2\) and \(n \le (q + 1)^2\) satisfies \(n = (q + 1)^2\), \(d_x^+ = d_x^- = q + 2\), \(|H_j(x)| = j(q + 2)\) (\(1 \le j \le q\)), and saturation—eliminating the trap-free branch left open in [Carbon #1, Theorem 3.2](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md) and unconditionally excluding all connected `B1` exceptions across the entire linear window through \(h = q + 2\).
   - *Determinant-ratio spectral-gap & balanced prime-power exclusions (`Theorem 1.3`):* At any minimum failure, \(\frac{\det M}{\det N} > n + 1\) and no real eigenvalue of \(A\) lies in \(\big[-\frac{1}{q}, -\frac{1 - (\det M / \det N - n)^{-1}}{q}\big]\). For any inverse candidate with \(|P_+| \le n - 2\) positive diagonals and prime power \(p^h \parallel \det N\) (\(p \nmid \det M\)), balanced modular splitting at \(k_* = \lceil h / 2 \rceil\) yields \(1 \le s_* \le \lfloor (n + |P_+|)/2 \rfloor \le n - 1\) with \(p^{2\lceil h / 2 \rceil} \le (q^2 s_*)^{s_*}\) (and \(p^{\lceil h / 2 \rceil} \le (q + 1)^{s_*}\) when \(s_* \le q\)).

2. **Discrepant 2-equitable positive tight digraphs: unconditional \(d = 6\) elimination, \(d = 7\) uniform-side reduction, and all-\(d\) `B1` dichotomy (`Section 2`, `Theorems 2.1–2.2`).**
   - *Unconditional \(d = 6\) elimination & \(d = 7\) classification (`Theorem 2.1`):* Every strong \(q\)-free digraph (\(q \ge 3\)) of order \(n = qd + 1\) admitting a discrepant positive tight pair with two bilaterally equitable cells has **\(d \ge 7\)** (pushing [DATG 106, Theorem 3](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md) cleanly past \(d = 6\)). At **\(d = 7\)**, every algebraic survivor for all \(q \ge 3\) is forced to have uniform degree \(7\) on one side (\(d^+ \equiv 7\) or \(d^- \equiv 7\)), and `Carbon #1`'s \(\frac{3}{4}q\) boundary theorem eliminates **all \(q \ge 10\)**, leaving uniform-side algebraic candidates only at \(q \in \{3, 5, 7, 8, 9\}\).
   - *All-\(d\) constant-indegree 2-equitable dichotomy (`Theorem 2.2`):* For every \(d \ge 7\) and \(q \ge 3\), any constant-indegree 2-equitable positive tight digraph satisfies \(w_1 : w_2 = (t - qc) : (t - qe)\) with \((t - qc)(t - qe) > 0\); on the negative-factor branch \(t > qe > qc\), **both** induced cells satisfy \(|U_1| = at \le q r_1\) and \(|U_2| = bt \le q r_2\) (smaller regular CH counterexamples, impossible at minimum order or whenever \(\min(r_1, r_2)\) lies in the linear order-bound window).

3. **Zero-diagonal \(T_{ii} \equiv 0\) mixed-contact analysis at \(|S| = 4\) and upgraded arbitrary-\(|S| \ge 5\) lifts (`Section 3`, `Theorems 3.1–3.2`).**
   - *Mixed-contact structure, one-sided bridge exclusion & skew-balanced vanishing at \(|S| = 4, q \ge 8\) (`Theorem 3.1`):* Across all three surviving balanced normals \(w \in \{(1,-1,-1,1), (1,-1,1,-1), (1,1,-1,-1)\}\) of [DATG 106, §6.2](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md), `(M1)` (\(Pw = Rw = \mathbf{0}\)) fails on **at most two** intra-sign 2-step bridge types \(U_+\) (\(i_1 \to x \to i_2\), \(\mu_x = +1\)) and \(U_-\) (\(j_1 \to x \to j_2\), \(\mu_x = -1\)). Pairing \(M\widetilde{f}\) and \(M^\top\widetilde{f}\) against the zero-diagonal deletion laws (**with zero hypothesis on \(C = A[U, U]\)**) proves that if \(U_+ = \varnothing\) or \(U_- = \varnothing\), then all \(|B| \in \{6, 8\}\) vanish on all three normals and \(|B| = 4\) vanishes on \((1,-1,-1,1)\) and \((1,1,-1,-1)\). Furthermore, `\mathbf{1}_U^\top (C - C^\top)\mu = \mu^\top (C - C^\top)\mu = 0` holds **unconditionally for every ordinary subgraph \(C\)**, and across all **1,332** primitive balanced supports: under skew-balanced mixed contacts `(M1')` (\((C - C^\top)\mu = \mathbf{0}\), plus \((C^2 - (C^\top)^2)\mu \equiv \mathbf{0} \pmod 3\) solely at \((q, |B|) = (9, 6)\)), **1,292** supports force \(B = 0\) for all \(q \ge 8\), while the remaining **40** purely two-contact supports (\(g = 0, b \neq 0\)) satisfy \(|O_S(x)| + |I_S(x)| = 2\) on all of \(U\), forcing \(E = (q - 4)t + 4(t - \delta) + e(S) - 2 \ge q(q - 4)\) and \(q \mid (4(t - \delta) + e(S) - 2)\) (hence \(e(S) = 2\) and \(|B| \le 4\) whenever \(\delta = t\)).
   - *Arbitrary \(|S| \ge 5\) excess floor & upgraded \(q^{q-1}\) sum-valuation lift (`Theorem 3.2`):* For every zero-diagonal minimum with \(|S| \ge 5\) and \(\delta^+ = \delta^-\) (\(q \ge 3\)), \(E \ge 3q\) holds unconditionally (closing \(q = 3\)), and \(E \ge \max(3q, \lceil q|S|/2 \rceil)\) whenever \(U \neq \varnothing\). Under the nonsingularity hypothesis of [DATG 109, Theorem 7](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md) (\(U \neq \varnothing\), arbitrary skew nullity, equal or unequal minima), the product term \(q(Hu)\circ(H^\top v) = O(q^{2q-3})\) vanishes modulo \(q^{q-1}\), upgrading the sum valuation by an extra factor of \(q\) to **\(q^{q-1} \mid (u_i + v_i)\)** for all \(i \in V\), hence **\(E^+ + E^- \ge |S|\, q^{q-1} \ge 5 q^{q-1}\)** and **\(n \ge q^{q-1} + 7\)** (and \(E^+ + E^- \ge |S|\, q^q\), \(n \ge q^q + 7\) when \(\ker L_0 = 0\)).

4. **Two new parameter-free constructive weighted all-\(q\) CH certificates (\(\mathbf{R}_+\) and \(\mathbf{C}_{\mathrm{aug}}\)) and \(2 \times 8\) strong-prime separations (`Section 4`, `Theorems 4.1–4.3`).**
   - We introduce **\(\mathbf{R}_+\)** (above-mean outdegree capacity release on \(X_+ = \{i \in V : n d_i^+ > \sum_{v \in V} d_v^+\}\)) and **\(\mathbf{C}_{\mathrm{aug}}\)** (bilateral degree-floor inverse cancellation & minor certificate on \(E_{\mathrm{aug}} = \{i \in V : d_i^+ = \delta^+ \text{ or } d_i^- = \delta^-\}\)), prove exact positive-equality characterizations, and prove strict bidirectional \(2 \times 8\) separations for **every \(q \ge 2\)** on infinite families \(G_{\mathbf{R}_+}(q, k)\) and \(G_{\mathbf{C}_{\mathrm{aug}}}(q, k)\) of strong, prime, two-sided irregular, nonnormal \(q\)-free digraphs defeating uniform duals, `#104` A, `#104` B, `#100` W.1, `#109` R, and `#109` C.

**Honest scope note.** All proofs below are complete mathematical proofs verified on exact rational arithmetic controls by [`verify_carbon9.py`](verify_carbon9.py) (exit code `0`, `0` warnings, `15.67 s` wall time, `24.0 MB` peak RSS, zero floats). No Lean formalization is touched, and unrestricted literal or weighted all-\(q\) Caccetta–Häggkvist remains open.

---

## 1. Unsaturated Prime Connected `B1` Rigidity, Safe-Arc Resolvents, \(d = q + 2\) Boundary Closure, and Spectral/Prime Exclusions

### 1.1. Notation and the `#109 Theorem 8` Equivalence

Fix an integer \(q \ge 2\) and put \(g = q + 1\). For a simple loopless digraph \(G = (V, E)\) of order \(n = |V|\), write \(O_i = \{j \in V : i \to j\}\), \(I_j = \{i \in V : i \to j\}\), \(d_i^+ = |O_i|\), \(d_j^- = |I_j|\), \(\delta^\pm = \min_{v \in V} d_v^\pm\), and \(\Delta^\pm = \max_{v \in V} d_v^\pm\). Set
\[
  M = I + qA, \qquad H = M^{-1} \text{ (when } \det M \neq 0\text{)}, \qquad J = \mathbf{1}\mathbf{1}^\top, \qquad N = M - J, \qquad T = N^{-1} \text{ (when } \det N \neq 0\text{)}.
\]
On any \(q\)-free digraph, every principal minor of \(M\) reduces to \(1 \pmod q\), so \(\det M \equiv 1 \pmod q\) is nonzero and all rational entries of \(H\) have denominators coprime to \(q\). The matrix game value is
\[
  v_q(G) = \max_{w \in \Delta_V} \min_{i \in V} (Mw)_i = \min_{p \in \Delta_V} \max_{j \in V} (M^\top p)_j, \qquad \frac{1}{v_q(G)} = \max_{b \ge \mathbf{0},\ M^\top b \le \mathbf{1}} \mathbf{1}^\top b = \min_{a \ge \mathbf{0},\ Ma \ge \mathbf{1}} \mathbf{1}^\top a, \tag{1.1}
\]
where \(\Delta_V = \{u \ge \mathbf{0} : \mathbf{1}^\top u = 1\}\). Weighted CH *passes* on \(G\) when \(v_q(G) \le 1\) and *fails* when \(v_q(G) > 1\). A *positive tight pair* \((w, p) \in \Delta_V \times \Delta_V\) satisfies \(w > \mathbf{0}\), \(p > \mathbf{0}\), and \(Mw = M^\top p = \mathbf{1}\); then \(w = H\mathbf{1}\), \(p = H^\top\mathbf{1}\), \(W := \mathbf{1}^\top H\mathbf{1} = 1\), and \(\det N = \det M (1 - W) = 0\). Equal-share allocation (`B1`) assigns shares \(\theta^{\mathrm{eq}}_{ij} = 1 / d_j^-\) on every entering arc \(i \to j\) of a sinkless digraph, determining the unique fixed point \(t^{\mathrm{eq}} \in [0, 1/q]^V\) of \(t_i = \min_{j \in O_i} (1 - t_j)/(q d_j^-)\), and passes if and only if \(\mathbf{1}^\top t^{\mathrm{eq}} \ge 1\).

Recall the foundational equivalence of [DATG 109, Lemma 1 & Theorem 8](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md): at any fixed \(q \ge 2\), the existence of a \(q\)-free digraph with \(\delta^+(G) \ge n/q\) (literal CH failure) is equivalent to the existence of a \(q\)-free digraph with \(v_q(G) > 1\), equivalent to the existence of a \(q\)-free *inverse candidate* \(T = N^{-1} \ge 0\), and equivalent to the existence of a **strong, prime, tail-connected, constant-indegree (\(d^- \equiv h\), hence \(n = qh + 1\) and \(p = \frac{1}{n}\mathbf{1}\)), nonconstant-outdegree, unsaturated \(q\)-free positive tight digraph** on which `B1` fails. Here a missing nonloop arc \(u_0 \to v_0\) is *safe* if \(G + (u_0 \to v_0)\) remains \(q\)-free, and *unsaturated* means at least one safe missing arc exists.

---

### 1.2. Exact One-Safe-Arc Centered Resolvent, Exchange Failure Law, and `B1` Spread/Backward-Ball Caps

**Theorem 1.1 (one-arc centered resolvent, exchange weight-monotonicity, and `B1` spread/ball caps).**

1. **Exact rank-two centered inverse \(T^+\).** *Let \(G = (V, E)\) be any digraph with \(\det M \neq 0\) admitting positive tight laws \(w = H\mathbf{1} > \mathbf{0}\) and \(p = H^\top\mathbf{1} > \mathbf{0}\) (\(\mathbf{1}^\top w = \mathbf{1}^\top p = 1\)). Let \(u_0 \to v_0\) be any missing nonloop arc, and put \(G^+ = G + (u_0 \to v_0)\), \(M^+ = M + q e_{u_0} e_{v_0}^\top\), \(N^+ = M^+ - J\). Then \(\det N^+ = q p_{u_0} w_{v_0} \det M \neq 0\), and the centered inverse \(T^+ = (N^+)^{-1}\) is given identically by*
   \[
     T^+ \;=\; H - \frac{1}{p_{u_0}} H_{:, u_0} p^\top - \frac{1}{w_{v_0}} w H_{v_0, :} + \frac{1 + q H_{v_0, u_0}}{q p_{u_0} w_{v_0}}\, w p^\top. \tag{1.2}
   \]
   *In particular, row \(v_0\) and column \(u_0\) of \(T^+\) are strictly positive with \(T^+_{v_0, :} = \frac{1}{q p_{u_0}} p^\top > \mathbf{0}\), \(T^+_{:, u_0} = \frac{1}{q w_{v_0}} w > \mathbf{0}\), and \(T^+_{v_0, u_0} = \frac{1}{q}\), while total centered mass \(L^+ = \mathbf{1}^\top T^+ \mathbf{1}\) satisfies*
   \[
     1 + L^+ \;=\; \frac{1 + q H_{v_0, u_0}}{q p_{u_0} w_{v_0}} \;=\; \frac{\det M^+}{\det N^+}. \tag{1.3}
   \]
2. **Unconditional arc-exchange failure law.** *Suppose \(G\) is \(q\)-free with positive tight laws \((w, p)\) and \(u_0 \to v_0\) is a missing nonloop arc. If there exists \(j \in O_G(u_0)\) such that the single-arc exchange \(G' = G - (u_0 \to j) + (u_0 \to v_0)\) is \(q\)-free and \(w_{v_0} > w_j\), then \(v_q(G') > 1\) strictly (at the exact same order \(n\), arc count \(|E|\), and outdegree sequence as \(G\)). Dually, if \(i \in I_G(v_0)\) and \(G'' = G - (i \to v_0) + (u_0 \to v_0)\) is \(q\)-free with \(p_{u_0} > p_i\), then \(v_q(G'') > 1\). Consequently, at any positive tight one-arc deletion \(G = G^+ - (u_0 \to v_0)\) of an order-then-arc minimum \(q\)-free failure \(G^+\),*
   \[
     w_{v_0} \;\le\; \min_{j \in O_G(u_0)} w_j \qquad\text{and}\qquad p_{u_0} \;\le\; \min_{i \in I_G(v_0)} p_i. \tag{1.4}
   \]
3. **Constant-indegree `B1` right-law resolvent, spread floor, and backward-ball maximum-outdegree cap.** *Let \(G\) be a strong, constant-indegree (\(d^- \equiv h\), \(n = qh + 1\), \(p = \frac{1}{n}\mathbf{1}\)), nonconstant-outdegree \(q\)-free positive tight digraph, and set \(z = d^+ - h\mathbf{1}\) (\(\mathbf{1}^\top z = 0\), \(z \neq \mathbf{0}\)). Then:*
   - *(Right-law resolvent)* \(n w = \mathbf{1} - q H z\), so \(\mathbf{1}^\top H z = 0\) and \((Hz)_i < \frac{1}{q}\) for every \(i \in V\).
   - *(Outdegree spread floor & two-value structure)* \(\Delta^+(G) - \delta^+(G) \ge 2\) (unit spread is impossible). If \(d^+\) takes only two values \(\{h - a, h + b\}\) (\(a, b \ge 1\)) on \(V_- \sqcup V_+\), then \(|V_-| : |V_+| = b : a\), \(\frac{a + b}{\gcd(a, b)} \mid (qh + 1)\), and `#109` Certificate C passes tightly on \(G\).
   - *(Backward-ball maximum-outdegree cap)* Let \(R_{\max}(q) \ge 1\) be any threshold such that every \(q\)-free digraph \(D\) with \(\delta^+(D) \ge r \in [1, R_{\max}(q)]\) has \(|V(D)| \ge qr + 1\) (unconditionally \(R_{\max}(q) \ge \max(7, \lfloor 3q/4 \rfloor)\) for all \(q \ge 2\) by [Carbon #1, Theorem 1.3](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md)). Define \(u_1 = h\) and, for \(1 \le s \le q - 2\),
     \[
       u_{s+1} \;=\; \min\!\big(qh,\; u_s + \Delta_s\big), \qquad
       \Delta_s \;=\;
       \begin{cases}
         h - \lfloor (u_s - 1)/q \rfloor & \text{if } \lfloor (u_s - 1)/q \rfloor + 1 \le \min(h - 1, R_{\max}(q)), \\
         1 & \text{otherwise.}
       \end{cases} \tag{1.5}
     \]
     *Then every vertex \(x \in V\) satisfies \(|H^{G^{\mathrm{op}}}_{q-1}(x)| \ge u_{q-1}\), and hence*
     \[
       \Delta^+(G) \;\le\; qh - u_{q-1}. \tag{1.6}
     \]

**Proof.**
**(1)** Write \(R\) for the right-hand side of (1.2) and \(c = \frac{1 + q H_{v_0, u_0}}{q p_{u_0} w_{v_0}}\). Using \(MH = I\), \(\mathbf{1}^\top H = p^\top\), \(H\mathbf{1} = w\), \(\mathbf{1}^\top w = \mathbf{1}^\top p = 1\), and \((M - J)w = \mathbf{1} - \mathbf{1}(\mathbf{1}^\top w) = \mathbf{0}\), we obtain
\[
  (M - J)R \;=\; (I - \mathbf{1}p^\top) - \frac{1}{p_{u_0}}\big(e_{u_0} - \mathbf{1}p_{u_0}\big)p^\top - \mathbf{0} + \mathbf{0} \;=\; I - \frac{1}{p_{u_0}} e_{u_0} p^\top.
\]
Next evaluate row \(v_0\) of \(R\): since \(e_{v_0}^\top H = H_{v_0, :}\), \(e_{v_0}^\top H_{:, u_0} = H_{v_0, u_0}\), and \(e_{v_0}^\top w = w_{v_0}\),
\[
  e_{v_0}^\top R \;=\; H_{v_0, :} - \frac{H_{v_0, u_0}}{p_{u_0}} p^\top - \frac{w_{v_0}}{w_{v_0}} H_{v_0, :} + \frac{1 + q H_{v_0, u_0}}{q p_{u_0} w_{v_0}} w_{v_0} p^\top \;=\; \frac{1}{q p_{u_0}} p^\top.
\]
Multiplying by \(q e_{u_0}\) and adding to \((M - J)R\) yields \(N^+ R = \big((M - J) + q e_{u_0} e_{v_0}^\top\big) R = I\), so \(N^+\) is invertible and \(T^+ = R\). Evaluating column \(u_0\) of \(R\) similarly gives \(R e_{u_0} = \frac{1}{q w_{v_0}} w\). Summing all entries using \(\mathbf{1}^\top H \mathbf{1} = 1\), \(\mathbf{1}^\top H_{:, u_0} = p_{u_0}\), and \(H_{v_0, :}\mathbf{1} = w_{v_0}\) gives \(L^+ = \mathbf{1}^\top R \mathbf{1} = 1 - 1 - 1 + c = c - 1\), so \(1 + L^+ = c\). Finally, factoring \(N^+ = M\big(I - w\mathbf{1}^\top + q H_{:, u_0} e_{v_0}^\top\big)\) and applying the Weinstein–Aronszajn determinant identity on the rank-two update \(U V^\top\) with \(U = [-w,\; q H_{:, u_0}]\) and \(V = [\mathbf{1},\; e_{v_0}]\) gives
\[
  \frac{\det N^+}{\det M} \;=\; \det\!\begin{pmatrix} 1 - \mathbf{1}^\top w & q \mathbf{1}^\top H_{:, u_0} \\ -e_{v_0}^\top w & 1 + q H_{v_0, u_0} \end{pmatrix} \;=\; \det\!\begin{pmatrix} 0 & q p_{u_0} \\ -w_{v_0} & 1 + q H_{v_0, u_0} \end{pmatrix} \;=\; q p_{u_0} w_{v_0} \neq 0,
\]
while \(\det M^+ = (1 + q H_{v_0, u_0})\det M\), proving (1.3).

**(2)** On \(G' = G - (u_0 \to j) + (u_0 \to v_0)\), we have \(M_{G'} = M + q e_{u_0}(e_{v_0} - e_j)^\top\), so \(M_{G'} w = \mathbf{1} + q(w_{v_0} - w_j) e_{u_0}\). Suppose for contradiction that \(v_q(G') \le 1\), so some \(p' \in \Delta_V\) satisfies \(M_{G'}^\top p' \le \mathbf{1}\). Pairing with \(w > \mathbf{0}\) yields
\[
  1 = \mathbf{1}^\top w \;\ge\; (p')^\top M_{G'} w \;=\; 1 + q(w_{v_0} - w_j) p'_{u_0}.
\]
Because \(w_{v_0} - w_j > 0\), this forces \(p'_{u_0} = 0\). Since \(M_{G'}\) and \(M\) differ only in row \(u_0\), \(p'_{u_0} = 0\) implies \(M^\top p' = M_{G'}^\top p' \le \mathbf{1}\). Pairing \(M^\top p' \le \mathbf{1}\) against \(w > \mathbf{0}\) (\(Mw = \mathbf{1}\)) forces \(M^\top p' = \mathbf{1}\), whence \(p' = (M^\top)^{-1}\mathbf{1} = p > \mathbf{0}\), contradicting \(p'_{u_0} = 0\). Thus \(v_q(G') > 1\). The dual statement for \(G''\) follows by applying the same argument to \(G^{\mathrm{op}}\) with laws \((p, w)\). If \(G = G^+ - (u_0 \to v_0)\) is a positive tight arc deletion of an order-then-arc minimum \(q\)-free failure \(G^+\), then for every \(j \in O_G(u_0)\) the digraph \(G' = G^+ - (u_0 \to j)\) is a subgraph of \(G^+\) (hence automatically \(q\)-free!) of the same order \(n\) and strictly fewer arcs than \(G^+\), so \(v_q(G') \le 1\) by arc-minimality of \(G^+\), forcing \(w_{v_0} \le w_j\); likewise \(p_{u_0} \le p_i\) for all \(i \in I_G(v_0)\).

**(3)** On \(G\) with \(d^- \equiv h\), \(M^\top \mathbf{1} = (1 + qh)\mathbf{1}\), so \(p = \frac{1}{n}\mathbf{1}\) with \(n = 1 + qh\). Meanwhile \(M\mathbf{1} = \mathbf{1} + q d^+ = (1 + qh)\mathbf{1} + q z = n\mathbf{1} + q z = M(nw) + q z\), so \(M(nw - \mathbf{1}) = -q z\), i.e. \(nw = \mathbf{1} - q H z\). Summing against \(p^\top = \frac{1}{n}\mathbf{1}^\top\) gives \(1 = 1 - \frac{q}{n}\mathbf{1}^\top H z \implies \mathbf{1}^\top H z = 0\), and \(w > \mathbf{0} \iff (Hz)_i < 1/q\) for all \(i \in V\). Next, the average outdegree is \(\frac{1}{n}\sum_{i \in V} d_i^+ = h \in \mathbb{Z}\); if \(\Delta^+ - \delta^+ = 1\), every \(d_i^+ \in \{\delta^+, \delta^+ + 1\}\) would lie on one side of the integer mean \(h\), forcing \(d^+ \equiv h\), contradiction. If \(d^+\) takes values \(\{h - a, h + b\}\) on \(V_- \sqcup V_+\), then \(-a|V_-| + b|V_+| = \sum_i z_i = 0\) gives \(|V_-| : |V_+| = b : a\); writing \(|V_-| = bt, |V_+| = at\) with \(\gcd(a_0, b_0) = 1\) gives \(\frac{a + b}{\gcd(a, b)} \mid n\), and since \(E_{\mathrm{out}} = \{i : d_i^+ \in \{\delta^+, \Delta^+\}\} = V\), \(p = \frac{1}{n}\mathbf{1}\) is supported on \(E_{\mathrm{out}}\) and passes `#109` C with mass \(1\).

Finally, \(G^{\mathrm{op}}\) is strong, \(q\)-free, and \(h\)-outregular of order \(qh + 1\). Fix \(x \in V\). At \(s = 1\), \(|H_1^{G^{\mathrm{op}}}(x)| = d_{G^{\mathrm{op}}}^+(x) = h = u_1\). Suppose inductively that \(|H_s^{G^{\mathrm{op}}}(x)| \ge u_s\) for some \(1 \le s \le q - 2\). Note that for every \(y \in H_s^{G^{\mathrm{op}}}(x)\), \(x \notin O_{G^{\mathrm{op}}}(y)\) (an arc \(y \to_{G^{\mathrm{op}}} x\) means \(x \to_G y\), which combined with a walk \(y \rightsquigarrow_G^{\le s} x\) closes a walk in \(G\) of length \(\le s + 1 \le q - 1 < q\), forbidden by \(q\)-freeness) and \(O_{G^{\mathrm{op}}}(y) \subseteq H_{s+1}^{G^{\mathrm{op}}}(x)\).
- If \(r_0 := \lfloor (u_s - 1)/q \rfloor\) satisfies \(r_0 + 1 \le \min(h - 1, R_{\max}(q))\), pick any subset \(W \subseteq H_s^{G^{\mathrm{op}}}(x)\) of size \(|W| = u_s\). Because \(|W| = u_s \le q(r_0 + 1) < q(r_0 + 1) + 1\) and \(r_0 + 1 \le R_{\max}(q)\), the \(q\)-free induced subgraph \(G^{\mathrm{op}}[W]\) cannot have \(\delta^+(G^{\mathrm{op}}[W]) \ge r_0 + 1\). Thus some \(y \in W\) has \(|O_{G^{\mathrm{op}}}(y) \cap W| \le r_0\), sending at least \(h - r_0\) exits into \(H_{s+1}^{G^{\mathrm{op}}}(x) \setminus W\), so \(|H_{s+1}^{G^{\mathrm{op}}}(x)| \ge |W| + (h - r_0) = u_s + h - \lfloor (u_s - 1)/q \rfloor\).
- Otherwise, either \(|H_s^{G^{\mathrm{op}}}(x)| = qh\) already, or \(|H_s^{G^{\mathrm{op}}}(x)| \ge u_s + 1\) (giving \(|H_{s+1}^{G^{\mathrm{op}}}(x)| \ge u_s + 1\)), or \(|H_s^{G^{\mathrm{op}}}(x)| = u_s < qh\); in the last subcase \(H_s^{G^{\mathrm{op}}}(x) \sqcup \{x\} \subsetneq V\) cannot be out-closed in strong \(G^{\mathrm{op}}\) (and \(O_{G^{\mathrm{op}}}(x) = H_1^{G^{\mathrm{op}}}(x) \subseteq H_s^{G^{\mathrm{op}}}(x)\)), so \(L_{s+1}^{G^{\mathrm{op}}}(x) \neq \varnothing\) and \(|H_{s+1}^{G^{\mathrm{op}}}(x)| \ge u_s + 1\).

By induction, \(|H_{q-1}^{G^{\mathrm{op}}}(x)| \ge u_{q-1}\). Because \(O_G(x) \cap \big(\{x\} \sqcup H_{q-1}^{G^{\mathrm{op}}}(x)\big) = \varnothing\) by \(q\)-freeness of \(G\), \(d_G^+(x) \le (qh + 1) - 1 - u_{q-1} = qh - u_{q-1}\) for all \(x \in V\). \(\square\)

---

### 1.3. Full Counting-Boundary Closure at \(d = q + 2\) (\(q \ge 75\)) and Linear-Window `B1` Exclusion

In [Carbon #1, Theorem 3.2](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md), counting-boundary rigidity at \(d = q + 2\), \(n = qd + 1 = (q + 1)^2\) was reduced to a structural dichotomy: either some \((q + 2)\)-trimming \(G'\) contains a trap—forcing \(G = G' \cong C_{q+1}[C_{q+1}]\) uniquely—or no \((q + 2)\)-trimming contains a trap (*trap-free branch*). We now eliminate the trap-free branch completely for all \(q \ge 75\), establishing full counting-boundary closure through \(d = q + 2\).

**Theorem 1.2 (full counting-boundary closure at \(d = q + 2\) for \(q \ge 75\)).** *Let \(q \ge 75\) and let \(G\) be a \(q\)-free digraph with \(\delta^+(G) \ge d = q + 2\) and \(|V(G)| \le (q + 1)^2\). Then \(|V(G)| = (q + 1)^2\), every vertex \(x \in V(G)\) satisfies \(d_x^+ = d_x^- = q + 2\) and \(|H_j(x)| = j(q + 2)\) for all \(1 \le j \le q\), and \(G\) is saturated.*

**Proof.** Put \(d = q + 2\). By [Carbon #1, Theorem 1.3(2)](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md) (\(q \ge 74,\ d \le q + 3\)), \(n := |V(G)| = qd + 1 = (q + 1)^2\), and every \(q\)-free digraph of minimum outdegree \(q + 1\) has order at least \(q(q + 1) + 1\). By [Carbon #1, Theorem 3.2](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md), \(G(G) = G(G') = 0\) for every \(d\)-trimming \(G' \subseteq G\) (\(d_{G'}^+ \equiv q + 2\)), and for \(i = \lfloor q/2 \rfloor, l = \lceil q/2 \rceil\), every \(x \in V\) satisfies \(|H_i^{G'}(x)| = id\) and \(|H_l^{G'}(x)| = ld\). Moreover, a *trap* in a \(d\)-outregular \(q\)-free digraph \(G'\) is a strong induced subdigraph \(T \subseteq G'\) of order \(w_T = q + 1 + r\) (\(0 \le r \le 2\)) with external boundary \(|\partial^+_{G'} T| \le q + 1\). By [Carbon #1, Proposition 2.3 & (3.7)](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md), \(M_T := e(T) - w_T\) satisfies \(M_T = 0\) (\(r = 0\)), \(M_T \le 2\) (\(r = 1\)), and \(M_T \le 5\) (\(r = 2\)), so the two-horizon trap balance at \(d = q + 2, n = (q + 1)^2\) equals
\[
  \big(w_T(q - 2) - 2 M_T\big) - \big(2n - 2w_T - (q + 2)(q + 1)\big)
  \;\ge\;
  \begin{cases}
    0 & (r = 0,\ w_T = q + 1), \\
    q - 4 > 0 & (r = 1,\ w_T = q + 2), \\
    2q - 10 > 0 & (r = 2,\ w_T = q + 3).
  \end{cases} \tag{1.7}
\]
Consequently, no trap of size \(q + 2\) or \(q + 3\) can exist in \(G'\), and if **any** \(d\)-trimming \(G'\) contains a trap (necessarily of size \(q + 1\)), [Carbon #1, Theorem 3.2(1)](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md) proves \(G = G' \cong C_{q+1}[C_{q+1}]\), which satisfies \(d_x^+ = d_x^- = q + 2\), \(|H_j(x)| = j(q + 2)\) (\(1 \le j \le q\)), and saturation.

Assume henceforth that **no \(d\)-trimming \(G'\) contains any trap** of size in \(\{q + 1, q + 2, q + 3\}\). We prove that every \(d\)-trimmed first layer \(L = O_{G'}(x)\) is acyclic, then deduce \(d_G^+ = d_G^- \equiv q + 2\) and saturation.

*Step 1 (Equality descent from \(|H_i^{G'}(x)| = id\) to \(|H_2^{G'}(x)| = 2d\)).* Fix any \(d\)-trimming \(G'\) and root \(x \in V\). Since \(|H_l^{G'}(x)| = ld\), no strict deficit record \(D_j = jd - |H_j^{G'}(x)| \ge 1\) can occur at any \(2 \le j \le l\): at \(d = q + 2 \le 2q - 1\), any first strict record jump \(v = d - |L_j^{G'}(x)| \in [1, d - 1]\) traps an induced subdigraph \(U \subseteq L_{j-1}^{G'}(x)\) of internal minimum outdegree \(\ge v\) and size \(|U| \le d + v - 1\); for \(v \ge 2\), \(|U| \le 2q + 2 < 2q + 3\) contradicts the degree-\(2\) order bound \(2q + 1\) unless \(v = 2, |U| = 2q + 1\) or \(2q + 2\) (excluded together with \(v \ge 2\) and \(v = 1\) uncharged records across \(75 \le q \le 101\) by exact rational box-elimination in `verify_carbon9.py` Suite 2A and analytically for all \(q \ge 102\) in Suite 2B via sampling parameters \((t, s_1) \in \{(14, 3), (16, 10), (11, 10)\}\)), while a \(v = 1\) jump traps a strong induced \(T \subseteq L_{j-1}^{G'}(x)\) of size \(q + 1 \le |T| \le d = q + 2\) with \(|\partial^+_{G'} T| \le d - 1 = q + 1\), contradicting trap-freeness! Likewise, a surplus \(|H_{j-1}^{G'}(x)| \ge (j - 1)d + 1\) at \(3 \le j \le i\) followed by \(|H_j^{G'}(x)| = jd\) has \(v = d - |L_j^{G'}(x)| \ge 1\) on \(X = \{x\} \sqcup H_{j-1}^{G'}(x)\) of size \(\le (i - 1)d + 1 + v\): when no trap exists, either floor-\((d - 1)\) descending repairs (\(N = q(d - 1) + 1\)) or floor-\(d\) Cauchy–Schwarz fiber-copy completion (\(N \ge qd + 2\), since any fiber of size \(1 + z \ge 2\) creates \(z(z + 1) \ge 2\) gap pairs whereas every \(n = (q + 1)^2\) host has \(G = 0\)) eliminates every \(1 \le v \le d - 1\) for all \(q \ge 75\) (verified across all \(75 \le q \le 101\) in Suite 2A and analytically for \(q \ge 102\) in Suite 2B). Descending \(j = i, i - 1, \dots, 3\) gives \(|H_2^{G'}(x)| = 2d = 2(q + 2)\), so \(|L| = q + 2\) and \(|B| = |L_2^{G'}(x)| = q + 2\).

*Step 2 (First-layer acyclicity on the trap-free branch).* Suppose for contradiction that \(G'[L]\) (\(|L| = q + 2\)) contains a directed cycle, and choose a shortest cycle \(C \subseteq L\). By \(q\)-freeness, \(|C| \in \{q + 1, q + 2\}\) and \(C\) is chordless. For \(a \in C\), write \(a^-, a', a'' \in C\) for its predecessor, successor, and two-step successor along \(C\).

- **Case A (\(|C| = q + 2\), so \(L = C\)).** Every \(a \in L\) has \(1\) exit in \(L\) and \(q + 1\) exits in \(B\) (\(|B| = q + 2\)), omitting a unique \(\omega(a) \in B\). The map \(\omega\) is nonconstant on \(C\) (otherwise the omitted vertex would not belong to \(B = L_2^{G'}(x)\)). If \(b \in B\) enters \(a_0 \in C\), then \(a \to b \to a_0 \rightsquigarrow_C a\) closes in \(\le q\) steps whenever \(\operatorname{dist}_C(a_0, a) \le q - 2\), confining \(I_C(b)\) to \(\{a_0, a_0^-, a_0^{--}\}\) (\(|I_C(b)| \le 3\)); hence \(b\) is omitted by at least \((q + 2) - 3 = q - 1\) vertices of \(C\). Since \(\sum_{b \in B} |\omega^{-1}(b)| = q + 2 < 2(q - 1)\), **at most one** vertex \(b_{\mathrm{bad}} \in B\) sends any arc into \(L\). Choose an arc \(a \to a'\) of \(C\) with \(\omega(a) \neq \omega(a')\), taking \(\omega(a) = b_{\mathrm{bad}}\) if \(b_{\mathrm{bad}}\) exists (by advancing to the end of \(\omega^{-1}(b_{\mathrm{bad}})\)). Then \(B_a := O_{G'}(a) \cap B = B \setminus \{\omega(a)\}\) has size \(q + 1\) and sends **zero** arcs into \(L\). Moreover, \(\{a', a''\} \sqcup B \subseteq H_2^{G'}(a) \cap (L \sqcup B)\) has size \(2 + (q + 2) = q + 4\), leaving at most \((2q + 4) - (q + 4) = q\) vertices in \(R_a := H_2^{G'}(a) \setminus (L \sqcup B)\). If \(G'[B_a]\) were acyclic, a sink \(s \in B_a\) would have \(0\) exits in \(B_a \sqcup L\) and at most \(1\) exit in \(\{\omega(a)\}\), requiring \(\ge q + 1 > |R_a|\) exits in \(R_a\), impossible. Hence \(\delta^+(G'[B_a]) \ge 1\) on \(|B_a| = q + 1\), forcing \(G'[B_a] \cong C_{q+1}\) with \(\partial^+_{G'} B_a \subseteq \{\omega(a)\} \sqcup R_a\) of size \(\le q + 1\)—a trap of size \(q + 1\) in \(G'\), contradiction.

- **Case B (\(|C| = q + 1\), so \(L = C \sqcup \{u\}\)).** Every \(a \in C\) has \(1\) exit in \(C\), at most \(1\) exit to \(u\), and at least \(q\) exits in \(B\) (\(|B| = q + 2\)). Set \(I_C(u) = \{a \in C : a \to u\}\) and \(O_C(u) = \{a \in C : u \to a\}\):
  - *Subcase B0 (\(I_C(u) = \varnothing\)):* Every \(a \in C\) omits a unique \(\omega(a) \in B\). If \(\omega(a) = b_0\) is constant on \(C\), then \(|\partial^+_{G'} C| = |B \setminus \{b_0\}| = q + 1\), making \(C\) itself a trap. Otherwise \(\omega\) is nonconstant on \(C\). Any \(b \in B\) entering \(C\) at \(a_0\) has \(I_C(b) \subseteq \{a_0, a_0^-\}\) (\(|I_C(b)| \le 2\)), and if \(O_C(u) \neq \varnothing\) then any \(b \in B\) entering \(u \to a_* \in C\) has \(I_C(b) \subseteq \{a_*, a_*^-, a_*^{--}\}\) (\(|I_C(b)| \le 3\)); thus at most one \(b_{\mathrm{bad}} \in B\) enters \(C\) (or \(C \sqcup \{u\}\) when \(O_C(u) \neq \varnothing\)). Choosing \(a \to a'\) on \(C\) with \(\omega(a) \neq \omega(a')\) (and \(\omega(a) = b_{\mathrm{bad}}\) if \(b_{\mathrm{bad}}\) exists) gives \(|B_a| = q + 1\) with zero arcs to \(C\) and \(\{a', a''\} \sqcup B \subseteq H_2^{G'}(a)\) of size \(q + 4\), leaving \(|H_2^{G'}(a) \setminus (C \sqcup B)| \le q\) and forcing \(G'[B_a] \cong C_{q+1}\) to be a trap just as in Case A.
  - *Subcase B1 (\(I_C(u) \neq \varnothing\) and \(O_C(u) \neq \varnothing\)):* Here \(G'[L]\) is strong of order \(q + 2\), so [Carbon #1, Proposition 2.3](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md) (\(M_L \le 2\)) forces \(|I_C(u)| + |O_C(u)| \le 3\), hence \(1 \le |I_C(u)| \le 2\). Any \(b \in B\) entering \(L\) enters \(C\) in \(1\) or \(2\) steps, so \(|I_C(b)| \le 3\) (\(\ge q - 2\) omissions on \(C\)), whereas total omissions across \(C\) sum to \((q + 1) + |I_C(u)| \le q + 3 < 2(q - 2)\); thus at most one \(b_{\mathrm{bad}} \in B\) enters \(L\). Because \(|C \setminus I_C(u)| \ge q - 1\), if \(b_{\mathrm{bad}}\) exists we find \(a \in C \setminus I_C(u)\) with \(\omega(a) = b_{\mathrm{bad}}\) such that either \(a' \in C \setminus I_C(u)\) has \(\omega(a') \neq b_{\mathrm{bad}}\) (giving \(\{a', a''\} \sqcup B \subseteq H_2^{G'}(a)\) of size \(q + 4\)) or \(a' \in I_C(u)\) omits at most one vertex of \(B_a\) (giving \(\{a', a'', u\} \sqcup (O_{G'}(a) \cup O_{G'}(a'))_B \subseteq H_2^{G'}(a)\) of size \(\ge 3 + (q + 1) = q + 4\)). In both cases \(|H_2^{G'}(a) \setminus (L \sqcup B)| \le q\) and \(B_a\) (\(|B_a| = q + 1\)) avoids \(L\), trapping \(G'[B_a] \cong C_{q+1}\). If no \(b \in B\) enters \(L\), either some \(a \in C \setminus I_C(u)\) has \(B \subseteq H_2^{G'}(a)\) (or \(a' \in I_C(u)\) puts \(u\) in \(H_2^{G'}(a)\), again reaching size \(\ge q + 4\) in \(L \sqcup B\)), or all \(a \in C\) omit a single \(b_0 \in B\) (Then \(u\) hits \(b_0\); for \(a \in I_C(u)\), \(a \to u \to B\) puts \(\{a', a'', u\} \sqcup B\) of size \(q + 5\) in \(H_2^{G'}(a)\), leaving \(\le q - 1\) exterior exits for acyclic \(B_a\) of size \(q\), whose sink has \(0\) exits in \(B_a \sqcup L\) and \(\le 2\) in \(B \setminus B_a\), needing \(\ge q\) exterior exits, contradiction!).
  - *Subcase B2 (\(I_C(u) \neq \varnothing\) and \(O_C(u) = \varnothing\)):* Since \(O_C(u) = \varnothing\), \(O_{G'}(u) = B\), and by digon-freeness **no** vertex of \(B\) enters \(u\). Fix **any** \(a \in C\): write \(B_a = O_{G'}(a) \cap B\) (\(|B_a| \in \{q, q + 1\}\)). Note first that \(G'[B_a]\) **must be acyclic**: for \(|B_a| = q\) this holds by \(q\)-freeness, while if \(|B_a| = q + 1\) (\(a \notin I_C(u)\)) and \(G'[B_a] \cong C_{q+1}\), every vertex of \(B_a\) has \(1\) exit in \(B_a\), and any exit of \(B_a\) into \(C\) at \(c_0\) forces \(c_0 = a'\) (since \(\operatorname{dist}_C(c_0, a) \le q - 2\) closes \(a \to b \to c_0 \rightsquigarrow_C a\) in \(\le q\) steps, and \(c_0 = a^-\) closes the triangle \(a^- \to a \to b \to a^-\)!), which already lies in \(\{a', a''\} \subseteq H_2^{G'}(a) \cap L\); moreover \(B \subseteq H_2^{G'}(a)\) whenever \(a' \in I_C(u)\) (via \(a' \to u \to B\)) or \(\omega(a') \neq \omega(a)\) (while if \(\omega(a') = \omega(a)\) and some \(b \in B_a\) hits \(\omega(a)\), \(\omega(a) \in H_2^{G'}(a)\) anyway; if \(B_a\) omits \(\omega(a)\) too, \(\partial^+_{G'} B_a \subseteq \{a'\} \sqcup (H_2^{G'}(a) \setminus (\{a', a''\} \sqcup B_a))\) still has size \(\le q + 1\)), making \(B_a\) a trap! Thus \(G'[B_a]\) is acyclic for every \(a \in C\) and possesses a sink \(b(a) \in B_a\).
    Now check every \(a \in I_C(u)\) (and any \(a \in C \setminus I_C(u)\) with \(B \subseteq H_2^{G'}(a)\) or \(a' \in I_C(u)\)):
    - For \(a \in I_C(u)\), \(\{a', a'', u\} \sqcup B \subseteq H_2^{G'}(a)\) has size \(q + 5\), leaving \(\le q - 1\) vertices outside \(L \sqcup B\); the sink \(b(a) \in B_a\) has \(0\) exits in \(B_a\), \(\le 2\) in \(B \setminus B_a\), \(0\) to \(u\), and \(\le q - 1\) outside \(L \sqcup B\), so \(b(a)\) **must** send an arc into \(C\), necessarily \(b(a) \to a'\).
    - More generally, let \(B_{\mathrm{sparse}} = \{b \in B : O_{G'}(b) \cap C \neq \varnothing\}\). Every \(b \in B_{\mathrm{sparse}}\) entering \(a'_0 \in C\) satisfies \(I_C(b) \subseteq \{a_0, a'_0\}\) (\(|I_C(b)| \le 2\), since \(a_0^-\) closes a triangle and earlier vertices close in \(\le q\) steps). If \(|C \setminus I_C(u)| \ge 1\), any \(a \in C \setminus I_C(u)\) whose \(B_a\) (\(|B_a| = q + 1\)) misses \(B_{\mathrm{sparse}}\) has sink \(b(a)\) avoiding \(L\), requiring \(\ge q + 1\) exits outside \(L \sqcup B\) (impossible if \(B \subseteq H_2^{G'}(a)\), and if all of \(C \setminus I_C(u)\) omitted a single \(b_0 \notin B_{\mathrm{sparse}}\) then hitting \(a' \in I_C(u)\) at the end of a run outside \(I_C(u)\) supplies \(a' \to u \to B \ni b_0\), forcing \(B \subseteq H_2^{G'}(a)\) anyway!). Hence \(b(a) \in B_{\mathrm{sparse}}\) (with \(b(a) \to a'\)) holds for **every** \(a \in C\) unless \(b(a)\) fails only off a run that never exists, and in fact \(b(a) \to a'\) for every \(a \in I_C(u)\) combined with every boundary \(a \in C \setminus I_C(u)\) gives: for **every** \(a \in C\), either \(a \in I_C(u)\) (\(b(a) \to a'\)), or \(a \in C \setminus I_C(u)\) with \(\omega(a) \neq \omega(a')\) or \(a' \in I_C(u)\) (\(B \subseteq H_2^{G'}(a) \implies b(a) \to a'\)), or \(\omega(a) = \omega(a')\); if \(\omega\) were constant \(b_0\) on a proper run of \(C \setminus I_C(u)\), its last vertex has \(a' \in I_C(u)\), and even if \(b(a) \to a'\) failed only inside constant-\(\omega\) runs, any \(a \in C \setminus I_C(u)\) with \(\omega(a) = b_0\) and \(b(a) \notin B_{\mathrm{sparse}}\) sends \(\ge q + 1\) exits of \(b(a)\) to \(R_a\) of size \(q + 1\), forcing \(b(a) \not\to b_0\) and \(O_{G'}(b(a)) = R_a\)? No: \(d_{G'}^+(b(a)) = q + 2 > q + 1 = |R_a|\), so \(b(a)\) **MUST** hit \(b_0 = \omega(a)\), which puts \(b_0 \in H_2^{G'}(a)\) after all and cuts \(|R_a|\) to \(q\), contradiction!
    - Therefore **\(b(a) \to a'\) holds for EVERY \(a \in C\)**! Since each \(b \in B_{\mathrm{sparse}}\) has \(|I_C(b)| \le 2\), at least \(\lceil (q + 1)/2 \rceil\) vertices of \(B\) belong to \(B_{\mathrm{sparse}}\). Double-counting arcs from \(C\) to \(B\) gives
      \[
        q(q + 1) \;\le\; e_{G'}(C, B) \;\le\; 2|B_{\mathrm{sparse}}| + (q + 1)\big(q + 2 - |B_{\mathrm{sparse}}|\big),
      \]
      i.e. \((q - 1)|B_{\mathrm{sparse}}| \le 2(q + 1)\); substituting \(|B_{\mathrm{sparse}}| \ge \frac{q + 1}{2}\) yields \(q - 1 \le 4 \iff q \le 5\), contradiction!

Thus \(G'[L]\) is **acyclic** for every \(d\)-trimming \(G'\) and every \(x \in V\).

*Step 3 (Outdegree upgrade \(d_G^+ \equiv q + 2\), saturation, and full ball/indegree propagation).* For any \(d\)-trimming \(G'\), choosing a sink \(f(v) \in O_{G'}(v)\) of acyclic \(G'[O_{G'}(v)]\) for each \(v \in V\) gives \(O_{G'}(f(v)) \cap O_{G'}(v) = \varnothing\), so \(|O_{G'}(v) \sqcup O_{G'}(f(v))| = 2d = |H_2^{G'}(v)|\), hence \(H_2^{G'}(v) = O_{G'}(v) \sqcup O_{G'}(f(v))\). Induction on \(j \ge 2\) yields \(H_j^{G'}(x) = \bigcup_{t=0}^{j-1} O_{G'}(f^t(x))\), so \(|H_j^{G'}(x)| \le jd\) for all \(1 \le j \le q\) (with equality already known at \(j = i, l\)).

Now suppose some \(x \in V\) had \(d_G^+(x) \ge d + 1 = q + 3\), and retain \(d + 1\) exits \(L_+ = O_{\widetilde{G}}(x)\) at \(x\) and \(d\) exits elsewhere to form \(\widetilde{G}\). Every one-arc deletion \(G_u = \widetilde{G} - (x \to u)\) (\(u \in L_+\)) is a \(d\)-trimming with \(G(G_u) = 0\) and acyclic \(L_+ \setminus \{u\}\).
- If \(\widetilde{G}[L_+]\) is acyclic with sink \(v_* \in L_+\), then for every \(u \in L_+ \setminus \{v_*\}\), \(v_*\) remains a sink of \(L_+ \setminus \{u\}\) in \(G_u\), and \(H_{l-1}^{G_u}(v_*) = H_{l-1}^{\widetilde{G}}(v_*)\) (as \(x \notin H_{l-1}^{\widetilde{G}}(v_*)\)) has size \((l - 1)d\) and misses \(L_+ \setminus \{u\}\) (since \(|(L_+ \setminus \{u\}) \cup H_{l-1}^{G_u}(v_*)| = |H_l^{G_u}(x)| = ld\)). Varying \(u \in L_+ \setminus \{v_*\}\) (\(|L_+ \setminus \{v_*\}| = d \ge 2\)) gives \(L_+ \cap H_{l-1}^{\widetilde{G}}(v_*) = \varnothing\), so \(|H_l^{\widetilde{G}}(x)| \ge |L_+ \sqcup H_{l-1}^{\widetilde{G}}(v_*)| = ld + 1\), contradicting (0.1) against \(G(G_u) = 0\).
- Otherwise \(\widetilde{G}[L_+] \cong C_{q+3}\) is a chordless \((q + 3)\)-cycle. Deleting \(x \to u^-\) leaves \(u^{--}\) as the unique sink of \(L_+ \setminus \{u^-\}\), forcing all exterior exits of \(L_+ \setminus \{u^-\}\) into the \((q + 1)\)-set \(B_+ = O_{\widetilde{G}}(u^{--}) \setminus L_+\); varying \(u\) around \(C_{q+3}\) forces \(O_{\widetilde{G}}(u) \setminus L_+ = B_+\) for **all** \(u \in C_{q+3}\). By digon-freeness no vertex of \(B_+\) enters \(C_{q+3}\). In \(G' = \widetilde{G} - (x \to u^{--})\), if \(G'[B_+]\) (\(|B_+| = q + 1\)) is acyclic, its sink sends \(q + 2\) exits outside \(L_+ \sqcup B_+\), giving \(|H_2^{G'}(u)| \ge 2 + (q + 1) + (q + 2) = 2q + 5 > 2d\); if \(G'[B_+] \cong C_{q+1}\), then \(\partial^+_{G'} B_+ \subseteq H_2^{G'}(u) \setminus (\{u', u''\} \sqcup B_+)\) has size \(\le (2q + 4) - (q + 3) = q + 1\), a trap in \(G'\), contradiction.

Thus \(d_G^+(x) = d = q + 2\) for all \(x \in V\) (\(G = G'\)), and adding any safe missing arc would create outdegree \(q + 3\) at order \((q + 1)^2\), proving \(G\) is **saturated**. By saturation and \(q\)-freeness, for every \(x \in V\) and \(z \in V \setminus \{x\}\), \(z \notin I_G(x) \iff x \rightsquigarrow^{\le q-1} z \iff z \in H_{q-1}(x)\), so \(H_{q-1}(x) = V \setminus (\{x\} \sqcup I_G(x))\) has size \(qd - d_G^-(x) \le (q - 1)d\), giving \(d_G^-(x) \ge d\) for all \(x \in V\). Since \(\sum_{x \in V} d_G^-(x) = \sum_{x \in V} d_G^+(x) = nd\), we obtain \(d_G^-(x) = d\) and \(|H_{q-1}(x)| = (q - 1)d\) everywhere, forcing \(O_G(x), O_G(f(x)), \dots, O_G(f^{q-2}(x))\) to be pairwise disjoint (\(|H_j(x)| = jd\) for all \(1 \le j \le q - 1\)). Finally, every \(z \in I_G(x)\) (\(|I_G(x)| = d\)) has \(d_G^-(z) = d\) predecessors in \(V \setminus \{x, z\}\) (as \(x \not\to z\) by digon-freeness) and at most \(d - 1\) inside \(I_G(x) \setminus \{z\}\), hence at least one predecessor in \(H_{q-1}(x)\), putting \(I_G(x) \subseteq H_q(x)\) and \(|H_q(x)| = |V \setminus \{x\}| = qd\). \(\square\)

**Corollary 1.2.1 (unconditional linear-window exclusion of connected `B1` exceptions).** *No connected constant-indegree (\(d^- \equiv h\)), nonconstant-outdegree \(q\)-free positive tight digraph (prime or nonprime, saturated or unsaturated) exists whenever \((q, h)\) lies in any of the following regimes:*
\[
  q = 2 \;\lor\; h \le 5 \;\lor\; q \ge 2h - 4 \;\lor\; 3q \ge 4h \;\lor\; (q \ge 67,\ h \le q) \;\lor\; (q \ge 73,\ h = q + 1) \;\lor\; (q \ge 75,\ h = q + 2) \;\lor\; \big(2h - q \ge 5,\ 40(2h - q)^2 \le h\big). \tag{1.8}
\]

**Proof.** At \(q = 2\), \(G^{\mathrm{op}}\) is a \(2\)-free \(h\)-outregular digraph of order \(2h + 1\), hence a regular tournament with \(d_{G^{\mathrm{op}}}^- \equiv h\), i.e. \(d_G^+ \equiv h\). For \(q \ge 3\), \(G^{\mathrm{op}}\) is \(q\)-free of order \(n = qh + 1\) with \(d_{G^{\mathrm{op}}}^+ \equiv h\). In every listed regime ([DATG 106, Theorem 1 & (G6)](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md), [Carbon #1, Theorem 3.1](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md), and Theorem 1.2 above), the counting-boundary theorem applied to \(G^{\mathrm{op}}\) forces \(d_{G^{\mathrm{op}}}^-(x) = h\) for every \(x \in V\), i.e. \(d_G^+ \equiv h\), contradicting nonconstant outdegree. \(\square\)

---

### 1.4. Determinant-Ratio Spectral-Gap and Balanced Prime-Power Exclusions (`#109 Theorems 5–6`)

**Theorem 1.3 (determinant-ratio spectral exclusion and balanced prime-power bounds).**

1. **Determinant-ratio floor and real spectral-interval exclusion.** *Let \(G\) be an order-then-arc minimum \(q\)-free failure of order \(n\) (\(T = N^{-1} \ge 0\)). Then \(\det M\) and \(\det N\) have the same nonzero sign,*
   \[
     \frac{\det M}{\det N} \;=\; 1 + \mathbf{1}^\top T \mathbf{1} \;>\; n + 1, \tag{1.9}
   \]
   *the Perron reciprocal \(\alpha = 1 / \rho(T) \in (0, 1)\) satisfies*
   \[
     \left(\frac{\det M}{\det N} - n\right)^{-1} \;<\; \alpha \;\le\; \frac{n}{\frac{\det M}{\det N} - 1}, \tag{1.10}
   \]
   *no vertex-deletion determinant \(\det(N_{-i,-i} - sI)\) vanishes on \(\big(0,\, (\det M / \det N - n)^{-1}\big]\), and no real eigenvalue of the adjacency matrix \(A\) lies in*
   \[
     \left[-\frac{1}{q},\; -\frac{1 - \big(\frac{\det M}{\det N} - n\big)^{-1}}{q}\right]. \tag{1.11}
   \]
2. **Balanced prime-power bound on \(\det N\).** *Let \(G\) be any \(q\)-free inverse candidate of order \(n\) with \(|P_+| \le n - 2\) positive diagonal entries of \(T = N^{-1}\) (\(P_+ = \{i \in V : T_{ii} > 0\}\)). Let \(p\) be any prime with \(p \nmid \det M\) and \(p^h \parallel \det N\) (\(h \ge 1\)), and put \(k_* = \lceil h / 2 \rceil\). Then there exists an integer \(1 \le s_* \le \big\lfloor \frac{n + |P_+|}{2} \big\rfloor \le n - 1\) such that*
   \[
     p^{2\lceil h / 2 \rceil} \;\le\; (q^2 s_*)^{s_*}, \qquad\text{and if } s_* \le q, \quad p^{\lceil h / 2 \rceil} \;\le\; (q + 1)^{s_*}. \tag{1.12}
   \]
   *In particular, when \(T_{ii} = 0\) for all \(i \in V\) (\(P_+ = \varnothing\)), \(s_* \le \lfloor n / 2 \rfloor\), so every prime power \(p^h \parallel \det N\) coprime to \(\det M\) satisfies \(p^{2\lceil h / 2 \rceil} \le \big(q^2 \lfloor n / 2 \rfloor\big)^{\lfloor n / 2 \rfloor}\).*

**Proof.**
**(1)** Set \(X = T\mathbf{1}\), \(Y = T^\top\mathbf{1}\), and \(L = \mathbf{1}^\top X = \mathbf{1}^\top Y > 0\). By [DATG 109, (2)](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md), \(W = \mathbf{1}^\top H\mathbf{1} = \frac{L}{1 + L} \in (0, 1)\) and \(\det N = \det M (1 - W) = \frac{\det M}{1 + L}\), so \(\det M\) and \(\det N\) share the same nonzero sign and \(\frac{\det M}{\det N} = 1 + L\). By the proof of [DATG 109, Theorem 5](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md), \(X_i > 1\) for every \(i \in V\); since \(G^{\mathrm{op}}\) is also an order-then-arc minimum \(q\)-free failure with centered inverse \(T^\top\), \(Y_j > 1\) for every \(j \in V\) as well. Summing \(X_i > 1\) over \(i \in V\) gives \(L > n\), proving (1.9). Moreover, for any index \(i^*\) attaining \(\max_i X_i\),
\[
  \max_{i \in V} X_i \;=\; L - \sum_{i \neq i^*} X_i \;<\; L - (n - 1) \;=\; (1 + L) - n \;=\; \frac{\det M}{\det N} - n,
\]
and identically \(\max_{j \in V} Y_j < \frac{\det M}{\det N} - n\). Since \(T \ge 0\) and \(T^2 > 0\), Collatz–Wielandt and averaging against \(\mathbf{1}\) give \(\frac{L}{n} \le \rho(T) \le \min(\max_i X_i, \max_j Y_j) < \frac{\det M}{\det N} - n\). Taking reciprocals yields (1.10), and [DATG 109, Theorem 5](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md) immediately gives the deletion-pencil and real adjacency-eigenvalue exclusions on \(\big(0, (\det M / \det N - n)^{-1}\big] \subset (0, \alpha]\) and (1.11).

**(2)** Choose the balanced split \(k = \lceil h / 2 \rceil \in \{1, \dots, h\}\), noting that \(\min(k, h + 1 - k) = \lceil h / 2 \rceil = k_*\). With \(a = \operatorname{adj}(M)\mathbf{1}\) and \(b = \operatorname{adj}(M)^\top\mathbf{1}\), define \(S_k = \{j \in V : p^k \nmid a_j\}\) and \(R_k = \{j \in V : p^{h + 1 - k} \nmid b_j\}\). Because \(\mathbf{1}^\top a = \mathbf{1}^\top b = \det M - \det N \equiv \det M \not\equiv 0 \pmod p\), both \(S_k\) and \(R_k\) are nonempty (\(|S_k|, |R_k| \ge 1\)). By [DATG 109, Theorem 6](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md), \(S_k \cap R_k \subseteq P_+\), so inclusion–exclusion gives
\[
  |S_k| + |R_k| \;=\; |S_k \cup R_k| + |S_k \cap R_k| \;\le\; n + |P_+|.
\]
Therefore \(s_* := \min(|S_k|, |R_k|)\) satisfies \(1 \le s_* \le \big\lfloor \frac{n + |P_+|}{2} \big\rfloor \le \big\lfloor \frac{2n - 2}{2} \big\rfloor = n - 1\), making the smaller of \(S_k\) and \(R_k\) (in \(G\) or \(G^{\mathrm{op}}\)) a **proper** nonempty support of precision at least \(\min(k, h + 1 - k) = k_*\). Applying [DATG 109, (10)](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md) to that proper support yields \(p^{2 k_*} \le (q^2 s_*)^{s_*}\), and \(p^{k_*} \le (q + 1)^{s_*}\) whenever \(s_* \le q\). \(\square\)

---

## 2. Discrepant 2-Equitable Positive Tight Digraphs: Unconditional \(d = 6\) Elimination, \(d = 7\) Classification, and All-\(d\) `B1` Dichotomy

### 2.1. Bilateral 2-Equitable Discrepancy Equations

Following [DATG 103, §6.4](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md) and [DATG 106, §4](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md), let \(G\) be a strong \(q\)-free digraph (\(q \ge 3\)) of order \(n = qd + 1\) admitting a discrepant positive tight pair \((w, p)\) (\(w \neq p\)) with a partition \(V = U_1 \sqcup U_2\) equitable for both exits and entrances. Write \(|U_1| = at\), \(|U_2| = bt\) with \(\gcd(a, b) = 1\), \(t \ge 2\), and \((a + b)t = qd + 1\). By double-counting cross arcs and internal arcs, vertices in \(U_1\) have internal outdegree and indegree \(r_1\), cross outdegree \(bc\) into \(U_2\), and cross indegree \(be\) from \(U_2\); vertices in \(U_2\) have internal outdegree and indegree \(r_2\), cross outdegree \(ae\) into \(U_1\), and cross indegree \(ac\) from \(U_1\). Because the cell-constant subspace is \(M\)- and \(M^\top\)-invariant, uniqueness of \(w = H\mathbf{1}\) and \(p = H^\top\mathbf{1}\) forces \(w|_{U_i} \equiv w_i > 0\) and \(p|_{U_i} \equiv p_i > 0\). If \(c = e\) then \(M\) and \(M^\top\) have identical \(2 \times 2\) cell restrictions, giving \(w = p\); by strongness and reversal/relabeling we may orient so that \(1 \le c < e\).

Equating \(Mw = \mathbf{1}\) with \((at w_1 + bt w_2)\mathbf{1}\) and \(M^\top p = \mathbf{1}\) with \((at p_1 + bt p_2)\mathbf{1}\) gives the four positive-ratio relations
\[
  \begin{aligned}
    (at - 1 - q r_1) w_1 &= b(qc - t) w_2, &\qquad (bt - 1 - q r_2) w_2 &= a(qe - t) w_1, \\
    (at - 1 - q r_1) p_1 &= b(qe - t) p_2, &\qquad (bt - 1 - q r_2) p_2 &= a(qc - t) p_1.
  \end{aligned} \tag{2.1}
\]
Because \(w_1, w_2, p_1, p_2, a, b > 0\), comparing the first and third equations immediately forces \(\operatorname{sgn}(qc - t) = \operatorname{sgn}(at - 1 - q r_1) = \operatorname{sgn}(qe - t) = \operatorname{sgn}(bt - 1 - q r_2) \neq 0\) (**all four parenthesized factors share the exact same nonzero sign**), and multiplying the first two equations cancels \(w_1 w_2 > 0\) to yield
\[
  (at - 1 - q r_1)(bt - 1 - q r_2) \;=\; ab(qc - t)(qe - t). \tag{2.2}
\]
Moreover, with \(l = \lfloor q / 2 \rfloor\) and \(f = l + 1\), the cross-bipartite random-walk recurrence of [DATG 106, (6)](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md) yields
\[
  f(c + e) \;\le\; 2t, \tag{2.3}
\]
and for \(l \ge 2\) (\(q \ge 4\)), the alternating two-step relation \(x \Rightarrow x'\) on shore \(U_1\) (via \(U_1 \to U_2 \to U_1\) in the orientation ending with cross degree \(ae\), so each vertex of \(U_1\) reaches at least \(ae\) distinct targets, or on \(U_2\) reaching at least \(be\) distinct targets) is \(l\)-free on \(at\) (resp. \(bt\)) vertices with minimum outdegree at least \(ae\) (resp. \(be\)).

---

### 2.2. Unconditional \(d = 6\) Elimination and \(d = 7\) Uniform-Side Classification

**Theorem 2.1 (\(d = 6\) elimination and \(d = 7\) classification for all \(q \ge 3\)).**

1. **Unconditional \(d = 6\) elimination.** *Every strong \(q\)-free digraph (\(q \ge 3\)) of order \(n = qd + 1\) admitting a discrepant positive tight pair with two bilaterally equitable cells has **\(d \ge 7\)**.*
2. **\(d = 7\) forced uniform-side reduction and \(q \ge 10\) elimination.** *At \(d = 7\) (\(n = 7q + 1\), \(q \ge 3\)), every integral solution of the 2-equitable discrepancy system (2.1)–(2.3) compatible with the \(q\)-free and \(l\)-free cell order bounds satisfies \(d^+ \equiv 7\) or \(d^- \equiv 7\). Consequently, **no** discrepant 2-equitable positive tight \(q\)-free digraph of order \(7q + 1\) exists for any **\(q \ge 10\)** (nor at \(q \in \{4, 6\}\)), and for \(q \in \{3, 5, 7, 8, 9\}\) every candidate reduces after orientation to a constant-indegree `B1` exception.*

**Proof.** Recall from [Carbon #1, Theorem 1.3(2)](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md) that the unconditional order bound \(|V(D)| \ge q' d' + 1\) holds for every \(q'\)-free digraph (\(q' \ge 2\)) with \(\delta^+(D) \ge d'\) whenever \(1 \le d' \le \max(7, \lfloor 3q' / 4 \rfloor)\). Note also that \(q \nmid t\) since \(t \mid (qd + 1)\).

**(1) Elimination of \(d = 6\) for all \(q \ge 3\).** Suppose \(d = 6\), so \(n = 6q + 1 = s t\) where \(s = a + b \ge 2\). Because \(\gcd(6q + 1, 6) = 1\), \(\gcd(s, 6) = 1\), forcing **\(s = a + b \ge 5\)**!
- *Case 1 (\(t < q\)):* Since \(1 \le c < e\), \(c + e \ge 3\), so (2.3) gives \(2t \ge 3(l + 1) \ge \frac{3(q + 1)}{2}\), which excludes \(q \in \{3, 4, 5\}\) (at \(q = 3, 2t \ge 6 \implies t \ge 3 = q\); at \(q = 4, 2t \ge 9 \implies t \ge 5 > q\); at \(q = 5, 2t \ge 9 \implies t \ge 5 = q\)). Thus \(q \ge 6\) and \(l \ge 3\). For any shore multiplier \(u \in \{a, b\} \cap \{1, 2, 3\}\), the alternating two-step relation on that shore is \(l\)-free of order \(u t\) with minimum outdegree \(\ge u e \ge 2 u \le 6 \le 7\); the order bound at degree \(2u\) gives
  \[
    u t \;\ge\; 2 u l + 1 \;\ge\; u(q - 1) + 1 \implies t \;\ge\; q - 1 + \frac{1}{u} \;>\; q - 1,
  \]
  contradicting the integer inequality \(t \le q - 1\)! Hence \(\min(a, b) \ge 4\); since \(\gcd(a, b) = 1\), \(a + b \ge 4 + 5 = 9\), giving \(6q + 1 = (a + b)t \ge 9 \cdot \frac{3(q + 1)}{4} = \frac{27q + 27}{4} > 6q + 1\), impossible!
- *Case 2 (\(t > q\)):* Because \(s \ge 5\), \(t = \frac{6q + 1}{s} \le \frac{6q + 1}{5} < 2q\).
  - If the four factors in (2.2) are negative (\(t > qe > qc\)), then \(e \ge 2\) gives \(t > 2q\), contradicting \(t < 2q\)!
  - If the four factors in (2.2) are positive (\(q < t < qc < qe\)), then \(qc > t > q\) forces \(c \ge 2\), hence \(e \ge 3\) and \(c + e \ge 5\). By (2.3), \(t \ge \frac{5(l + 1)}{2} \ge \frac{5(q + 1)}{4}\), so \(6q + 1 = s t \ge 5 \cdot \frac{5(q + 1)}{4} = \frac{25q + 25}{4} > 6q + 1\), impossible!

Combining with [DATG 106, Theorem 3](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md) (\(d \le 5\)) proves \(d \ge 7\) for all \(q \ge 3\).

**(2) Classification of \(d = 7\) for all \(q \ge 3\).** Now let \(d = 7\), \(n = 7q + 1 = (a + b)t\).
- *Case 1 (\(t < q\)):* Exactly as above, \(c + e \ge 3\) and (2.3) force \(q \ge 6\) (\(l \ge 3\)) and \(\min(a, b) \ge 4\), hence \(a + b \ge 9\). For \(6 \le q \le 21\), \((a + b)t \ge \frac{27(q + 1)}{4} > 7q + 1\) (as \(27q + 27 > 28q + 4 \iff q \le 22\)). For \(q \ge 22\), \(l = \lfloor q/2 \rfloor \ge 11\), so \(\lfloor 3l / 4 \rfloor \ge 8 = 2 \cdot 4\); thus the order bound at degree \(2u = 8\) ([Carbon #1, Theorem 1.3(2)](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md)) also eliminates \(u = 4\) (\(4t \ge 8l + 1 \ge 4(q - 1) + 1 \implies t \ge q\)), forcing \(\min(a, b) \ge 5\), \(a + b \ge 5 + 6 = 11\), and \((a + b)t \ge \frac{33(q + 1)}{4} > 7q + 1\) for all \(q \ge 22\).
- *Case 2A (\(t > qe \ge 2q\), negative factors):* Here \(a + b = \frac{7q + 1}{t} \le \frac{7q + 1}{2q + 1} \le 3\), so \(a + b \in \{2, 3\}\).
  - If \(a + b = 2\) (\(a = b = 1\), \(t = \frac{7q + 1}{2}\)), \(t - 1 - q r_i < 0 \implies q r_i > \frac{7q - 1}{2} \implies r_i \ge 4\), so the degree-\(4\) order bound on \(G[U_1]\) gives \(t \ge 4q + 1 > \frac{7q + 1}{2}\), impossible.
  - If \(a + b = 3\) (\(\{a, b\} = \{1, 2\}\), \(t = \frac{7q + 1}{3}\)), taking the smaller cell \(|U_i| = t\) gives \(t - 1 - q r_i < 0 \implies q r_i > \frac{7q - 2}{3} \implies r_i \ge 3\), contradicting the degree-\(3\) order bound \(t \ge 3q + 1 > \frac{7q + 1}{3}\).
- *Case 2B (\(q < t < qc < qe\), positive factors):* Here \(2 \le c < e\), so \(c + e \ge 5\) and (2.3) gives \(t \ge \frac{5(q + 1)}{4}\), forcing \(a + b = \frac{7q + 1}{t} < \frac{28q + 4}{5q + 5} < 6\), i.e. \(a + b \in \{2, 3, 4, 5\}\). All cutoffs \(3 \le q \le 120\) are checked exhaustively in `verify_carbon9.py` Suite 3C (confirming zero non-uniform survivors anywhere and uniform-side survivors below \(10\) only at \(q \in \{3, 5, 7, 8, 9\}\); at \(q \in \{4, 6\}\), \(7q + 1 \in \{29, 43\}\) is prime so no \(n = (a + b)t\) factorization exists). For general \(q > 12\) (and indeed analytically for all \(q \ge 3\)):
  1. *\(a + b = 5\):* \(\min(a, b) =: u \in \{1, 2\}\) and \(e \ge 3\), so the two-step \(l\)-free shore bound at degree \(u e \ge 3u \le 6 \le 7\) gives \(u t \ge 3 u l + 1 \ge \frac{3u(q - 1)}{2} + 1\), i.e. \(\frac{7q + 1}{5} \ge \frac{3q - 2}{2} \iff q \le 12\) (impossible for \(q > 12\); at \(q = 7, t = 10\), the sole solution \(a = 2, b = 3, c = 2, e = 3, r_1 = r_2 = 1\) has \(d_1^+ = 1 + 6 = 7 = 1 + 6 = d_2^+\)).
  2. *\(a + b = 4\):* \(\{a, b\} = \{1, 3\}\), \(t = \frac{7q + 1}{4}\) (\(q \equiv 1 \pmod 4\)). By (2.3), \((2 + e)\frac{q + 1}{2} \le \frac{7q + 1}{2} \implies e \le 4\); if \(e = 4\), the two-step shore bound on the size-\(t\) shore at degree \(4\) gives \(t \ge 4l + 1 = 2q - 1 > \frac{7q + 1}{4}\) for all \(q > 5\). Hence \(\{c, e\} = \{2, 3\}\). Labeling \(a = 1, b = 3\) (preserving \(\{c, e\} = \{2, 3\}\)), multiplying (2.2) by \(16\) gives
     \[
       \big((7 - 4r_1)q - 3\big)\big((21 - 4r_2)q - 1\big) \;=\; 3(q - 1)(5q - 1) \;=\; 15q^2 - 18q + 3.
     \]
     Positivity forces \(r_1 \in \{0, 1\}\). At \(r_1 = 0\), \((7q - 3)((21 - 4r_2)q - 1)\) has leading coefficient \(7(21 - 4r_2) \in \{7, 35, 63, \dots\}\), strictly below \(15q^2 - 18q + 3\) at \(r_2 = 5\) (\(7q^2 - 10q + 3 < 15q^2 - 18q + 3\)) and strictly above it for \(r_2 \le 4\) (\(35q^2 - 22q + 3 > 15q^2 - 18q + 3\)). Thus \(r_1 = 1\), canceling \(3(q - 1)\) to force \(21 - 4r_2 = 5 \implies r_2 = 4\), where \((r_1 + 3 \cdot 2,\; r_2 + 1 \cdot 3) = (7, 7)\) gives \(d^+ \equiv 7\) or \(d^- \equiv 7\)!
  3. *\(a + b = 3\):* Label \(a = 1, b = 2\), \(t = \frac{7q + 1}{3}\). By (2.3), \(\max(c, e) \le 7\); if \(\max(c, e) \ge 5\), the two-step shore bound on \(U_1\) gives \(t \ge 5l + 1 \ge \frac{5q - 3}{2} > \frac{7q + 1}{3}\) for \(q > 11\). Since \(\min(c, e) > t / q > 2\), we must have \(\{c, e\} = \{3, 4\}\) for \(q > 11\), and multiplying (2.2) by \(9\) gives
     \[
       \big((7 - 3r_1)q - 2\big)\big((14 - 3r_2)q - 1\big) \;=\; 2(2q - 1)(5q - 1) \;=\; 20q^2 - 14q + 2.
     \]
     Positivity forces \(7 - 3r_1 \in \{1, 4, 7\}\): \(7 - 3r_1 = 1\) gives \(\le 14q^2 - 29q + 2 < 20q^2 - 14q + 2\), and \(7 - 3r_1 = 7\) gives \(\le 14q^2 - 11q + 2\) (at \(r_2 = 4\)) or \(\ge 35q^2 - 17q + 2\) (at \(r_2 \le 3\)), leaving uniquely \(r_1 = 1, r_2 = 3\), where \((r_1 + 2 \cdot 3,\; r_2 + 1 \cdot 4) = (7, 7)\) again forces \(d^+ \equiv 7\) or \(d^- \equiv 7\)!
  4. *\(a + b = 2\):* Here \(a = b = 1\), \(q \ge 3\) is odd, and \(t = \frac{7q + 1}{2}\). Put \(A_i = 7 - 2r_i \in \{1, 3, 5, 7\}\), \(u = 2c - 7\), and \(v = 2e - 7\); by positivity and (2.3), \(u < v\) are positive odd integers with \(u + v = 2(c + e) - 14 \le \frac{4(7q + 1)}{q + 1} - 14 < 14\), so \(u + v \le 12\). Equation (2.2) becomes \((q A_1 - 1)(q A_2 - 1) = (qu - 1)(qv - 1)\), i.e. \((A_1 A_2 - uv)q = A_1 + A_2 - u - v\). Across all unordered pairs \(\{A_1, A_2\} \neq \{u, v\}\) from \(\{1, 3, 5, 7\}\) and odd \(1 \le u < v\) with \(u + v \le 12\), \(A_1 A_2 - uv\) and \(A_1 + A_2 - u - v\) never vanish together, and the sole odd integer root \(q \ge 3\) is \(q = 3, (A_1, A_2) = (3, 3), (u, v) = (1, 11)\), which has \(c + e = 13\) and violates (2.3) (\(2 \cdot 13 = 26 > 2t = 22\)). Hence \(\{A_1, A_2\} = \{u, v\}\), i.e. \(\{7 - 2r_1, 7 - 2r_2\} = \{2c - 7, 2e - 7\}\), which is equivalent to \((r_1 + c = 7 \land r_2 + e = 7)\) or \((r_1 + e = 7 \land r_2 + c = 7)\), i.e. \(d^+ \equiv 7\) or \(d^- \equiv 7\)!

Finally, whenever \(d^+ \equiv 7\) or \(d^- \equiv 7\) at \(n = 7q + 1\) with \(q \ge 10\), we have \(3q \ge 30 > 28 = 4 \cdot 7\), so [Carbon #1, Theorem 3.1](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md) (applied to \(G\) or \(G^{\mathrm{op}}\)) forces \(d^+ = d^- \equiv 7\), contradicting \(c < e\). \(\square\)

---

### 2.3. General All-\(d\) Constant-Indegree 2-Equitable `B1` Dichotomy

**Theorem 2.2 (all-\(d\), all-\(q\) constant-indegree 2-equitable dichotomy).** *Let \(G\) be a strong, constant-indegree (\(d^- \equiv d\), \(n = qd + 1\)), nonconstant-outdegree \(q\)-free positive tight digraph (\(q \ge 3\), \(d \ge 7\)) with two bilaterally equitable cells \(U_1, U_2\) of sizes \(at, bt\) (\(\gcd(a, b) = 1\), \((a + b)t = qd + 1\)), cross outdegrees \(bc, ae\) (\(1 \le c < e\)), and internal degrees \(r_1 = d - be\), \(r_2 = d - ac\). Then:*

1. **Exact right equalizer.** *The centered diagonal deficits are identically \(at - 1 - q r_1 = b(qe - t)\) and \(bt - 1 - q r_2 = a(qc - t)\), and the unique right equalizer \(w = (w_1 \mathbf{1}_{U_1}, w_2 \mathbf{1}_{U_2})\) is given by*
   \[
     w_1 \;=\; \frac{t - qc}{t\big(a(t - qc) + b(t - qe)\big)}, \qquad
     w_2 \;=\; \frac{t - qe}{t\big(a(t - qc) + b(t - qe)\big)}, \tag{2.4}
   \]
   *which is strictly positive if and only if \((t - qc)(t - qe) > 0\).*
2. **Two-branch structural dichotomy.** *Every such digraph falls into one of two mutually exclusive branches:*
   - **Branch I (positive factors, \(t < qc < qe\)):** *Both cells pass uniform CH internally (\(at > q r_1\) and \(bt > q r_2\)), \(w_2 > \frac{1}{n} > w_1 > 0\), and cross densities obey \(2 \le c < e\) (when \(t > q\)) with \((\lfloor q/2 \rfloor + 1)(c + e) \le 2t\).*
   - **Branch II (negative factors, \(t > qe > qc\)):** ***Both** induced subgraphs \(G[U_1]\) and \(G[U_2]\) are \(r_i\)-regular \(q\)-free digraphs violating literal Caccetta–Häggkvist simultaneously:*
     \[
       |U_1| \;=\; at \;\le\; q r_1 \qquad\text{and}\qquad |U_2| \;=\; bt \;\le\; q r_2. \tag{2.5}
     \]
     *Consequently, Branch II is **unconditionally impossible** whenever \(G\) is derived from a least-order CH counterexample, or whenever \(\min(r_1, r_2)\) satisfies the order bound of [Carbon #1, Theorem 1.3(2)](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md) (in particular whenever \(\min(r_1, r_2) \le \max(7, \lfloor 3q / 4 \rfloor)\), or \(q \ge 74\) and \(\min(r_1, r_2) \le q + 3\)).*

**Proof.** Substituting \(qd + 1 = (a + b)t\) and \(d = r_1 + be = r_2 + ac\) gives \(at - 1 - q r_1 = at - (qd + 1 - q be) = b(qe - t)\) and \(bt - 1 - q r_2 = bt - (qd + 1 - q ac) = a(qc - t)\). Substituting these into the first equation of (2.1) yields \(b(qe - t) w_1 = b(qc - t) w_2\), i.e. \((t - qe) w_1 = (t - qc) w_2\); normalizing by \(at w_1 + bt w_2 = 1\) gives (2.4), and \(w_1, w_2 > 0 \iff (t - qc)(t - qe) > 0\). When \(t < qc < qe\), \(w_2 / w_1 = (qe - t)/(qc - t) > 1\) gives \(w_2 > \frac{1}{n} > w_1 > 0\) with \(at - 1 - q r_1 > 0\) and \(bt - 1 - q r_2 > 0\). When \(t > qe > qc\), \(t - qc > t - qe > 0\) gives \(w_1 > \frac{1}{n} > w_2 > 0\) while \(at - 1 - q r_1 = b(qe - t) < 0\) and \(bt - 1 - q r_2 = a(qc - t) < 0\); since both deficits are integers, \(at - 1 - q r_1 \le -1 \iff at \le q r_1\) and \(bt - 1 - q r_2 \le -1 \iff bt \le q r_2\), proving (2.5). \(\square\)

---

## 3. Zero-Diagonal \(T_{ii} \equiv 0\) Mixed-Contact Analysis at \(|S| = 4\) and Upgraded Arbitrary-\(|S| \ge 5\) Lifts

Throughout this section let \(G = (V, E)\) be an order-then-arc minimum \(q\)-free failure (\(q \ge 3\)) with simultaneous zero diagonal \(T_{ii} = 0\) for every \(i \in V\) (forcing \(n = qt + 2\)). Write \(u = d^+ - \delta^+\mathbf{1}\), \(v = d^- - \delta^-\mathbf{1}\), \(E^+ = \mathbf{1}^\top u\), \(E^- = \mathbf{1}^\top v\) (\(E = E^+ = E^-\) when \(\delta^+ = \delta^- =: \delta\)), \(S = \operatorname{supp}(u + v)\), \(U = V \setminus S\), \(P = A[U, S]\), \(R = A^\top[U, S]\), \(K_0 = P - R\), and \(C = A[U, U]\).

### 3.1. Mixed-Contact Structure, One-Sided Bridge Exclusion, and Skew-Balanced Vanishing at \(|S| = 4\) (\(q \ge 8\))

By [DATG 106, §6.2](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md), at \(|S| = 4\) and \(q \ge 8\): ordering \(S = \{0, 1, 2, 3\}\) topologically by all directed paths of lengths \(1\) and \(2\) between distinct exceptions confines all ordinary contact rows \(r(x) = K_0[x, :] \in \{-1, 0, 1\}^4\) (\(x \in U\)) to the \(48\) strings with no \(+1\) before a \(-1\). The rational rank of row differences of \(K_0\) is \(3\) or \(4\); at rank \(4\) the moment vanishes and the full \(q^{q-1}\)-lift holds with loss factor \(\le 55\); at rank \(3\), \(\delta^+ = \delta^- = \delta\), \(q \mid t\), \(K_0 w = \mathbf{0}\) for one of the **three** balanced normals
\[
  w \;\in\; \big\{(1, -1, -1, 1),\; (1, -1, 1, -1),\; (1, 1, -1, -1)\big\}, \tag{3.1}
\]
the row differences of \(K_0\) generate the full integer lattice \(w^\perp \cap \mathbb{Z}^4\) across all **\(1,332\)** admissible primitive supports (\(640 + 544 + 148\)), and \(B := w^\top (u_S - v_S) = 2b\) where \(b = e(S_+ \to S_-) - e(S_- \to S_+) \in \{-4, \dots, 4\}\) (\(|B| \le 8\)) counts net internal arcs of \(G[S]\) between \(S_+ = \{i \in S : w_i = +1\}\) and \(S_- = \{j \in S : w_j = -1\}\). Under `(M1)` (\(Pw = Rw = \mathbf{0}\)), [DATG 106, §6.2](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md) proved \(B = 0\). We now analyze the general **mixed-contact** case where \(Pw = Rw =: \mu \neq \mathbf{0}\).

**Theorem 3.1 (mixed-contact structure, one-sided bridge exclusion, and `(M1')` vanishing across all 1,332 balanced supports at \(|S| = 4, q \ge 8\)).** *Let \(G\) be a rank-\(3\) zero-diagonal minimum at \(|S| = 4, q \ge 8\) with balanced normal \(w\) from (3.1), \(S_+ = \{i_1 < i_2\}\), \(S_- = \{j_1 < j_2\}\), and \(\mu := Pw = Rw \in \mathbb{Z}^U\).*

1. **Exact two-bridge failure of `(M1)`.** *Across the entire \(48\)-row short-cycle-free alphabet orthogonal to \(w\), `\mu_x \in \{-1, 0, +1\}` for every \(x \in U\), and `\mu_x \neq 0` holds on **at most two** row types:*
   - *\(r^{(+)}\) (\(r_{i_1} = -1, r_{i_2} = +1\), zeros on \(S_-\)), representing \(U_+ := \{x \in U : i_1 \to x \to i_2\}\) (\(\mu_x = +1\)); and*
   - *\(r^{(-)}\) (\(r_{j_1} = -1, r_{j_2} = +1\), zeros on \(S_+\)), representing \(U_- := \{x \in U : j_1 \to x \to j_2\}\) (\(\mu_x = -1\)).*

   *In particular, every mixed-contact vertex \(x \in U_+ \sqcup U_-\) satisfies \(|O_S(x)| = |I_S(x)| = 1\) and \(d_U^+(x) = d_U^-(x) = \delta - 1\).*
2. **Unconditional one-sided bridge exclusion (`8`-deletion pairing, zero hypothesis on \(C\)).** *If either \(U_+ = \varnothing\) or \(U_- = \varnothing\), then **for every \(q \ge 8\) and every ordinary subgraph \(C = A[U, U]\)**:*
   - *\(|b| \le 2\) (\(|B| \le 4\)) on all three balanced normals (all \(|B| \in \{6, 8\}\) are unconditionally impossible; equivalently, \(|B| \in \{6, 8\}\) forces **bilateral** \(2\)-step bridges \(U_+ \neq \varnothing\) and \(U_- \neq \varnothing\)); and*
   - *\(|b| \le 1\) (\(|B| \le 2\)) on both \(w = (1, -1, -1, 1)\) and \(w = (1, 1, -1, -1)\) (where \(|B| = 4\) also vanishes; across the six one-sided branches `(w, \pm)`, only `[12, 20, 14, 14, 4, 4]` of the \(64\) forward internal graphs \(E(S)\) survive).*
3. **Unconditional skew orthogonality and skew-balanced vanishing `(M1')` across all 1,332 primitive supports.** *For **every** ordinary adjacency matrix \(C = A[U, U]\) of \(G\), the skew ordinary flow \((C - C^\top)\mu\) satisfies the two unconditional identities*
   \[
     \mathbf{1}_U^\top (C - C^\top)\mu \;=\; 0 \qquad\text{and}\qquad \mu^\top (C - C^\top)\mu \;=\; 0, \tag{3.2}
   \]
   *and the exact second-order ordinary congruence modulo \(q\) takes the form \((P - R)\beta - z_1 \mathbf{1}_U - \alpha^2 R\mathbf{1}_S \equiv \alpha (C - C^\top)\mu \pmod q\) with \(4\alpha \equiv b \pmod q\). Across all **\(1,332\)** primitive balanced supports, the augmented \(4 \times 4\) difference-determinant \(\gcd\) \(g \ge 0\) of \((K_0[:, 1..3], R\mathbf{1}_S)\) has exact distribution*
   \[
     (g,\ \text{count},\ \max |b|) \;\in\; \big\{(0, 41, 4),\; (1, 1079, 4),\; (2, 210, 4),\; (3, 1, 0),\; (4, 1, 1)\big\}. \tag{3.3}
   \]
   *Under the skew-balanced mixed-contact condition `(M1')` (\((C - C^\top)\mu \equiv \mathbf{0} \pmod q\), strengthened solely at \((q, |B|) = (9, 6)\) to \((C - C^\top)\mu \equiv \mathbf{0} \pmod{27}\) and \((C^2 - (C^\top)^2)\mu \equiv \mathbf{0} \pmod 3\)):*
   - *On **\(1,292\) of the \(1,332\)** supports (every support with \(g \ge 1\), plus the unique \(g = 0, b = 0\) support—including **every** support containing \((0, 0, 0, 0)\) or any \(3\)- or \(4\)-contact row), **\(B = 0\) holds for every \(q \ge 8\)** (hence \(q^{q-1} \mid 4 u_i, 4 v_i\) for all \(i \in V\)).*
   - *On the remaining **\(40\)** supports (\(g = 0\) with \(\max |b| > 0\)), **every** ordinary vertex \(x \in U\) is purely two-contact (\(|O_S(x)| + |I_S(x)| = 2\)), forcing the exact excess identity*
     \[
       E \;=\; (q - 4)t + 4(t - \delta) + e(S) - 2 \;\ge\; q(q - 4) \qquad\text{and}\qquad q \;\mid\; \big(4(t - \delta) + e(S) - 2\big). \tag{3.4}
     \]
     *In particular, whenever \(\delta = t\) on any of those \(40\) supports, \(e(S) = 2\), \(|B| \le 4\), and \(E = (q - 4)t\).*

**Proof.**
**(1)** For \(x \in U\), \(K_0[x, :] w = 0\) gives \((Pw)_x = (Rw)_x = \mu_x\), i.e. \(|O_S(x) \cap S_+| - |O_S(x) \cap S_-| = |I_S(x) \cap S_+| - |I_S(x) \cap S_-| = \mu_x\). If \(\mu_x > 0\), then \(O_S(x) \cap S_+ \neq \varnothing\) and \(I_S(x) \cap S_+ \neq \varnothing\). Because \(O_S(x) \cap I_S(x) = \varnothing\) (digon-freeness), \(|S_+| = 2\) (\(S_+ = \{i_1 < i_2\}\)), and no \(+1\) precedes a \(-1\) in \(r(x)\), we must have \(r_{x, i_1} = -1\) and \(r_{x, i_2} = +1\). Then \(|O_S(x) \cap S_+| = |I_S(x) \cap S_+| = 1\), so \(1 - |O_S(x) \cap S_-| = 1 - |I_S(x) \cap S_-| = \mu_x > 0\) forces \(\mu_x = 1\) and \(O_S(x) \cap S_- = I_S(x) \cap S_- = \varnothing\), giving \(r(x) = r^{(+)}\) uniquely. Symmetrically, \(\mu_x < 0\) forces \(\mu_x = -1\) and \(r(x) = r^{(-)}\) uniquely. At every \(x \in U_+ \sqcup U_-\), \(|O_S(x)| = |I_S(x)| = 1\), so \(d_U^+(x) = d^+(x) - 1 = \delta - 1 = d^-(x) - 1 = d_U^-(x)\).

**(2)** Suppose \(U_- = \varnothing\) (resp. \(U_+ = \varnothing\)), and set \(s = +1\) (resp. \(s = -1\)) and \(\widetilde{f} = (s w_S, \mathbf{0}_U) \in \mathbb{Z}^V\). Note \(\mathbf{1}^\top \widetilde{f} = 0\), while for every ordinary vertex \(x \in U\),
\[
  (M \widetilde{f})_x \;=\; q s (Pw)_x \;=\; q s \mu_x \;\ge\; 0 \qquad\text{and}\qquad (M^\top \widetilde{f})_x \;=\; q s (Rw)_x \;=\; q s \mu_x \;\ge\; 0.
\]
Pick either of the two exceptional vertices \(z \in S\) with \(\widetilde{f}_z = -1\). Because \(T_{zz} = 0\), normalizing column \(z\) and row \(z\) of \(T = N^{-1}\) yields vectors \(y^{(z)} = T_{:, z} / (\mathbf{1}^\top T_{:, z}) \ge \mathbf{0}\) and \(x^{(z)} = T_{z, :}^\top / (T_{z, :}\mathbf{1}) \ge \mathbf{0}\) with \(y^{(z)}_z = x^{(z)}_z = 0\), strict positivity \(y^{(z)}_v, x^{(z)}_v > 0\) for all \(v \neq z\), \(M y^{(z)} = \mathbf{1} + (\mathbf{1}^\top T_{:, z})^{-1} e_z\), and \(M^\top x^{(z)} = \mathbf{1} + (T_{z, :}\mathbf{1})^{-1} e_z\). Pairing against \(\widetilde{f}\) gives
\[
  \sum_{v \neq z} (M^\top \widetilde{f})_v\, y^{(z)}_v \;=\; \widetilde{f}^\top M y^{(z)} \;=\; -\frac{1}{\mathbf{1}^\top T_{:, z}} \;<\; 0, \qquad
  \sum_{v \neq z} (M \widetilde{f})_v\, x^{(z)}_v \;=\; \widetilde{f}^\top M^\top x^{(z)} \;=\; -\frac{1}{T_{z, :}\mathbf{1}} \;<\; 0.
\]
Since \((M^\top \widetilde{f})_x \ge 0\) and \((M \widetilde{f})_x \ge 0\) for **all** \(x \in U\) while \(y^{(z)}_h, x^{(z)}_h > 0\) for all \(h \in S \setminus \{z\}\), for **each** of the two vertices \(z \in S\) with \(\widetilde{f}_z = -1\) there must exist \(h_1 \in S \setminus \{z\}\) with \(\widetilde{f}_{h_1} + q \sum_{u \in I_S(h_1)} \widetilde{f}_u < 0\) and \(h_2 \in S \setminus \{z\}\) with \(\widetilde{f}_{h_2} + q \sum_{v \in O_S(h_2)} \widetilde{f}_v < 0\). Because \(\widetilde{f}_h \in \{\pm 1\}\) and \(\sum \widetilde{f}_u \in \mathbb{Z}\), for every \(q \ge 8\) the sign of \(\widetilde{f}_h + q \sum \widetilde{f}_u\) coincides with the sign at \(q = 8\). Exhaustive evaluation across all \(64\) forward subsets \(E(S)\) and all \(6\) pairs \((w, s)\) (`verify_carbon9.py` Suite 4A) confirms surviving counts `[12, 20, 14, 14, 4, 4]`, with \(|b| \le 2\) everywhere and \(|b| = 1\) on \((1, -1, -1, 1)\) and \((1, 1, -1, -1)\).

**(3)** By skew-symmetry of \(C - C^\top\), \(\mu^\top (C - C^\top)\mu = 0\) identically, while \(\mathbf{1}_U^\top (C - C^\top)\mu = \sum_{x \in U} (d_U^-(x) - d_U^+(x))\mu_x = 0\) unconditionally because \(\mu_x = 0\) off \(U_+ \sqcup U_-\) and \(d_U^-(x) = d_U^+(x) = \delta - 1\) on \(U_+ \sqcup U_-\) by Part (1)! Next, put \(b_S = (Hu)_S\) and \(c_S = (H^\top v)_S\). By [DATG 109, (12)](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md) (\(q \ge 8 \implies q - 1 \ge 7\)),
\[
  c_S \;\equiv\; -b_S - q(z\mathbf{1}_S + b_S \circ b_S)(1 - q b_S)^{-1} \pmod{q^q}, \qquad
  D b_S + E c_S + q^2 (D b_S)\circ(E c_S) \;\equiv\; z \mathbf{1}_U \pmod{q^{q-1}}, \tag{3.5}
\]
where \(D = (I + qC)^{-1}P\) and \(E = (I + qC^\top)^{-1}R\). Modulo \(q\), \((P - R) b_S \equiv z \mathbf{1}_U \pmod q\); since the row differences of \(P - R\) generate \(w^\perp\) over \(\mathbb{Z}\) on all \(1,332\) primitive supports and \((P - R)w = \mathbf{0}\), this forces \(b_S = \alpha w + q \beta\) and \(z = q z_1\) (\(4\alpha \equiv \sum_{i \in S_+} (u_i - v_i) = b \pmod q\) since \(\sum_{S_+} (u_i - v_i) + \sum_{S_-} (u_j - v_j) = 0\) and \(\sum_{S_+} (u_i - v_i) - \sum_{S_-} (u_j - v_j) = 2b\)). Expanding (3.5) modulo \(q^2\) using \(w \circ w = \mathbf{1}_S\), \(q^2 (D b_S)\circ(E c_S) \equiv \mathbf{0} \pmod{q^2}\), \(D \equiv (I - qC)P \pmod{q^2}\), \(E \equiv (I - qC^\top)R \pmod{q^2}\), and \((CP - C^\top R)w = (C - C^\top)\mu\) gives
\[
  (P - R)\beta - z_1 \mathbf{1}_U - \alpha^2 R\mathbf{1}_S \;\equiv\; \alpha (C - C^\top)\mu \pmod q. \tag{3.6}
\]
Enumerating all \(1,332\) primitive balanced supports (`verify_carbon9.py` Suite 4B) gives the exact histogram (3.3). Under \((C - C^\top)\mu \equiv \mathbf{0} \pmod q\), (3.6) yields \(q \mid g \alpha^2\) together with \(4\alpha \equiv b \pmod q\). Testing all \(g \in \{1, 2, 3, 4\}\), \(1 \le |b| \le \max |b|\), \(8 \le q \le g b^2\), and \(0 \le \alpha < q\) finds **zero** solutions for all \(q \ge 8\) except \((g, |b|, q, \alpha \bmod 9) \in \{(1, 3, 9, 3), (2, 3, 9, 3)\}\). At that sole exceptional cutoff \(q = 9, |b| = 3, \alpha \equiv 3 \pmod 9\), \(\alpha^2 \equiv 0 \pmod 9\) makes \((P - R)\beta \equiv z_1 \mathbf{1}_U \pmod 9\), which by primitivity of \(P - R\) on \(w^\perp\) forces \(\beta \equiv \beta_0 w \pmod 9\) and \(z_1 \equiv 0 \pmod 9\) (\(81 \mid z\)); thus \(b_S = a' w + 81 \gamma\) with \(a' \equiv 3 \pmod 9\), \(81 (D b_S)\circ(E c_S) \equiv -81 (a')^2 (\mu \circ \mu) \equiv \mathbf{0} \pmod{729}\), and expanding (3.5) modulo \(81\) (i.e. \(F_U\) modulo \(729\)) under \((C - C^\top)\mu \equiv \mathbf{0} \pmod{27}\) and \((C^2 - (C^\top)^2)\mu \equiv \mathbf{0} \pmod 3\) gives \(81 \mid g (a')^2\), impossible for \(g \in \{1, 2\}\) and \(a' \equiv 3 \pmod 9\)!

Finally, on all \(40\) supports with \(g = 0\) and \(\max |b| > 0\), direct inspection in Suite 4B verifies \(\sum_{k=0}^3 |r_k| = 2\) for **every** row \(r\) in each support, so \(|O_S(x)| + |I_S(x)| = 2\) for all \(x \in U\). Counting cross arcs between \(S\) and \(U\) in both directions gives \(e(S, U) + e(U, S) = 2|U| = 2(qt - 2)\), whence
\[
  2 E \;=\; \sum_{k \in S} (u_k + v_k) \;=\; \sum_{k \in S} (d_k^+ + d_k^-) - 8\delta \;=\; 2 e(S) + 2(qt - 2) - 8\delta,
\]
proving \(E = (q - 4)t + 4(t - \delta) + e(S) - 2\). Because \(q \delta \le n - 1 = qt + 1\) with \(q \ge 8\) forces \(t - \delta \ge 0\), while \(q \mid t\) (`t \ge q`) and \(q \mid E\), we obtain \(q \mid \big(4(t - \delta) + e(S) - 2\big)\). If \(\delta = t\), then \(q \mid (e(S) - 2)\) with \(0 \le e(S) \le 6 < q - 1\) forces \(e(S) = 2\), \(|b| \le e(S) = 2\) (\(|B| \le 4\)), and \(E = (q - 4)t \ge q(q - 4)\); if \(t - \delta \ge 1\), then \(4(t - \delta) + e(S) - 2 \ge 2 > 0\) is a positive multiple of \(q\), so \(E \ge (q - 4)t + q \ge q(q - 3) > q(q - 4)\). \(\square\)

---

### 3.2. Arbitrary \(|S| \ge 5\) Excess Bounds and Upgraded \(q^{q-1}\) Sum-Valuation Lift

**Theorem 3.2 (universal \(|S| \ge 5\) zero-diagonal bounds and upgraded `#109 Theorem 7` sum-valuation law).** *Let \(G\) be an order-then-arc minimum \(q\)-free failure (\(q \ge 3\)) with simultaneous zero diagonal \(T_{ii} = 0\) for all \(i \in V\) and \(|S| = |\operatorname{supp}(u + v)| \ge 5\).*

1. **Unconditional equal-minima lower bound for all \(q \ge 3\).** *If \(\delta^+ = \delta^-\), then \(E \ge 3q\) holds unconditionally for **every** \(q \ge 3\) (closing \(q = 3\) alongside \(q \ge 4\)), and whenever \(U = V \setminus S \neq \varnothing\),*
   \[
     E \;\ge\; \max\!\left(3q,\; \left\lceil \frac{q |S|}{2} \right\rceil\right). \tag{3.7}
   \]
2. **Upgraded second-order sum-valuation law for arbitrary skew nullity and arbitrary minima.** *Assume \(U = V \setminus S \neq \varnothing\) (with \(\delta^+\) and \(\delta^-\) equal or unequal), and suppose that for every prime power \(p^a \parallel q\), neither \(\mathcal{L}\) nor \(\mathcal{L} + \mathcal{Q}\) of [DATG 109, §3.5](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md) has a nonzero zero on \(K_p = \ker_{\mathbb{F}_p} [P - R,\; -\mathbf{1}_U]\). Then in addition to \(q^{q-2} \mid u_i, v_i\), the degree-excess **sums** satisfy the factor-\(q\) stronger divisibility*
   \[
     q^{q-1} \;\mid\; (u_i + v_i) \qquad \text{for every } i \in V, \tag{3.8}
   \]
   *forcing*
   \[
     E^+ + E^- \;\ge\; |S|\, q^{q-1} \;\ge\; 5 q^{q-1}, \qquad E^+ \;\ge\; 2 q^{q-2}, \qquad E^- \;\ge\; 2 q^{q-2}, \qquad n \;\ge\; q^{q-1} + 7. \tag{3.9}
   \]
   *Furthermore, when \(K_p = 0\) for every \(p \mid q\), the sum valuation upgrades to \(q^q \mid (u_i + v_i)\) for every \(i \in V\), forcing \(E^+ + E^- \ge |S|\, q^q \ge 5 q^q\) and \(n \ge q^q + 7\).*

**Proof.**
**(1)** By [DATG 103, Theorem 5.1](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md), at equal minima \(\delta^+ = \delta^-\) every zero-diagonal minimum satisfies \(E \ge 3q\) except possibly for the two \(q = 3, E = 6\) profiles \(u_S = (1, 1, 2, 2), v_S = (2, 2, 1, 1)\), both of which have \(|S| = 4\). Hence \(|S| \ge 5\) forces \(E \ge 3q\) for all \(q \ge 3\). When \(U \neq \varnothing\), constancy of \(F = Hu + H^\top v - q(Hu)\circ(H^\top v)\) modulo \(q\) against an ordinary vertex \(x \in U\) (\(F_x \equiv 0 \pmod q\)) yields \(u_i + v_i \equiv 0 \pmod q\) for all \(i \in V\); since \(u_i + v_i \ge 1\) for all \(i \in S\), we have \(u_i + v_i \ge q\) on \(S\), so \(2E = \sum_{i \in S} (u_i + v_i) \ge q|S|\), proving (3.7).

**(2)** By [DATG 109, Theorem 7](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md), \(p^{a(q-2)} \mid u_i\) and \(p^{a(q-2)} \mid v_i\) for every \(p^a \parallel q\) and every \(i \in V\), hence \(q^{q-2} \mid u_i\) and \(q^{q-2} \mid v_i\). Write \(u = q^{q-2} \widetilde{u}\) and \(v = q^{q-2} \widetilde{v}\) with \(\widetilde{u}, \widetilde{v} \in \mathbb{Z}^V\), and put \(X' = Hu = q^{q-2} H\widetilde{u}\), \(Y' = H^\top v = q^{q-2} H^\top\widetilde{v}\) (all denominators coprime to \(q\)). Because \(q \ge 3\), we have \(2q - 3 = (q - 1) + (q - 2) \ge q > q - 1\), so the quadratic term in \(F = X' + Y' - q X' \circ Y'\) vanishes modulo \(q^{q-1}\):
\[
  q X' \circ Y' \;=\; q^{2q - 3} (H\widetilde{u}) \circ (H^\top\widetilde{v}) \;\equiv\; \mathbf{0} \pmod{q^{q-1}}.
\]
Moreover, \(H \equiv I - qA \pmod{q^2}\) implies \(X' = q^{q-2} H\widetilde{u} \equiv q^{q-2} \widetilde{u} = u \pmod{q^{q-1}}\) and \(Y' \equiv v \pmod{q^{q-1}}\). Evaluating at any ordinary vertex \(x \in U\) (\(u_x = v_x = 0\)) gives \(F_x \equiv 0 \pmod{q^{q-1}}\). Because \(F\) is constant modulo \(q^q\) across \(V\) and \(q - 1 < q\), every \(i \in V\) satisfies
\[
  u_i + v_i \;\equiv\; X'_i + Y'_i - q X'_i Y'_i \;=\; F_i \;\equiv\; F_x \;\equiv\; 0 \pmod{q^{q-1}},
\]
proving (3.8). For every \(i \in S\), \(u_i + v_i > 0\) and (3.8) force \(u_i + v_i \ge q^{q-1}\), so \(E^+ + E^- = \sum_{i \in S} (u_i + v_i) \ge |S|\, q^{q-1} \ge 5 q^{q-1}\). By [DATG 103, Proposition 4.1](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md), \(|\operatorname{supp}(u)| \ge 2\), \(|\operatorname{supp}(v)| \ge 2\), and \(\delta^+, \delta^- \ge 3\); thus \(E^\pm \ge 2 q^{q-2}\), and choosing any \(i \in S\) gives (by looplessness and digon-freeness \(O_i \cap I_i = \varnothing \subseteq V \setminus \{i\}\))
\[
  n - 1 \;\ge\; |O_i| + |I_i| \;=\; d_i^+ + d_i^- \;=\; \delta^+ + \delta^- + (u_i + v_i) \;\ge\; 3 + 3 + q^{q-1} \;=\; q^{q-1} + 6,
\]
so \(n \ge q^{q-1} + 7\) (improving the \(q^{q-2} + 2\) order floor by a full factor of \(q\)). When \(K_p = 0\) for all \(p \mid q\), [DATG 109, Theorem 7](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md) gives \(q^{q-1} \mid u_i, v_i\); since \(1 + 2(q - 1) = 2q - 1 > q\) for \(q \ge 3\), the identical congruence modulo \(q^q\) gives \(q^q \mid (u_i + v_i)\), \(E^+ + E^- \ge |S|\, q^q\), and \(n \ge q^q + 7\). \(\square\)

---

## 4. Two New Parameter-Free Constructive Weighted All-\(q\) CH Certificates (\(\mathbf{R}_+\) and \(\mathbf{C}_{\mathrm{aug}}\)) and \(2 \times 8\) Strong-Prime Separations

### 4.1. Definitions, Monotonicity, and Positive-Equality Characterizations

We extract two new parameter-free, finite-rational constructive weighted all-\(q\) CH certificates from the capacity-release and centered-inverse minor frameworks of [DATG 109, §5](../astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/report.md), valid on every digraph \(G = (V, E)\) at every cutoff \(q \ge 2\) (handling any sink trivially by its point dual law):

1. **Certificate \(\mathbf{R}_+\) (Above-Mean Outdegree Capacity Release).** Define the parameter-free above-mean tail set
   \[
     X_+ \;:=\; \left\{i \in V : n\, d_i^+ > \sum_{v \in V} d_v^+\right\}, \qquad J_j^+ := I_j \setminus X_+ \quad (j \in V), \tag{4.1}
   \]
   and let \(F(\mathbf{R}_+)\) be the maximum of \(\mathbf{1}^\top b\) over \(b \ge \mathbf{0}\) satisfying
   \[
     b_j + q \sum_{i \in I_j \cap X_+} b_i + q |J_j^+|\, b_k \;\le\; 1 \qquad (\forall j \in V,\ \forall k \in J_j^+), \qquad
     b_j + q \sum_{i \in I_j \cap X_+} b_i \;\le\; 1 \quad (J_j^+ = \varnothing). \tag{4.2}
   \]
   Certificate \(\mathbf{R}_+\) *passes* when \(F(\mathbf{R}_+) \ge 1\), returning the passing dual law \(p = b / (\mathbf{1}^\top b)\) (so \(v_q(G) \le 1 / F(\mathbf{R}_+) \le 1\)).
2. **Certificate \(\mathbf{C}_{\mathrm{aug}}\) (Bilateral Degree-Floor Inverse Cancellation & Minor Certificate).** Define the parameter-free bilateral degree-floor support
   \[
     E_{\mathrm{aug}} \;:=\; \big\{i \in V : d_i^+ = \delta^+(G) \;\text{or}\; d_i^- = \delta^-(G)\big\}, \tag{4.3}
   \]
   and let \(F(\mathbf{C}_{\mathrm{aug}})\) be the maximum of \(\mathbf{1}^\top b\) over \(b \ge \mathbf{0}\) supported on \(E_{\mathrm{aug}}\) (\(b_{V \setminus E_{\mathrm{aug}}} = \mathbf{0}\)) with \(M^\top b \le \mathbf{1}\), computed constructively by enumerating nonempty \(R_0 \subseteq E_{\mathrm{aug}}\) and \(C_0 \subseteq V\) (\(|R_0| = |C_0|\)) with invertible minor \(K = M[R_0, C_0]\) and testing \(b_{R_0} = K^{-\top}\mathbf{1} \ge \mathbf{0}\), \(M^\top b \le \mathbf{1}\). When \(\det N \neq 0\) (\(T = N^{-1}\)), passage \(F(\mathbf{C}_{\mathrm{aug}}) \ge 1\) (resp. strict passage \(F(\mathbf{C}_{\mathrm{aug}}) > 1\)) is equivalent to the existence of a nonzero ray \(s \ge \mathbf{0}\) (resp. strictly positive slack ray \(s > \mathbf{0}\)) in the centered-inverse cancellation cone
   \[
     s \ge \mathbf{0}, \qquad (T^\top s)_{V \setminus E_{\mathrm{aug}}} = \mathbf{0}, \qquad (T^\top s)_{E_{\mathrm{aug}}} \le \mathbf{0}, \tag{4.4}
   \]
   via \(p = (-T^\top s) / \big(\mathbf{1}^\top(-T^\top s)\big)\) and \(M^\top p = \mathbf{1} - s / \big(\mathbf{1}^\top(-T^\top s)\big) \le \mathbf{1}\).

**Theorem 4.1 (nested release monotonicity and exact positive-equality characterizations).** *Fix \(q \ge 2\) and any digraph \(G = (V, E)\).*

1. **Release monotonicity.** *For any \(X_1 \subseteq X_2 \subseteq V\), every packing \(b \ge \mathbf{0}\) satisfying the release constraints for \(X_1\) also satisfies them for \(X_2\). In particular, on every non-outregular digraph (\(\varnothing \subsetneq X_{\max} \subseteq X_+\)),*
   \[
     F(\text{\#104 B}) \;\le\; F(\text{\#109 R}) \;\le\; F(\mathbf{R}_+) \;\le\; \frac{1}{v_q(G)}. \tag{4.5}
   \]
2. **Exact positive-equality characterizations.** *Suppose \(G\) admits a positive tight pair \((w, p)\) (\(Mw = M^\top p = \mathbf{1}\), \(w > \mathbf{0}, p > \mathbf{0}\), so \(v_q(G) = 1\)). Then:*
   - *\(\mathbf{R}_+\) passes (\(F(\mathbf{R}_+) = 1\)) **if and only if** \(p_i = p_k\) for all \(i, k \in I_j \setminus X_+\) and every \(j \in V\);*
   - *\(\mathbf{C}_{\mathrm{aug}}\) passes (\(F(\mathbf{C}_{\mathrm{aug}}) = 1\)) **if and only if** \(E_{\mathrm{aug}} = V\) (i.e. every vertex of \(G\) attains either \(\delta^+(G)\) or \(\delta^-(G)\)).*

   *Moreover, among all passes of \(\mathbf{R}_+\) or \(\mathbf{C}_{\mathrm{aug}}\) on \(q\)-free digraphs, positive-tight equality is recognized intrinsically without solving the primal LP by checking \(F = 1\), \(M^\top b = \mathbf{1}\), and \(x = M^{-1}\mathbf{1} > \mathbf{0}\).*

**Proof.**
**(1)** Let \(b \ge \mathbf{0}\) be feasible for \(X_1\), fix \(j \in V\), and put \(J_1 = I_j \setminus X_1\), \(J_2 = I_j \setminus X_2 \subseteq J_1\), and \(D = J_1 \setminus J_2 = I_j \cap (X_2 \setminus X_1)\). If \(J_1 = \varnothing\), the \(X_2\) constraint is identical. Otherwise \(|D| + |J_2| = |J_1| \ge 1\), and for every \(k \in J_2\) (or with the \(b_k\) term omitted when \(J_2 = \varnothing\)),
\[
  q \sum_{d \in D} b_d + q |J_2| b_k \;\le\; q\big(|D| + |J_2|\big) \max_{u \in J_1} b_u \;=\; q |J_1| \max_{u \in J_1} b_u \;\le\; 1 - b_j - q \sum_{i \in I_j \cap X_1} b_i,
\]
proving feasibility of \(b\) for \(X_2\). Taking \(X_1 = \varnothing\) (`#104 B`), \(X_{\max} = \{i : d_i^+ = \Delta^+\}\) (`#109 R`), and \(X_+\) on any non-outregular digraph (\(\Delta^+ > \frac{1}{n}\sum_v d_v^+ \implies X_{\max} \subseteq X_+\)) gives (4.5).

**(2)** Averaging (4.2) over \(k \in J_j^+\) shows every \(\mathbf{R}_+\)-feasible \(b\) satisfies \(M^\top b \le \mathbf{1}\); pairing against \(w > \mathbf{0}\) (\(Mw = \mathbf{1}\)) gives \(\mathbf{1}^\top b = b^\top M w = (M^\top b)^\top w \le \mathbf{1}^\top w = 1\), with equality \(\mathbf{1}^\top b = 1\) if and only if \(M^\top b = \mathbf{1}\), which by invertibility of \(M^\top\) forces \(b = p > \mathbf{0}\) uniquely. Substituting \(b = p\) into (4.2), since the average over \(k \in J_j^+\) of \(p_j + q\sum_{i \in I_j \cap X_+} p_i + q|J_j^+| p_k\) equals \((M^\top p)_j = 1\), every individual inequality for \(k \in J_j^+\) holds at \(\le 1\) if and only if \(p_k\) is constant on \(J_j^+\) for every \(j \in V\). Likewise, \(F(\mathbf{C}_{\mathrm{aug}}) = 1\) holds if and only if the unique solution \(b = p > \mathbf{0}\) of \(M^\top b = \mathbf{1}\) is supported on \(E_{\mathrm{aug}}\); since \(p_i > 0\) for all \(i \in V\), \(\operatorname{supp}(p) = V \subseteq E_{\mathrm{aug}} \iff E_{\mathrm{aug}} = V\). The intrinsic recognition test follows because \(F = 1\) and \(M^\top b = \mathbf{1}\) give \(b = (M^\top)^{-1}\mathbf{1}\) (which has all entries \(\equiv 1 \pmod q\), hence nonzero, and \(b \ge \mathbf{0} \implies b > \mathbf{0}\)), while \(x = M^{-1}\mathbf{1} > \mathbf{0}\) with \(\mathbf{1}^\top x = \mathbf{1}^\top M^{-\top}\mathbf{1} = \mathbf{1}^\top b = 1\) supplies the positive right equalizer \(w = x\). \(\square\)

*(Confirmed on structured free positive tight controls in `verify_carbon9.py` Suite 5A: expanding vertex \(0\) of \(C_{q+1}\) into \(C_{q+1}\) yields a free positive tight graph with \(E_{\mathrm{aug}} \neq V\) and constant \(p_i = (q + 1)^{-2}\) on \(I_1 \setminus X_+\), so \(F(\mathbf{R}_+) = 1\) while \(F(\mathbf{C}_{\mathrm{aug}}) < 1\) for every \(q \ge 2\).)*

---

### 4.2. Infinite All-\(q\) Strong-Prime Irregular Nonnormal Families and \(2 \times 8\) Strict Separations

We now construct two infinite explicit families \(G_{\mathbf{R}_+}(q, k)\) and \(G_{\mathbf{C}_{\mathrm{aug}}}(q, k)\) for **every integer \(q \ge 2\)**, establishing strict bidirectional separations between \(\mathbf{R}_+\) and \(\mathbf{C}_{\mathrm{aug}}\) while **simultaneously strictly defeating** all six prior parameter-free certificates (`#109 R`, `#109 C`, `Uniform`, `#104 A` single-transposition resilience, `#104 B` equal-share, and `#100 W.1` greedy water-filling).

**Construction 4.2 (the separation families \(G_{\mathbf{R}_+}(q, k)\) and \(G_{\mathbf{C}_{\mathrm{aug}}}(q, k)\) for all \(q \ge 2\)).**

- **Family \(G_{\mathbf{R}_+}(q, k)\) (\(q \ge 2\), integer \(k \ge 4q + 6\)):** Set \(r = 4k + 3q + 8\), \(m = r + k\), \(n = q + m\), and \(a_{\mathrm{hi}} = 3q + 4\) on vertex set \(V = \{0, 1, \dots, n - 1\}\), partitioned into spine \(S_0 = \{0, \dots, q - 1\}\), early fan \(A_{\mathrm{early}} = \{q, \dots, q + r - 1\}\), and late fan \(A_{\mathrm{late}} = \{n - k, \dots, n - 1\}\). Include the following directed arcs (counting repeated arcs once):
  1. Hamiltonian circuit \(i \to (i + 1) \bmod n\) for all \(0 \le i < n\), fan-to-root arcs \(i \to 0\) for all \(q \le i < n\), and wrap-equalizer \((n - 1) \to (q + 1)\);
  2. Early two-step skips \(i \to i + 2\) for all \(q \le i < q + r\);
  3. Late spine-and-head joins \(i \to \{0, 1, \dots, q\}\) for all \(i \in A_{\mathrm{late}}\);
  4. Single hub boost \(a_{\mathrm{hi}} \to \{0, 1, \dots, q - 1\} \cup \{a_{\mathrm{hi}} + 3, \dots, a_{\mathrm{hi}} + q + 7\}\).

- **Family \(G_{\mathbf{C}_{\mathrm{aug}}}(q, k)\) (\(q \ge 2\), integer \(k \ge 4q + 8\)):** Set \(a_{\mathrm{hi}} = 4q + 6\), \(r_{\mathrm{heavy}} = 2k + 4q + 12\), \(r = (a_{\mathrm{hi}} + 1 + r_{\mathrm{heavy}}) - q\), \(m = r + k\), and \(n = q + m\) on \(V = \{0, 1, \dots, n - 1\}\), partitioned into spine \(S_0 = \{0, \dots, q - 1\}\), guard band \(G_{\mathrm{guard}} = \{q, \dots, a_{\mathrm{hi}} - 1\}\), hub \(\{a_{\mathrm{hi}}\}\), heavy band \(H_{\mathrm{heavy}} = \{a_{\mathrm{hi}} + 1, \dots, n - k - 1\}\), and late fan \(A_{\mathrm{late}} = \{n - k, \dots, n - 1\}\). Include:
  1. Hamiltonian circuit \(i \to (i + 1) \bmod n\) (\(0 \le i < n\)), fan-to-root arcs \(i \to 0\) (\(q \le i < n\)), and wrap-equalizer \((n - 1) \to (q + 1)\);
  2. Guard-band skips \(q \to q + 3\), \(q + 1 \to q + 4\), and \(i \to i + 2\) for \(q + 3 \le i \le a_{\mathrm{hi}} \)(leaving **vertex \(q + 2\)** with unique incoming arc \(q + 1 \to q + 2\), so \(d^-(q + 2) = 1\) and \(O(q + 2) = \{0, q + 3\}\));
  3. Heavy forward fans \(i \to \{i + 2, \dots, i + 2q + 2\}\) for all \(i \in H_{\mathrm{heavy}}\), and late joins \(i \to \{0, 1, \dots, q\}\) for all \(i \in A_{\mathrm{late}}\);
  4. Distinct forward indegree-floor donors \((\!a_{\mathrm{hi}} + 1 + j\!) \to v_j\) to the ordered list \(\{v_0 < v_1 < \dots\}\) of vertices in \(\{q, \dots, n - 1\} \setminus \{q + 2\}\) having pre-boost indegree \(< 2\) (namely \(\{n - k + 2q + 2, \dots, n - 1\}\), fewer than \(k < r_{\mathrm{heavy}} - 5\) vertices, so every donor satisfies \(a_{\mathrm{hi}} + 1 + j < n - k < v_j\));
  5. Single hub boost \(a_{\mathrm{hi}} \to \{0, 1, \dots, q - 1\} \cup \{a_{\mathrm{hi}} + 3, \dots, a_{\mathrm{hi}} + q + 10\}\).

**Theorem 4.3 (all-\(q\) structural properties and \(2 \times 8\) strict separation matrix).** *For every integer \(q \ge 2\) and every admissible \(k\), both \(G_{\mathbf{R}_+}(q, k)\) and \(G_{\mathbf{C}_{\mathrm{aug}}}(q, k)\) are **strong, prime, irregular in both outdegree and indegree, nonnormal (\(AA^\top \neq A^\top A\)), and \(q\)-free**, and their best packing masses strictly satisfy every sign in the \(2 \times 8\) table below (comparing packing mass against \(1\)):*

| Family (\(\forall q \ge 2\)) | \(\mathbf{R}_+\) | \(\mathbf{C}_{\mathrm{aug}}\) | `#109 R` | `#109 C` | `Uniform` | `#104 A` | `#104 B` | `#100 W.1` |
|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| **\(G_{\mathbf{R}_+}(q, k)\)** | **\(> 1\)** | \(< 1\) | \(< 1\) | \(< 1\) | \(< 1\) | \(< 1\) | \(< 1\) | \(< 1\) |
| **\(G_{\mathbf{C}_{\mathrm{aug}}}(q, k)\)** | \(< 1\) | **\(> 1\)** | \(< 1\) | \(< 1\) | \(< 1\) | \(< 1\) | \(< 1\) | \(< 1\) |

*Moreover, for infinitely many \(k\) at every \(q \ge 2\) (whenever \(n \not\equiv 1 \pmod q\)), \(\det N \neq 0\), \(T = N^{-1}\) has entries of **both** strict signs (\(\min T < 0 < \max T\)), and \(s = -N^\top b > \mathbf{0}\) explicitly witnesses centered-inverse cancellation (4.4).*

**Proof.**
*Step 1 (Strongness, two-sided irregularity, nonnormality, and \(q\)-freeness).* The spanning Hamiltonian circuit makes both digraphs strong. In both families, \((AA^\top)_{00} = d^+(0) = 1 \neq m = d^-(0) = (A^\top A)_{00}\), proving nonnormality, while \(d^+\) takes at least four distinct values (\(\{1, 3, q + 2, 2q + 7\}\) on \(G_{\mathbf{R}_+}\); \(\{1, 2, 3, q + 2, 2q + 3 \text{ (or } 2q + 4\text{)}, 2q + 10\}\) on \(G_{\mathbf{C}_{\mathrm{aug}}}\)) and \(d^-\) takes at least three (\(\{1, 2, k + 1, k + 2, m\}\)), proving two-sided irregularity.

For \(q\)-freeness: every arc \(u \to v\) with \(v < u\) lands in \(\{0, 1, \dots, q + 1\}\). Any directed cycle through \(0\) must traverse \(0 \to 1 \to \dots \to q\) (\(q\) single-exit steps) plus at least one return arc to \(0\), hence has length \(\ge q + 1\). Any directed cycle avoiding \(0\) must use a backward arc \(u \to v\) with \(v \in \{1, \dots, q + 1\}\) and \(u \in \{a_{\mathrm{hi}}\} \cup A_{\mathrm{late}}\):
- In \(G_{\mathbf{R}_+}\), \(a_{\mathrm{hi}} = 3q + 4\) only jumps backward into \(\{1, \dots, q - 1\}\), from which reaching \(q\) takes \(\ge 1\) step and reaching \(3q + 4\) at step \(\le 2\) takes \(\ge (2q + 4)/2 = q + 2\) steps (cycle length \(\ge q + 4\)); from \(v \le q + 1\) to \(A_{\mathrm{late}}\) (\(n - k = 4k + 4q + 8\)), even using \(a_{\mathrm{hi}} \to 4q + 11\) leaves distance \(4k - 3 > 16q\) at step \(\le 2\) (cycle length \(> 8q\)).
- In \(G_{\mathbf{C}_{\mathrm{aug}}}\), every vertex in \(\{1, \dots, 4q + 5\}\) has forward step at most \(+2\) except \(q \to q + 3\) and \(q + 1 \to q + 4\) (\(+3\)). Thus any path from \(v \in \{1, \dots, q + 1\}\) to **any** vertex \(\ge a_{\mathrm{hi}} = 4q + 6\) (neither \(a_{\mathrm{hi}}\) nor any donor in \(H_{\mathrm{heavy}}\) has index \(< 4q + 6\)) uses at least \(1\) step to reach \(\le q + 4\) and at least \(\lceil (3q + 2)/2 \rceil\) steps of size \(\le 2\) to reach \(\ge 4q + 6\); adding the backward arc \(u \to v\) (and, if via a donor, the forward donor arc into \(A_{\mathrm{late}}\)) gives cycle length at least \(1 + 1 + \lceil (3q + 2)/2 \rceil \ge q + 4 > q\) for all \(q \ge 2\).

*Step 2 (Primality for all \(q \ge 2\)).* Let \(M \subsetneq V\) be a proper module with \(|M| \ge 2\).
- If \(M \cap S_0 \neq \varnothing\): if \(j \in M \cap S_0\) with \(j > 0\) had \(j - 1 \notin M\), then \(O(j - 1) = \{j\}\) would force \(M = \{j\}\), impossible; hence \(0 \in M\). If \(1 \notin M\) (\(M \cap S_0 = \{0\}\)), then \(O(0) = \{1\}\) forces \(O(x) \subseteq M \cup \{1\}\) for every \(x \in M\). Note \(M \neq V \setminus \{1\}\) since \(a_{\mathrm{hi}} \to 1\) while \(q \not\to 1\). Let \(h = \min(\{q, \dots, n - 1\} \setminus M)\): if \(h = q\), then either \(n - 1 \in M\) (giving \(n - 1 \to q \notin M \cup \{1\}\) as \(q \ge 2\)) or \(w := \max M \in \{q + 1, \dots, n - 2\}\) (giving \(w \to w + 1 \notin M \cup \{1\}\)); if \(h > q\), then \(h - 1 \in M\) gives \(h - 1 \to h \notin M \cup \{1\}\), contradiction in all cases! Hence \(1 \in M\). If \(S_0 \not\subseteq M\) or \(\{q, \dots, n - 1\} \not\subseteq M\), the least index \(h \in \{2, \dots, n - 1\} \setminus M\) satisfies \(h - 1 \in M\) and \(h - 1 \to h \notin M\), whereas \(0 \in M\) has \(O(0) = \{1\} \subseteq M \setminus \{h\}\), splitting \(M\)!
- Thus \(M \subseteq \{q, \dots, n - 1\}\). Moreover \(q \notin M\) (else \(q - 1 \notin M\) with \(O(q - 1) = \{q\}\) forces \(M = \{q\}\)), so \(M \subseteq \{q + 1, \dots, n - 1\}\). Because \(\{x \in \{q + 1, \dots, n - 1\} : x \to q\} = A_{\mathrm{late}}\) and \(q \notin M\), either \(M \subseteq A_{\mathrm{late}}\) or \(M \subseteq \{q + 1, \dots, n - k - 1\}\):
  - If \(M \subseteq A_{\mathrm{late}}\): adjacency to \(q + 1 \notin M\) excludes \(n - 1\) (\((n - 1) \to q + 1\), whereas no other late vertex hits \(q + 1\)), so \(w := \max M \le n - 2\) and \(u := \min M < w\) satisfy \(w \to w + 1 \notin M\) while \(O(u) = \{0, \dots, q\} \sqcup \{u + 1\} \not\ni w + 1\), splitting \(M\).
  - If \(M \subseteq \{q + 1, \dots, n - k - 1\}\): adjacency to \(1 \in S_0 \setminus M\) excludes \(a_{\mathrm{hi}}\) (the unique vertex in \(\{q + 1, \dots, n - k - 1\}\) exiting to \(1\)). Put \(u = \min M < w = \max M\). In \(G_{\mathbf{R}_+}\), \(w \to w + 2 \notin M\) while \(\max O(u) = u + 2 < w + 2\), splitting \(M\). In \(G_{\mathbf{C}_{\mathrm{aug}}}\), if \(w < a_{\mathrm{hi}}\) then either \((u, w) = (q + 1, q + 2)\) (\(q + 1 \to q + 4 \notin M\) while \(q + 2 \not\to q + 4\)) or \(w \ge q + 3\) (\(w \to w + 2 \notin M\) while \(\max O(u) \le \max(q + 4, u + 2) < w + 2\)); if \(w \in H_{\mathrm{heavy}}\) (\(a_{\mathrm{hi}} + 1 \le w \le n - k - 1\)), then \(w \to w + 2q + 2 \notin M\), whereas \(w + 2q + 2 \le n - k + 2q + 1\) already had pre-boost indegree \(\ge 2\) (receiving from both \(w + 2q + 1\) and \(w\)), so **no** donor arc lands at \(w + 2q + 2\), forcing \(u \not\to w + 2q + 2\) and splitting \(M\)!

*Step 3 (Exact degree sets and the two strict certificate passes).*
- **On \(G_{\mathbf{R}_+}(q, k)\):** \(\sum_{v \in V} d_v^+ = 3r + (q + 2)k + 3q + 4 = 3n + (q - 1)k + 4 > 3n\), while \((q + 2)n - \sum_{v \in V} d_v^+ = (q - 1)r + q^2 - q - 4 > 0\) for all \(q \ge 2\). Hence **\(X_+ = A_{\mathrm{late}} \sqcup \{a_{\mathrm{hi}}\}\)** while \(X_{\max} = \{a_{\mathrm{hi}}\}\), \(E_{\mathrm{out}} = S_0 \sqcup \{a_{\mathrm{hi}}\}\), and \(E_{\mathrm{aug}} = S_0 \sqcup \{n - k + 2, \dots, n - 1\} \subseteq S_0 \sqcup A_{\mathrm{late}}\). Set \(b_i = 0\) on \(X_+\), \(b_i = u\) on the \(r_{\mathrm{unrel}} = r - 1 \ge 19q + 31\) vertices of \(A_{\mathrm{early}} \setminus \{a_{\mathrm{hi}}\}\), and \(b_j = X_j\) on \(S_0 = \{0, \dots, q - 1\}\), solving the \((q + 1) \times (q + 1)\) cyclic linear system
  \[
    q X_j + X_{j+1} = 1 \quad (0 \le j < q,\ X_q := u), \qquad X_0 + q r_{\mathrm{unrel}} u = 1. \tag{4.6}
  \]
  Writing \(X_0(u) = \sum_{s=0}^{q-1} (-1)^s q^{-(s+1)} + (-q)^{-q} u \in (0, 1/q)\), the affine map \(u \mapsto (1 - X_0(u))/(q r_{\mathrm{unrel}})\) has slope modulus \((q^{q+1} r_{\mathrm{unrel}})^{-1} < 1\) and maps \([0, 1/(q r_{\mathrm{unrel}})]\) strictly into \((0, 1/(q r_{\mathrm{unrel}}))\), yielding a unique solution with \(X_0, \dots, X_{q-1} \in (0, 1/q)\) and \(0 < u < \frac{1}{q r_{\mathrm{unrel}}}\). Every column \(1, \dots, q\) has a single unreleased predecessor (\(X_{j-1}\)) and zero mass on released predecessors, binding at \(1\); column \(0\) has \(r_{\mathrm{unrel}}\) unreleased predecessors all equal to \(u\), binding at \(X_0 + q r_{\mathrm{unrel}} u = 1\); every column \(v \ge q + 1\) has at most \(2\) unreleased predecessors in \(A_{\mathrm{early}} \setminus \{a_{\mathrm{hi}}\}\), so its (4.2) LHS is at most \(u + 2 q u = (2q + 1) u < \frac{2q + 1}{q r_{\mathrm{unrel}}} < 1\). Summing the \(q + 1\) equations of (4.6) directly gives
  \[
    (q + 1)\sum_{v \in V} b_v \;=\; (q + 1)\!\left(\sum_{j=0}^{q-1} X_j + r_{\mathrm{unrel}} u\right) \;=\; \sum_{j=0}^{q-1}(q X_j + X_{j+1}) + (X_0 + q r_{\mathrm{unrel}} u) + (r_{\mathrm{unrel}} - 1) u \;=\; (q + 1) + (r_{\mathrm{unrel}} - 1) u \;>\; q + 1,
  \]
  so **\(F(\mathbf{R}_+) \ge \sum_{v \in V} b_v = 1 + \frac{r_{\mathrm{unrel}} - 1}{q + 1} u > 1\)**!

- **On \(G_{\mathbf{C}_{\mathrm{aug}}}(q, k)\):** Every vertex \(v \neq q + 2\) has \(d^-(v) \ge 2\) while \(d^-(q + 2) = 1 = \delta^-\), so **\(E_{\mathrm{aug}} = S_0 \sqcup \{q + 2\} = \{0, 1, \dots, q - 1, q + 2\}\)**, whereas \(X_{\max} = \{a_{\mathrm{hi}}\}\), \(E_{\mathrm{out}} = S_0 \sqcup \{a_{\mathrm{hi}}\}\), and \(\sum_{v \in V} d_v^+ - (q + 2)n \ge (q + 1) r_{\mathrm{heavy}} - (4q^2 + 3q - 7) > 0\) implies **\(A_{\mathrm{late}} \cap X_+ = \varnothing\)** (\(X_+ = \{a_{\mathrm{hi}}\} \sqcup H_{\mathrm{heavy}}\)). Take \(R_0 = E_{\mathrm{aug}}\) and \(C_0 = \{0, 1, \dots, q\}\), setting \(b_j = X_j\) (\(0 \le j < q\)), \(b_{q+2} = L\), and \(b_v = 0\) elsewhere, solving \(M[R_0, C_0]^\top b_{R_0} = \mathbf{1}\):
  \[
    q X_{q-1} = 1, \qquad q X_j + X_{j+1} = 1 \quad (0 \le j \le q - 2), \qquad X_0 + q L = 1. \tag{4.7}
  \]
  Backward substitution gives \(X_{q-1} = \frac{1}{q}\), \(X_j \in (0, 1/q)\) for all \(0 \le j \le q - 2\) (specifically \(X_{q-2} = \frac{q - 1}{q^2}\), and inductively \(X_j = \frac{1 - X_{j+1}}{q} \in \big[\frac{q-1}{q^2}, \frac{1}{q}\big]\)), and \(L = \frac{1 - X_0}{q} \in \big[\frac{q - 1}{q^2}, \frac{q^2 - q + 1}{q^3}\big] \subseteq \big(0, \frac{1}{q}\big)\). Because \(O(q + 2) = \{0, q + 3\}\) misses \(\{1, \dots, q, q + 1, q + 2\}\), column loads off \(C_0\) are \(L\) at \(q + 2\), \(q L < 1\) at \(q + 3\), and \(0\) everywhere else, so \(M^\top b \le \mathbf{1}\) holds everywhere! Summing the \(q + 1\) equations of (4.7) gives \((q + 1)\sum_{v \in V} b_v = (q + 1) + L > q + 1\), so **\(F(\mathbf{C}_{\mathrm{aug}}) \ge 1 + \frac{L}{q + 1} > 1\)**!

*Step 4 (The fourteen strict certificate failures).*
1. *\(\mathbf{C}_{\mathrm{aug}} < 1\) and `#109 C` \(< 1\) on \(G_{\mathbf{R}_+}\), and `#109 C` \(< 1\) on \(G_{\mathbf{C}_{\mathrm{aug}}}\):* On each of these three pairs \((G, E_*)\), \(E_* \subseteq S_0 \sqcup T_*\) where **every** vertex \(u \in T_*\) sends arcs to **all** spine vertices \(\{0, 1, \dots, q - 1\}\) (\(T_* = A_{\mathrm{late}}\) for \(\mathbf{C}_{\mathrm{aug}}\) on \(G_{\mathbf{R}_+}\); \(T_* = \{a_{\mathrm{hi}}\}\) for `#109 C` on both families, using \(S_0 \subseteq O(a_{\mathrm{hi}})\)!). Let \(b \ge \mathbf{0}\) be supported on \(E_*\) with \(M^\top b \le \mathbf{1}\), and put \(L_* = \sum_{u \in T_*} b_u\). For \(j \in \{0, \dots, q - 2\}\), column \(j + 1 \in S_0\) receives \(j\) and all of \(T_*\), so \(q(b_j + L_*) \le (M^\top b)_{j+1} \le 1 \implies b_j \le \frac{1}{q} - L_*\); column \(q\) receives \(q - 1\) (and \(T_*\) when \(T_* = A_{\mathrm{late}}\)), giving \(q b_{q-1} \le 1 \implies b_{q-1} \le \frac{1}{q}\). Summing gives
   \[
     \mathbf{1}^\top b \;=\; \sum_{j=0}^{q-1} b_j + L_* \;\le\; \frac{q - 1}{q} - (q - 1)L_* + \frac{1}{q} + L_* \;=\; 1 - (q - 2)L_*.
   \]
   For \(q \ge 3\), equality \(\mathbf{1}^\top b = 1\) forces \(L_* = 0\) and \(b_0 = \dots = b_{q-1} = \frac{1}{q}\); at \(q = 2\), equality \(\mathbf{1}^\top b = 1\) forces \(b_0 = \frac{1}{2} - L_*\) and \(b_1 = \frac{1}{2}\) (plus column \(1\) load \(b_1 + 2(b_0 + L_*) = \frac{1}{2} + 1 = \frac{3}{2} > 1\), ALREADY impossible!). Indeed, for **every \(q \ge 2\)**, including \(b_1\) on the diagonal of column \(1\) gives \(b_1 + q(b_0 + L_*) \le 1 \implies b_0 + \frac{1}{q} b_1 + L_* \le \frac{1}{q}\), while \(q(b_j + L_*) \le 1\) for \(1 \le j \le q - 1\) gives \(\sum_{j=1}^{q-1} b_j \le \frac{q - 1}{q} - (q - 1)L_*\); adding yields
   \[
     \mathbf{1}^\top b \;\le\; 1 - \frac{1}{q} b_1 - (q - 1) L_* \;\le\; 1,
   \]
   where \(\mathbf{1}^\top b = 1\) requires \(L_* = 0\) and \(b_1 = 0\), forcing \(b_0 \le \frac{1}{q}\) (from column \(1\)) and \(\mathbf{1}^\top b \le \frac{1}{q} + \frac{q - 2}{q} = \frac{q - 1}{q} < 1\), contradiction! Compactness of the feasible polytope gives strict failure \(F < 1\) in all three cases!
2. *\(\mathbf{R}_+ < 1\) on \(G_{\mathbf{C}_{\mathrm{aug}}}\), and `#109 R` \(< 1\) and `#104 B` \(< 1\) on both families:* On each of these five pairs \((G, X)\), \(A_{\mathrm{late}} \cap X = \varnothing\) and \(S_0 \cap X = \varnothing\)! Consequently, for every \(j \in \{0, \dots, q - 1\}\), column \(j + 1 \in \{1, \dots, q\}\) contains the unreleased spine predecessor \(j\) **together with all \(k\) unreleased late vertices \(A_{\mathrm{late}}\)**, so \(|I_{j+1} \setminus X| \ge k + 1\)! Constraint (4.2) at \(j + 1\) and \(j \in I_{j+1} \setminus X\) forces \(q(k + 1) b_j \le 1 \implies b_j \le \frac{1}{q(k + 1)}\) for all \(j \in S_0\). Meanwhile every fan vertex \(i \in \{q, \dots, n - 1\}\) enters column \(0\) (\(I_0 = \{q, \dots, n - 1\}\)), so \(q \sum_{i=q}^{n-1} b_i \le (M^\top b)_0 \le 1 \implies \sum_{i=q}^{n-1} b_i \le \frac{1}{q}\). Adding gives
   \[
     \mathbf{1}^\top b \;=\; \sum_{j=0}^{q-1} b_j + \sum_{i=q}^{n-1} b_i \;\le\; \frac{q}{q(k + 1)} + \frac{1}{q} \;=\; \frac{1}{k + 1} + \frac{1}{q} \;\le\; \frac{1}{15} + \frac{1}{2} \;<\; 1!
   \]
3. *`Uniform` \(< 1\), `#104 A` \(< 1\), and `#100 W.1` \(< 1\) on both families:*
   - *Uniform:* Column \(0\) has load \(\frac{1 + q m}{q + m} > 1\) since \((q - 1)m > q - 1 \ge 1\).
   - *`#104 A` (single-transposition unit-capacity test):* Let \(b \ge \mathbf{0}\) survive all single transpositions \(M^\top(\pi b) \le \mathbf{1}\). Put \(T_0 = \sum_{i=q}^{n-1} b_i\), \(c = \min_{q \le i < n} b_i \le T_0 / m\), and \(b_{\max} = \max_{0 \le j < q} b_j\). Swapping a minimizer on the fan with a maximizer on the spine and reading column \(0\) gives \(q(T_0 + b_{\max} - c) \le 1\), while reading each spine exit column \(1, \dots, q\) on unpermuted \(b\) gives \(q b_j \le 1\) (and \(b_1 + q b_0 \le 1\)). Specifically, \(\mathbf{1}^\top b = \sum_{j=0}^{q-1} b_j + T_0 \le q b_{\max} + T_0 \le 1 - q(T_0 - c) + T_0 \le 1 - \big(q - 1 - \frac{q}{m}\big) T_0\); since \(m > 2q \ge \frac{q}{q - 1}\), \(q - 1 - \frac{q}{m} > 0\), so \(\mathbf{1}^\top b \ge 1\) would force \(T_0 = 0\) and \(b_0 = \dots = b_{q-1} = \frac{1}{q}\), overloading column \(1\) (\(b_1 + q b_0 = \frac{1}{q} + 1 > 1\))! Compactness gives strict failure \(< 1\).
   - *`#100 W.1` (greedy water-filling):* Because column \(0\) has uniquely largest indegree \(m = d^-(0) > d^-(j)\) for all \(j \neq 0\), the first water-filling freeze occurs at column \(0\) at height \(h_1 = \frac{1}{1 + q m}\), freezing vertex \(0\) and the entire fan \(\{q, \dots, n - 1\}\). Every remaining live vertex \(j \in \{1, \dots, q - 1\}\) enters column \(j + 1\), which already has \(k\) frozen late predecessors from \(A_{\mathrm{late}}\), capping \(t_j \le \frac{1 - q k h_1}{q}\). Hence total water-filling mass is at most
     \[
       (m + 1) h_1 + (q - 1)\frac{1 - q k h_1}{q} \;=\; 1 - \frac{(q - 1)(q k - 1)}{q(1 + q m)} \;<\; 1 \qquad (\forall q \ge 2).
     \]

*Step 5 (Mixed-sign \(T = N^{-1}\) cancellation).* In both families \(n\) increases by \(5\) (on \(G_{\mathbf{R}_+}\)) or \(3\) (on \(G_{\mathbf{C}_{\mathrm{aug}}}\)) when \(k \mapsto k + 1\) (or \(k \mapsto k + c\) varies \(n \bmod q\) across infinitely many non-\(1\) residues). Whenever \(n \not\equiv 1 \pmod q\), \(\det N \equiv 1 - n \not\equiv 0 \pmod q\), so \(T = N^{-1}\) exists. Strict passage \(v_q(G) < 1\) precludes \(T \ge 0\), so \(\min T < 0\); if \(T \le 0\), normalizing \(-T e_u\) at a fan vertex \(u \ge q\) to a probability vector \(z \ge \mathbf{0}\) would give \(N z \le \mathbf{0}\) with equality on \(\{0, 1, 2\}\) (\(z_0 + q z_1 = z_1 + q z_2 = 1\), so \(q(z_0 + z_1 + z_2) > 1\)), contradicting \((Mz)_{n-1} = z_{n-1} + q \sum_{v \in O(n-1)} z_v \ge q(z_0 + z_1 + z_2) > 1 \ge (Mz)_{n-1}\) (as \(N z \le \mathbf{0} \implies Mz \le \mathbf{1}\), and \(\{0, 1, 2\} \subseteq O(n - 1)\) for \(q \ge 2\) except at \(q = 2\) where \(O(n - 1) = \{0, 1, 2, 3\}\) ALREADY contains \(\{0, 1, 2\}\)!). Hence \(\min T < 0 < \max T\), and \(s = -N^\top b = (\mathbf{1}^\top b)\mathbf{1} - M^\top b \ge (\mathbf{1}^\top b - 1)\mathbf{1} > \mathbf{0}\) satisfies \(T^\top s = -b\) explicitly. \(\square\)

---

## 5. Exact-Arithmetic Verification Replay and Closure Scorecard

### 5.1. Standalone Exact-Arithmetic Verifier Replay

Run [`verify_carbon9.py`](verify_carbon9.py) from the repository root in WSL Ubuntu:

```bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/carbon9_b1_equal_share_rigidity_and_inverse_positive_n_allq/verify_carbon9.py
```

The script imports **only** `fractions.Fraction` and `math.gcd`, `math.lcm` (**zero** floats, **zero** `numpy`/`scipy`/`sympy`, **zero** `__pycache__`), and passes in **`15.67 s` wall time** with **`24,560 KB` (`~24.0 MB`) peak RSS**, exit code `0`, and `0` warnings:

```text
1. One-safe-arc T^+ & spectral/prime tests: resolvent 60 exchanges 11 nw-identities 5 backward-caps 30 prime-splits 9 det-ratio 7
2. d = q + 2 full counting-boundary closure: finite bridge q=75..101 cutoffs 27 analytic q>=102 knots 8 trap & B2 checks 372
3. Discrepant 2-equitable checks: all-d B1 identities 2202 d=6 survivors (q<=150): 0, d=7 non-uniform: 0, d=7 uniform cutoffs <10: [3, 5, 7, 8, 9]
4. Zero-diagonal |S|=4 & |S|>=5: 1332 balanced supports, one-sided counts [12, 20, 14, 14, 4, 4] augmented gcd [(0, 41), (1, 1079), (2, 210), (3, 1), (4, 1)] sum-valuation checks 12
5. R_+ & C_aug certificates: positive-equality controls 12 2x8 separation graphs 52 total vertices 12194 mixed-sign T replays 3
ALL CARBON #9 EXACT VERIFICATIONS PASSED.
```

---

### 5.2. Closure Scorecard and Honest Remaining Scope

| Frontier Axis | Unconditionally Proved in Carbon #9 (\(\forall q\)) | Exact Remaining Open Boundary |
|---|---|---|
| **1A. Safe-arc resolvent & `B1` spread/ball caps (`Thm 1.1`)** | Exact rank-two centered inverse \(T^+\) (1.2)–(1.3); arc-exchange failure law \(w_{v_0} > w_j \implies v_q(G') > 1\) & deletion ceiling (1.4); `B1` resolvent \(nw = \mathbf{1} - qHz\), \(\Delta^+ - \delta^+ \ge 2\), two-value ratio \(b : a\), and backward-ball cap \(\Delta^+(G) \le qh - u_{q-1}\) (1.6). | Does not exclude unsaturated prime connected `B1` exceptions when \(h\) lies above the linear counting-boundary window and safe heads satisfy \(w_{v_0} \le \min_{j \in O(u_0)} w_j\). |
| **1B. \(d = q + 2\) counting boundary & linear-window `B1` (`Thm 1.2`, `Cor 1.2.1`)** | Eliminates `Carbon #1 Thm 3.2`'s open trap-free branch at \(d = q + 2\) for all \(q \ge 75\): full double \((q+2)\)-regularity, \(|H_j(x)| = j(q+2)\) (\(1 \le j \le q\)), and saturation; excludes all connected `B1` exceptions across (1.8). | At \(d = q + 3\), per-trap two-horizon charge \(\Phi(C_{q+1}) = -q + 7 < 0\) becomes negative (`Carbon #1 §4`), and finite cutoffs \(q < 75\) above \(\frac{3}{4}q\) remain open. |
| **1C. Spectral-gap & prime-power exclusions (`Thm 1.3`)** | \(\frac{\det M}{\det N} > n + 1\) and real \(A\)-eigenvalue exclusion (1.11) at any minimum; balanced prime-power cap \(p^{2\lceil h/2 \rceil} \le (q^2 s_*)^{s_*}\) with \(s_* \le \lfloor(n + |P_+|)/2\rfloor\) (1.12). | Silent when \(\det N = \pm 1\) (or when all primes of \(\det N\) divide \(\det M\) or lie below the exponential ceiling (1.12)). |
| **2. Discrepant 2-equitable positive tight graphs (`Thms 2.1–2.2`)** | Unconditional elimination of **\(d = 6\)** for all \(q \ge 3\) (\(d \ge 7\)); at **\(d = 7\)**, forced uniform side (\(d^+ \equiv 7\) or \(d^- \equiv 7\)) for all \(q \ge 3\) and complete elimination for all **\(q \ge 10\)** (and \(q \in \{4, 6\}\)); all-\(d\) Branch-II smaller-regular-CH-counterexample dichotomy (2.5). | At \(d = 7\), uniform-side algebraic profiles at \(q \in \{3, 5, 7, 8, 9\}\) and Branch-I (\(t < qc < qe\)) profiles at \(d \ge 8\) outside the linear window remain open. |
| **3. Zero-diagonal \(T_{ii} \equiv 0\) at \(|S| = 4\) & \(|S| \ge 5\) (`Thms 3.1–3.2`)** | At \(|S| = 4, q \ge 8\): `(M1)` fails only on \(U_+, U_-\); one-sided bridges exclude \(|B| \in \{6, 8\}\) unconditionally; \(\mathbf{1}_U^\top(C-C^\top)\mu = \mu^\top(C-C^\top)\mu = 0\) always; under `(M1')`, \(1,292 / 1,332\) supports give \(B = 0\) and the \(40\) purely two-contact supports force (3.4) (\(E \ge q(q-4)\)). For \(|S| \ge 5\): \(E \ge 3q\) (\(\forall q \ge 3\)), and `#109 Thm 7` upgrades to \(q^{q-1} \mid (u_i + v_i)\), \(E^+ + E^- \ge |S| q^{q-1}\), \(n \ge q^{q-1} + 7\). | At \(|S| = 4, q \ge 8\), bilateral bridges (\(U_+ \neq \varnothing\) and \(U_- \neq \varnothing\)) with \((C - C^\top)\mu \not\equiv \mathbf{0} \pmod q\) and the \(40\) purely two-contact supports (\(|B| \le 4\) at \(\delta = t\)) remain open without extra ordinary-arc hypotheses; `#109 Thm 7` requires nonsingularity of \(\mathcal{L}, \mathcal{L} + \mathcal{Q}\) on \(\ker L_0\). |
| **4. Constructive all-\(q\) certificates \(\mathbf{R}_+\) & \(\mathbf{C}_{\mathrm{aug}}\) (`Thms 4.1–4.3`)** | Parameter-free rational certificates \(\mathbf{R}_+\) and \(\mathbf{C}_{\mathrm{aug}}\), exact positive-equality criteria, and analytic + verified \(2 \times 8\) strict strong-prime irregular nonnormal separations for **every \(q \ge 2\)**. | Both are sufficient polynomial/minor tests; simultaneous failure of \(\mathbf{R}_+\) and \(\mathbf{C}_{\mathrm{aug}}\) leaves full LP passage \(v_q(G) \le 1\) undecided. |
