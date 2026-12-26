# Positive-Excess Group-Free Directed Freiman–Plünnecke Theory, Cyclic-Layer Tower Rigidity, and Markov / Multi-Step Fiber-SOS Weighted All-\(q\) CH Certificates

**Neon #2 · All-Cutoff Pure Sovereign DATG Investigation · Integers \(q \ge 2\)**

**Scope.** Finite nonempty simple digraphs at all integer cutoffs \(q \ge 2\). Every theorem below has a complete, self-contained mathematical proof in pure directed algebraic and combinatorial graph theory (Sovereign DATG), paired with a standalone zero-float standard-library exact-arithmetic verifier [`verify_neon2.py`](./verify_neon2.py). No external numerical solver, floating-point approximation, Lean file edit, or \(q \in \{3, 4\}\)-only micro-casework is used. Unrestricted Caccetta–Häggkvist (CH), unrestricted weighted CH for \(q \ge 3\), and general intermediate-excess digraphs outside the proved low-excess, high-average-excess, and zero-excess structural regimes remain open and are demarcated honestly in the closure scorecard (§5).

---

## Abstract

Building directly beyond `Carbon #7 §3`, `DATG #106 §2`, `DATG #44`, and `DATG #108`, we establish four interconnected all-\(q\) (\(q \ge 2\)) advances in group-free directed additive combinatorics and constructive Fiber-SOS weighted CH certificates:

1. **Positive-Excess Group-Free Directed Freiman–Plünnecke Theory without Order or Degree Caps (§1).** `Carbon #7 Theorem 3.1` proved that zero 2-step doubling excess (\(|H_2(x)| \le 2d\)) with acyclic first layers \(D[O_x]\) forces pairwise disjointness of all \(q\) sink shells and \(n \ge qd + 1\). We lift this to positive excess \(|H_2(x)| \le 2d + t\) (\(t \ge 1\)) and localized single-orbit regimes across arbitrary order \(n\) and arbitrary degree \(d\):
   - **Absorbing-Tube Degree-Loss Theorem and Single-Orbit Localization (Theorem 1.1).** On any \(d\)-out-regular spanning subgraph \(D' \subseteq D\), at a minimal shell-collision gap \(r = b - a \ge 2\) along an orbit \(x_0, \dots, x_L\) of acyclic first layers with excess \(\le t\), an exact cancellation of \(O_y \cap E(x_b) \cap U\) bounds the exterior loss of the last shell by \(2t\) (not \(3t\) or \((r+1)t\)): every vertex of \(U_{r-1}\) retains internal outdegree \(\ge d - t\) in \(D'[U]\), and every vertex of the final shell \(O_{x_b}\) retains internal outdegree **\(\ge d - 2t\)** (sharp!). As an immediate \(t = 0\) corollary, even a **single** \(q\)-step zero-excess sink-orbit forces \(n \ge qd + 1\) unconditionally—closing all strong `QFree(q)` digraphs with at most one positive-excess vertex or any sink-cycle \(C\) having average 2-step excess \(< 1/q\) (**Corollary 1.1**).
   - **Two Self-Contained Universal All-\(q\) Order Bounds (Lemma 1.2).** We prove (A) a sharp **Acyclic-First-Layer Ball-Growth Ladder** \(c_1 = 1, c_2 = 2, c_3 = \frac{8}{3}\) (with exact convex dependence \(|H_3(x)| \ge \frac{3 m_2^2 + 2 d m_2 + m_2}{4 m_2 - 2 d}\) on \(m_2 = |H_2(x)|\)), \(c_4 = \frac{52}{15}\), and \(c_j = \frac{j}{2} + \frac{22}{15}\) for \(4 \le j \le \lceil q/2 \rceil\), giving \(|V(G)| > (\frac{q}{2} + \frac{44}{15})\delta^+(G) + 1\) for all \(q \ge 8\) (and \(\frac{14}{3}, \frac{16}{3}, \frac{92}{15}\) at \(q = 5, 6, 7\)); (B) an elementary 18-line **Sublinear-Loss All-\(q\) Order Bound** (requiring no acyclicity!) \(|H_t(o)| \ge a_q t \delta^+(G)\) and \(|V(G)| \ge a_q q \delta^+(G) + 1\) with \(a_q = 1 - O(q^{-1/2})\); and (C) a self-contained **Half-Radius Copy-Completion Lemma** covering \(q \ge 2d - 4\).
   - **Unconditional All-\(q\), All-\(d\) Unit-Excess Closure (Theorem 1.3).** Under unit 2-step excess \(|H_2(x)| \le 2d + 1\) and acyclic \(D[O_x]\), **for every \(q \ge 2\) and every \(d \ge 1\)** (arbitrary order \(n\), no strong connectivity required), the ladder bound meets the half-radius range \(q \ge 2d - 4\) with **zero gap**, proving \(|H_j(x)| \ge j d\) (\(\forall 1 \le j \le \lceil q/2 \rceil\)), \(r_{\min}(D', f) \ge \lceil q/2 \rceil\) whenever \(d \ge \lfloor q/2 \rfloor + 3\), and **\(n \ge qd + 1\) unconditionally**.
   - **General Positive-Excess Linear Lower Bounds and Two-Ended Squeeze (Theorem 1.4).** For general \(t \ge 1\) and \(d > 2t\), we replace the exponential upper bound of `Carbon #7 Theorem 3.1(4)` with explicit linear lower bounds \(r_{\min} \ge \lceil (c_{\lfloor q/2 \rfloor} + c_{\lceil q/2 \rceil})(1 - \frac{2t}{d}) \rceil - 1\) (all \(q \ge 5\)) and \(r_{\min} \ge \lceil a_q (1 - \frac{2t}{d}) q \rceil - 1\) (forcing \(n \ge qd + 1\) in the \(q\)-independent linear-in-\(d\) regime \(t \le (\frac{1}{4} - O(q^{-1/2}))d\)). Pairing our low-excess tube bound with convexity + Jensen of \(|H_3(x)|\) squeezes arbitrary-degree acyclic-first-layer CH from **both ends**: at \(q = 5\), either pointwise \(t \le \frac{5}{28} d \approx 0.1786\,d\) or average 2-step excess \(\bar{\tau} \ge \frac{\sqrt{30} - 4}{7} d \approx 0.2110\,d\) forces \(n \ge 5d + 1\) (and at \(q = 6\), pointwise \(t \le \frac{7}{32} d = 0.21875\,d\) or average \(\bar{\tau} \ge \frac{\sqrt{7} - 1}{3} d \approx 0.5486\,d\) forces \(n \ge 6d + 1\)).

2. **Relaxing Acyclicity of \(D[O_x]\): Automatic Acyclicity Through \(d \le q + 1\) and Blow-Up Tower Rigidity (§2).** Removing the acyclicity hypothesis from `Carbon #7 Theorem 3.1`:
   - **Automatic Acyclicity Through \(d \le q + 1\) (Theorem 2.1).** For every \(q \ge 3\) and every \(d \le q + 1\), any strongly connected `QFree(q)` digraph of arbitrary order \(n\) with \(\delta^+(D) \ge d\) and \(|H_2(x)| \le 2d\) everywhere has **every first layer \(D[O_x]\) automatically acyclic**—no \(C_{q+1}\) trap can survive—forcing \(|H_j(x)| = j d\) (\(\forall 1 \le j \le q\)) and \(n \ge qd + 1\). The threshold \(q \ge 3\) is sharp: at \(q = 2, d = 3\), the Paley tournament \(QR_7\) has \(D[O_x] \cong C_3\) and \(|H_2(x)| = 6 = 2d\).
   - **Blow-Up Hierarchy Rigidity (Theorem 2.2).** At the exact tower threshold \(d = q + 2\), whenever some vertex \(x\) has a cyclic terminal SCC \(K_x \subseteq O_x\) of order \(q + 1\) with either \(|O(K_x) \setminus K_x| = q + 1\) (all \(q \ge 2\)) or \(d_x^+ = q + 2\) (all \(q \ge 4\)), \(D\) is rigidly forced to be the cyclic blow-up **\(D \cong C_m[C_{q+1}]\)** (\(m \ge q + 1\)), still satisfying \(|H_j(x)| = jd\) (\(\forall 1 \le j \le q\)) and \(n = m(q + 1) \ge qd + 1\) (tight iff \(D \cong T_2 = C_{q+1}[C_{q+1}]\)). The same propagation classifies the higher blow-up hierarchy \(C_m[H_0, \dots, H_{m-1}]\) at \(d = (q + 1)d_0 + 1\) (\(d_0 \le 5\) or \(q \ge 2d_0 - 4\)), while \(\operatorname{Cay}(\mathbb{Z}_9, \{1, 2, 3, 5\})\) proves sharpness at \(q = 2, d = 4\).

3. **Upgraded Markov-Selector and Multi-Step Block Fiber-SOS Certificates (`Certificate MGF`, §3).** Generalizing `Carbon #7 Theorem 3.2`:
   - **Unified Markov / Multi-Step Block / Weighted Fiber-SOS + Asymmetric Laplacian Absorption (Theorem 3.1).** For any row-stochastic family \(Q_0 = I, Q_1, \dots, Q_{q-2}\) with \(\operatorname{supp}(Q_t) \subseteq H_t\) (including Markov chains \(Q_t = P^t\) supported on \(A\)), any partition \(\mathcal{B}\) of \(\{1, \dots, q - 2\}\), and positive diagonal weights \(D_B > 0\), we derive the exact identity `(MGF-2)` and the rational PSD Gram decomposition `(MGF-SOS)`, sharpening `Carbon #7`'s `(GF-Crit)` collision coefficient by a factor of \(2\), creating **strictly positive diagonal surplus** \(\frac{|B|}{2}(1 - \|\overline{Q}_{B, x:}\|_2^2) > 0\), cutting shared-fiber collisions by \(|B|\) (block coupling) and \(1/k\) (Markov splitting), and absorbing negative off-diagonal remainders via exact rational asymmetric Laplacian squares \(\mathcal{P}^{\mathrm{Lap}}\).
   - **Exact Positive-Equality Characterization (Theorem 3.2).** Positive tightness under pure unabsorbed unweighted Fiber-SOS forces complete de-randomization into deterministic permutations; with Laplacian absorption it forces exact **Markov stationarity** \(\overline{Q}_B^\top w = D_B^{-1} w\) and edge-ratio rigidity \(w_u = \alpha_{uv} w_v\); and genuinely fractional stationary kernels *do* attain positive equality under DNN `Certificate MGF`, witnessed constructively on \(I(7, 2)\) at \(q = 3\) by an exact rational \(LDL^\top\) PSD factorization of \(\mathcal{K}_{P_{1/10}}\) (rank \(6\), kernel \(\operatorname{span}(\mathbf{1})\)).
   - **Strict All-\(q\) Separations (Theorems 3.3–3.4).** On an explicit infinite family \(F_{\mathrm{MGF}}(q)\) (\(q \ge 2\)) of strong, prime, two-sided irregular, nonnormal `QFree(q + 2)` digraphs of order \(O(q)\), we prove that for every \(q \ge 3\), the uniform dual, `DATG #98` Certs A & B, `DATG #108` Thm 2 / §4.2, and **`Carbon #7`'s deterministic `Certificate GF` (even full copositivity of \(\mathcal{K}_f\), for *every* deterministic selector \(f(v) \in O_v\), via the exact integer witness \(w = 2e_x + \sum_{j=1}^4 e_{a_{r+j}}\) giving \(w^\top \mathcal{K}_f w \le -16 < 0\))** all fail strictly, while **`Certificate MGF` passes constructively** (and at \(q = 2\), where `Cert B` and `Cert GF` are universal, \(F_{\mathrm{MGF}}(2)\) still strictly separates `Certificate MGF` from the uniform dual and `Cert A`). Independently, on \(C_n + \{0 \to 2\}\) (\(q \ge 5, n \ge q + 3\)) under the **same** unique-sink deterministic selector \(f\), independent-step Fiber-SOS fails strictly while full multi-step block-coupled Fiber-SOS \(\mathcal{P}_f^{\mathrm{coup}} + \mathcal{P}^{\mathrm{Lap}}\) passes constructively (**Theorem 3.4**).

4. **Exact Sharp Obstructions & Extremal Phase Diagram (§4, Theorem 4.1).** Three explicit all-\(q\) extremal `QFree(q)` families pinpoint every threshold of the positive-excess theory: (i) \(X(q, d, t) = \operatorname{Cay}(\mathbb{Z}_{q(d+t)-t}, \{1, \dots, d-1, d+t\})\) breaks all-\(q\)-shell disjointness already at \(t = 1\) (with unique sink for \(d \ge 3\)) at \(r_{\min} = q - 1\), and its blow-up \(X(q, d_0, 1)[E_t]\) attains the exact sharp absorbing-tube degree loss \(d - 2t\); (ii) \(B(q, t) = \operatorname{Cay}(\mathbb{Z}_{3q-1}, \{1, 3\})[E_t]\) attains exact collapse \(r_{\min} = 2\) and zero internal degree floor \(\delta^+(D[U_2]) = 0 = d - 2t\) at the exact threshold \(t = d/2\); and (iii) \(W(q, d, s) = \operatorname{Cay}(\mathbb{Z}_{(q-s+1)L - 1}, \{1, \dots, d-1, L\})\) (\(L = s(d-1) + 2, s \ge 2\)) realizes every intermediate collision gap \(r_{\min} = q - s \in [\lceil q/2 \rceil, q - 2]\) at excess \(t = d - 1\).

---

## 0. Preliminaries, Conventions, and the Trimming Reduction

Let \(D = (V, A)\) be a finite nonempty simple digraph with \(n = |V|\), adjacency matrix \(A_{xy} = \mathbf{1}[x \to y]\) (tails on rows, heads on columns), open out-neighborhoods \(O_x = O_D(x) = \{y \in V : x \to y\}\), open in-neighborhoods \(I_y = I_D(y) = \{x \in V : x \to y\}\), degrees \(d_x^+ = |O_x|\), \(d_y^- = |I_y|\), minima \(\delta^\pm(D)\), maxima \(\Delta^\pm(D)\), and integer cutoff \(q \ge 2\) (\(g := q + 1\)). Write \(J = \mathbf{1}\mathbf{1}^\top\), \(\Delta(V) = \{w \in \mathbb{R}_{\ge 0}^V : \mathbf{1}^\top w = 1\}\), \(\operatorname{Sym}(X) = \frac{1}{2}(X + X^\top)\), and \(M_D = I + qA\).

- **`QFree(q)`**: \(D\) contains no positive closed walk of length in \(\{1, \dots, q\}\) (equivalently, no directed cycle of length \(\le q\); in particular \(D\) is loopless and oriented).
- **Positive reach balls**: \(H_0(x) = \varnothing\), and for \(j \ge 1\), \(H_j(x) = H_j^D(x) = \{y \in V : \exists \text{ directed walk } x \to \dots \to y \text{ of length in } \{1, \dots, j\}\}\), with shells \(L_j(x) := H_j(x) \setminus H_{j-1}(x)\) and reverse balls \(H_j^-(x) := H_j^{D^{\mathrm{op}}}(x)\). In any `QFree(q)` digraph, whenever \(i + l = q\) (\(i, l \ge 1\)), \(H_i(x) \cap H_l^-(x) = \varnothing\) and \(x \notin H_i(x) \cup H_l^-(x)\); summing over \(x \in V\) and using double counting \(\sum_{x \in V} |H_l^-(x)| = \sum_{x \in V} |H_l(x)|\) yields the fundamental counting identity
  \[
    \sum_{x \in V} \big(|H_i(x)| + |H_l(x)|\big) \le n(n - 1). \tag{0.1}
  \]
- **Sink-chain tubes and 2-step excess**: For a selector \(f : V \to V\) with \(f(x) \in O_x\) and \(f(x)\) a sink of \(D[O_x]\) (so \(O_x \cap O_{f(x)} = \varnothing\)), define the **2-step excess set**
  \[
    E(x) := H_2(x) \setminus \big(O_x \sqcup O_{f(x)}\big) = O(O_x) \setminus \big(O_x \sqcup O_{f(x)}\big),
  \]
  so \(O(O_x) \subseteq O_x \sqcup O_{f(x)} \sqcup E(x)\) and \(|H_2(x)| = d_x^+ + d_{f(x)}^+ + |E(x)|\). For an orbit \(x_0, x_1 = f(x_0), \dots, x_r = f^r(x_0)\), define the **sink-chain tube**
  \[
    U_r(x_0) := \bigcup_{s=0}^{r} O_{x_s} \subseteq H_{r+1}(x_0).
  \]
- **Weighted CH and positive tightness**: \(v_q(D) = \max_{w \in \Delta(V)} \min_{x \in V} (M_D w)_x = \min_{p \in \Delta(V)} \max_{y \in V} (M_D^\top p)_y\). Weighted CH asserts \(v_q(D) \le 1\). A positive tight pair consists of \(w, p \in \Delta(V)\) with \(w > 0, p > 0\) and \(M_D w = M_D^\top p = \mathbf{1}\).
- **Modules and primality**: \(U \subseteq V\) is a *module* if every \(z \in V \setminus U\) satisfies \(O_z \cap U \in \{\varnothing, U\}\) and \(I_z \cap U \in \{\varnothing, U\}\). \(D\) is *prime* if every module has cardinality in \(\{0, 1, n\}\).

### Lemma 0.1 (Monotone Trimming to \(d\)-Out-Regularity)
*Let \(q \ge 2\), \(d \ge 1\), \(t \ge 0\), and let \(D = (V, A)\) be any `QFree(q)` digraph with \(\delta^+(D) \ge d\), acyclic first layers \(D[O_D(x)]\), and \(|H_2^D(x)| \le 2d + t\) for all \(x \in V\). Deleting arbitrary excess out-arcs from every vertex with \(d_D^+(x) > d\) produces a spanning \(d\)-out-regular subgraph \(D' \subseteq D\) that is `QFree(q)`, has acyclic first layers \(D'[O_{D'}(x)]\), and satisfies \(|H_2^{D'}(x)| \le 2d + t\) and \(|H_j^D(x)| \ge |H_j^{D'}(x)|\) for all \(x \in V\) and \(j \ge 1\).*

**Proof.** Deleting arcs preserves `QFree(q)`, turns every induced subgraph \(D[O_D(x)]\) into a subgraph \(D'[O_{D'}(x)]\) of a DAG (hence acyclic), and monotonically shrinks every positive reach ball \(H_j^{D'}(x) \subseteq H_j^D(x)\), preserving \(|H_2^{D'}(x)| \le |H_2^D(x)| \le 2d + t\). \(\square\)

---

## 1. Positive-Excess Group-Free Directed Freiman–Plünnecke Structure Theory (\(t \ge 1\), All \(q \ge 2\))

### 1.1. The Absorbing-Tube Degree-Loss Theorem and Single-Orbit Localization

In `Carbon #7 Theorem 3.1`, zero excess (\(E(z) = \varnothing\)) forced the tube \(U_r(x)\) at a minimal collision gap \(r\) to be completely out-closed. When \(|E(z)| \le t\) (\(t \ge 1\)), \(U_r(x)\) is no longer out-closed, and naive expansion would suggest that vertices in \(U_r(x)\) could lose up to \((r + 1)t\) or \(3t\) exits outside \(U_r(x)\). The key structural discovery of §1 is that **an exact set-partition cancellation** limits the loss of every interior shell vertex to at most \(t\) and the loss of every final-shell vertex to at most **\(2t\)**, completely independent of \(r\) and \(q\)—and using only minimality of the collision gap **within a single orbit**.

### Theorem 1.1 (Absorbing-Tube Degree-Loss Theorem and Single-Orbit Zero-Excess Localization)
*Let \(q \ge 2\), \(d \ge 1\), \(t \ge 0\), and let \(D = (V, A)\) be any `QFree(q)` digraph with \(\delta^+(D) \ge d\).*
1. *(Positive-excess single-orbit absorbing-tube degree loss)* Assume \(D\) is \(d\)-out-regular, and let \(x_0, x_1, \dots, x_L\) (\(1 \le L \le q - 1\)) be a directed walk in \(D\) such that for every \(0 \le s \le L\), \(D[O_{x_s}]\) is acyclic, \(x_{s+1}\) is a sink of \(D[O_{x_s}]\) (for \(s \le L - 1\), and choose any sink \(x_{L+1}\) of \(D[O_{x_L}]\)), and \(|H_2(x_s)| \le 2d + t\) (equivalently \(|E(x_s)| \le t\)). Suppose the \(L + 1\) shells \(O_{x_0}, \dots, O_{x_L}\) are not pairwise disjoint, and choose \(0 \le a < b \le L\) with \(O_{x_a} \cap O_{x_b} \ne \varnothing\) minimizing the gap \(r := b - a\). Then \(2 \le r \le L \le q - 1\), and the sink-chain tube
   \[
     U := \bigcup_{s=a}^{b} O_{x_s} \subseteq H_{r+1}(x_a) \subseteq V \setminus \{x_a\}
   \]
   satisfies:
   - \(|U| = (r + 1)d - |O_{x_a} \cap O_{x_b}| \le (r + 1)d - 1\);
   - \(d^+_{D[U]}(u) \ge d - |E(x_s)| \ge d - t\) for every \(u \in O_{x_s}\) with \(a \le s \le b - 1\); and
   - \(d^+_{D[U]}(u) \ge d - |E(x_a)| - |E(x_b)| \ge d - 2t\) for every \(u \in O_{x_b}\).
   In particular, \(D[U]\) is a `QFree(q)` digraph of order at most \((r + 1)d - 1\) with acyclic first layers (whenever every \(D[O_u]\) for \(u \in U\) is acyclic) and \(\delta^+(D[U]) \ge d - 2t\).
2. *(Single-orbit localized zero-excess theorem, \(t = 0\))* Drop \(d\)-out-regularity and assume instead that \(D\) is **strongly connected** with \(\delta^+(D) \ge d\). Suppose there exists **even one** vertex \(x_0 \in V\) and a walk \(x_0 \to x_1 \to \dots \to x_{q-1}\) such that for every \(0 \le s \le q - 1\), \(D[O_{x_s}]\) is acyclic, \(x_{s+1}\) is a sink of \(D[O_{x_s}]\) (for \(0 \le s \le q - 2\)), and \(|H_2(x_s)| \le 2d\). Then the \(q\) shells \(O_{x_0}, O_{x_1}, \dots, O_{x_{q-1}}\) are **pairwise disjoint**, forcing \(|H_q(x_0)| \ge qd\) and **\(n \ge qd + 1\) unconditionally**.

**Proof.**
*(1)* Since \(x_{s+1}\) is a sink of \(D[O_{x_s}]\), \(O_{x_s} \cap O_{x_{s+1}} = \varnothing\) for every \(0 \le s \le L - 1\); thus \(r = b - a \ge 2\). By minimality of \(r = b - a\) over pairs in \(\{0, \dots, L\}\), the \(r\) shells \(O_{x_a}, O_{x_{a+1}}, \dots, O_{x_{b-1}}\) are pairwise disjoint, and for every \(a + 1 \le s \le b - 1\) we have \(O_{x_s} \cap O_{x_b} = \varnothing\) (since \(1 \le b - s < r\)). Hence \(U = \big(\bigsqcup_{s=a}^{b-1} O_{x_s}\big) \cup O_{x_b}\) meets \(O_{x_b}\) solely inside \(W := O_{x_a} \cap O_{x_b} \ne \varnothing\), giving \(|U| = (r + 1)d - |W| \le (r + 1)d - 1\). Moreover, every vertex of \(U\) is reached from \(x_a\) in at most \((b - a) + 1 = r + 1 \le q\) steps, so \(x_a \notin U\) by `QFree(q)`.

For any \(u \in O_{x_s}\) with \(a \le s \le b - 1\), we have \(O_u \subseteq O_{x_s} \sqcup O_{x_{s+1}} \sqcup E(x_s) \subseteq U \cup E(x_s)\), so \(O_u \setminus U \subseteq E(x_s)\) and hence \(d^+_{D[U]}(u) \ge d - |E(x_s)| \ge d - t\).

For the final shell \(O_{x_b}\), define the exterior escape set
\[
  Z := \big(O_{x_{b+1}} \cup E(x_b)\big) \setminus U = \big(O_{x_{b+1}} \setminus U\big) \sqcup \big(E(x_b) \setminus U\big),
\]
where disjointness follows from \(O_{x_{b+1}} \cap E(x_b) = \varnothing\). Every \(u \in O_{x_b}\) satisfies \(O_u \subseteq O_{x_b} \sqcup O_{x_{b+1}} \sqcup E(x_b) \subseteq U \cup Z\), so \(d^+_{D[U]}(u) \ge d - |Z|\). To bound \(|Z|\), note that \(W = O_{x_a} \cap O_{x_b} \subseteq O_{x_a}\) is nonempty and \(D[O_{x_a}]\) is acyclic, so \(D[W]\) possesses a sink \(y \in W\), meaning
\[
  O_y \cap O_{x_a} \cap O_{x_b} = \varnothing. \tag{1.1}
\]
Because \(y \in O_{x_a}\) and \(r \ge 2\), we have \(O_y \subseteq O_{x_a} \sqcup O_{x_{a+1}} \sqcup E(x_a) \subseteq U \cup E(x_a)\). Because \(y \in O_{x_b}\), we also have the disjoint partition \(O_y \subseteq O_{x_b} \sqcup O_{x_{b+1}} \sqcup E(x_b)\). Define two disjoint subsets of \(O_y\):
\[
  A := O_y \cap O_{x_{b+1}} \cap U, \qquad C_{\mathrm{in}} := O_y \cap E(x_b) \cap U.
\]
Take any \(z \in O_y \setminus (A \sqcup C_{\mathrm{in}})\):
- If \(z \in O_{x_b}\), then \(z\) cannot lie in \(O_{x_a} \cap O_{x_b}\) by (1.1), nor in \(O_{x_{a+1}} \cap O_{x_b}\) (which is empty by minimality of \(r = b - a > b - (a + 1) \ge 1\)). Since \(O_y \subseteq O_{x_a} \sqcup O_{x_{a+1}} \sqcup E(x_a)\), we must have \(z \in E(x_a)\).
- If \(z \notin O_{x_b}\), then \(z \in O_{x_{b+1}} \sqcup E(x_b)\); since \(z \notin A \sqcup C_{\mathrm{in}}\), we have \(z \notin U\), and again \(O_y \subseteq U \cup E(x_a)\) forces \(z \in E(x_a)\).

Thus \(O_y \setminus (A \sqcup C_{\mathrm{in}}) \subseteq E(x_a)\), giving \(|A| + |C_{\mathrm{in}}| \ge |O_y| - |E(x_a)| = d - |E(x_a)|\). Since \(A \subseteq O_{x_{b+1}} \cap U\) and \(C_{\mathrm{in}} \subseteq E(x_b) \cap U\), we obtain the exact cancellation bound
\[
  |Z| = \big(|O_{x_{b+1}}| - |O_{x_{b+1}} \cap U|\big) + \big(|E(x_b)| - |E(x_b) \cap U|\big)
      \le (d - |A|) + \big(|E(x_b)| - |C_{\mathrm{in}}|\big)
      \le |E(x_a)| + |E(x_b)| \le 2t.
\]
Hence \(d^+_{D[U]}(u) \ge d - |Z| \ge d - |E(x_a)| - |E(x_b)| \ge d - 2t\) for every \(u \in O_{x_b}\).

*(2)* At \(t = 0\) with \(\delta^+(D) \ge d\), choose any sink \(x_q\) of \(D[O_{x_{q-1}}]\). For every \(0 \le s \le q - 1\),
\[
  2d \ge |H_2(x_s)| \ge |O_{x_s} \sqcup O_{x_{s+1}}| = d_{x_s}^+ + d_{x_{s+1}}^+ \ge 2d,
\]
forcing \(d_{x_s}^+ = d_{x_{s+1}}^+ = d\) and \(E(x_s) = \varnothing\) for every \(0 \le s \le q - 1\). Suppose for contradiction that \(O_{x_a} \cap O_{x_b} \ne \varnothing\) for some \(0 \le a < b \le q - 1\) with minimal gap \(r = b - a \ge 2\). Letting \(y \in W = O_{x_a} \cap O_{x_b}\) be a sink of \(D[W]\), the exact argument of part (1) with \(E(x_a) = E(x_b) = \varnothing\) gives \(O_y \subseteq O_{x_{b+1}} \cap U\) (note \(|O_y| \ge d = |O_{x_{b+1}}|\), forcing \(O_{x_{b+1}} = O_y \subseteq U\) and hence \(Z = \varnothing\)). Therefore \(O(U) = \bigcup_{s=a}^{b} O(O_{x_s}) \subseteq \bigcup_{s=a}^{b} (O_{x_s} \cup O_{x_{s+1}}) = U \cup O_{x_{b+1}} = U\). Because \(D\) is strongly connected and \(U \ne \varnothing\), \(U = V \ni x_a\), contradicting \(U \subseteq H_{r+1}(x_a) \subseteq H_q(x_a) \subseteq V \setminus \{x_a\}\). Thus \(O_{x_0}, \dots, O_{x_{q-1}}\) are pairwise disjoint, giving \(|H_q(x_0)| \ge qd\) and \(n \ge 1 + |H_q(x_0)| \ge qd + 1\). \(\square\)

### Corollary 1.1 (Exceptional-Set and Sink-Cycle Average Zero-Excess Closure)
*Let \(q \ge 2\), \(d \ge 1\), and let \(D = (V, A)\) be any strongly connected `QFree(q)` digraph with \(\delta^+(D) \ge d\), acyclic first layers \(D[O_x]\), and any sink selector \(f(x) \in O_x\). Set \(B := \{x \in V : |H_2(x)| > 2d\}\). Then \(n \ge qd + 1\) holds unconditionally whenever any of the following holds:*
1. \(|B| \le 1\);
2. *there exists a directed cycle \(C\) of the functional digraph \((V, f)\) with \(|B \cap C| < |C| / q\);*
3. *there exists a directed cycle \(C\) of \((V, f)\) whose average 2-step excess satisfies \(\frac{1}{|C|} \sum_{x \in C} (|H_2(x)| - 2d) < \frac{1}{q}\).*

**Proof.** Every sinkless finite functional digraph \((V, f)\) contains at least one directed cycle \(C\), whose length satisfies \(|C| \ge q + 1\) by `QFree(q)`. If \(|B| = 0\), pick any \(x_0 \in V\); if \(B = \{z_0\}\), put \(x_0 = f(z_0)\), so \(f^s(x_0) = f^{s+1}(z_0) \ne z_0\) for all \(0 \le s \le q - 1\) by `QFree(q)`, yielding a \(q\)-orbit wholly outside \(B\). Under (3), since \(|H_2(x)| - 2d \ge 0\) is an integer everywhere and \(\ge 1\) on \(B\), we get \(|B \cap C| \le \sum_{x \in C} (|H_2(x)| - 2d) < |C|/q\), reducing (3) to (2). Under (2), the \(|B \cap C|\) vertices of \(B \cap C\) partition \(C \setminus B\) into \(|B \cap C|\) arcs of average length \((|C| - |B \cap C|)/|B \cap C| > q - 1\) (or all of \(C\) if \(B \cap C = \varnothing\)); by pigeonhole, some contiguous run of \(q\) consecutive vertices along \(C\) avoids \(B\). Theorem 1.1(2) then yields \(n \ge qd + 1\). \(\square\)

---

### 1.2. Two Self-Contained Universal All-\(q\) Order Bounds and the Half-Radius Lemma

To convert Theorem 1.1(1)'s degree floor \(\delta^+(D[U]) \ge d - 2t\) into sharp all-\(q\) and all-\(d\) lower bounds on \(r_{\min}\), \(|H_j(x)|\), and \(n\), we establish three completely self-contained order lemmas.

### Lemma 1.2 (Acyclic-Layer Ball-Growth Ladder, Elementary Sublinear-Loss Bound, and Half-Radius Lemma)
*Let \(q \ge 2\) and let \(G = (V, A)\) be any finite nonempty `QFree(q)` digraph with \(k := \delta^+(G) \ge 1\).*

**(A) Acyclic-First-Layer Exact Ball-Growth Ladder.** *Assume every first layer \(G[O_G(u)]\) is acyclic.*
1. *For every \(o \in V\): \(|H_1(o)| \ge k\), and \(|H_2(o)| \ge 2k\).*
2. *If \(q \ge 4\), then for every \(o \in V\) with \(m_2 := |H_2(o)| \ge 2k\),*
   \[
     |H_3(o)| \ge \frac{3 m_2^2 + 2 k m_2 + m_2}{4 m_2 - 2 k} > \frac{8}{3} k. \tag{1.2}
   \]
3. *Define the rational sequence \(c_1 = 1\), \(c_2 = 2\), \(c_3 = \frac{8}{3}\), \(c_4 = \frac{52}{15}\), and \(c_j = \frac{j}{2} + \frac{22}{15}\) for \(j \ge 4\). Whenever \(q \ge 2(j - 1)\) (in particular, for every \(1 \le j \le \lceil q/2 \rceil\) at every \(q \ge 2\)), every \(o \in V\) satisfies \(|H_j(o)| \ge c_j k\) (strictly for \(j \ge 3\)). Consequently, setting \(C_q := c_{\lfloor q/2 \rfloor} + c_{\lceil q/2 \rceil}\),*
   \[
     |V(G)| > C_q \, k + 1, \qquad C_q = \begin{cases}
       \frac{14}{3} & (q = 5), \\[3pt]
       \frac{16}{3} & (q = 6), \\[3pt]
       \frac{92}{15} & (q = 7), \\[3pt]
       \frac{q}{2} + \frac{44}{15} & (q \ge 8),
     \end{cases} \tag{1.3}
   \]
   *while \(|V(G)| \ge qk + 1\) holds unconditionally for \(q \in \{2, 3, 4\}\).*

**(B) Elementary 18-Line Sublinear-Loss All-\(q\) Bound (No Acyclicity Assumed).** *Let \(q \ge 4\), \(r := \lfloor q/2 \rfloor\), \(s := \lceil q/2 \rceil\), and let \(a \in [\frac{1}{2}, 1)\) be any rational (or real) number satisfying*
\[
  (1 - a)\, r \ge 2\left(\sqrt{\frac{5}{2} s + \frac{1}{8}} + 1\right). \tag{1.4}
\]
*Then for every `QFree(q)` digraph \(G\) (without any acyclicity hypothesis),*
\[
  |H_t^G(o)| \ge a \, t \, \delta^+(G) \quad (\forall\, o \in V(G),\ \forall\, 1 \le t \le s), \qquad \text{and} \qquad |V(G)| \ge a \, q \, \delta^+(G) + 1. \tag{1.5}
\]

**(C) Half-Radius Copy-Completion Lemma (cf. `DATG #106 §2.1`).** *If \(q \ge 2k - 4\) (and \(q \ge 2, k \ge 1\)), then for every `QFree(q)` digraph \(G\) with \(\delta^+(G) \ge k\), \(|H_j^G(o)| \ge j k\) holds for all \(o \in V(G)\) and all \(1 \le j \le \lceil q/2 \rceil\), and consequently \(|V(G)| \ge q k + 1\).*

**Proof.**
**(A)** *(1)* \(|H_1(o)| = d^+(o) \ge k\), and any sink \(s_1\) of acyclic \(G[O_o]\) gives \(|H_2(o)| \ge |O_o \sqcup O_{s_1}| \ge 2k\). For \(q \in \{2, 3, 4\}\), (0.1) at splits \(1+1\), \(1+2\), \(2+2\) immediately yields \(|V(G)| \ge qk + 1\).

*(2)* Fix \(o \in V\) at \(q \ge 4\) and set \(G' := G[H_2(o)]\), \(L_1 = O_o\) (\(|L_1| \ge k\)), \(L_2 = H_2(o) \setminus L_1\), \(m_2 = |H_2(o)| \ge 2k\), \(w = |L_3(o)|\). If \(w \ge k\), then since \(m_2 \mapsto m_2^2 - m_2\) is increasing on \(m_2 \ge 2k \ge 2\), we have
\[
  (m_2 + k)(4 m_2 - 2 k) - (3 m_2^2 + 2 k m_2 + m_2) = m_2^2 - m_2 - 2 k^2 \ge 4 k^2 - 2 k - 2 k^2 = 2 k (k - 1) \ge 0,
\]
so \(|H_3(o)| = m_2 + w \ge m_2 + k \ge \frac{3 m_2^2 + 2 k m_2 + m_2}{4 m_2 - 2 k}\). Now suppose \(w < k\). In \(G'\), every \(u \in L_1\) has \(d^+_{G'}(u) \ge k\), and any sink \(s_u\) of acyclic \(G'[O_{G'}(u)]\) has \(d^+_{G'}(s_u) \ge k - w\), giving \(|H_2^{G'}(u)| \ge 2k - w\); every \(v \in L_2\) has \(d^+_{G'}(v) \ge k - w\), so its sink gives \(|H_2^{G'}(v)| \ge 2(k - w)\). Since \(G'\) is `QFree(4)`, (0.1) at \(2 + 2 = 4\) gives
\[
  \frac{m_2(m_2 - 1)}{2} \ge \sum_{z \in H_2(o)} |H_2^{G'}(z)|
  \ge |L_1|(2k - w) + (m_2 - |L_1|)(2k - 2w)
  = m_2(2k - 2w) + |L_1| w \ge m_2(2k - 2w) + k w.
\]
Rearranging gives \((4 m_2 - 2 k) w \ge m_2(4k + 1 - m_2)\), and adding \(m_2\) to both sides yields
\[
  |H_3(o)| = m_2 + w \ge m_2 + \frac{m_2(4k + 1 - m_2)}{4 m_2 - 2 k} = \frac{3 m_2^2 + 2 k m_2 + m_2}{4 m_2 - 2 k}.
\]
To see this exceeds \(\frac{8}{3} k\), note the exact algebraic factorization
\[
  3(3 m_2^2 + 2 k m_2) - 8 k (4 m_2 - 2 k) = 9 m_2^2 - 26 k m_2 + 16 k^2 = (m_2 - 2k)(9 m_2 - 8k) \ge 0
\]
for \(m_2 \ge 2k\), plus the strictly positive term \(\frac{3 m_2}{3(4 m_2 - 2 k)} > \frac{1}{4} > 0\), proving (1.2).

*(3)* At \(j = 4\) (requiring \(q \ge 6\)), set \(G' = G[H_3(o)]\), \(m = |H_3(o)| > \frac{8}{3} k\), \(w = |L_4(o)|\). If \(w \ge k\), then \(m + w > (\frac{8}{3} + 1)k = \frac{11}{3} k > \frac{52}{15} k\). Assume \(w < k\). Since \(G'\) is `QFree(6)`, \(H_3^{G'}\) is oriented, and \(\delta^+(G') \ge k - w \ge 1\). By part (2) on \(G'\), every \(z \in H_3(o)\) satisfies \(|H_3^{G'}(z)| > \frac{8}{3}(k - w)\). If \(w \le \frac{2}{5} k\), then \(\frac{m - 1}{2} > \frac{8}{3}(k - w)\) gives \(m > \frac{16}{3}(k - w) + 1\), whence \(m + w > \frac{16}{3} k - \frac{13}{3} w + 1 \ge \frac{16}{3} k - \frac{26}{15} k + 1 = \frac{18}{5} k + 1 > \frac{52}{15} k\). If \(w > \frac{2}{5} k\), then \(2k > 2k - w > \frac{8}{3}(k - w)\). Moreover, every \(u \in L_1\) (\(|L_1| \ge k\)) has \(H_2^G(u) \subseteq H_3(o) = V(G')\), so \(|H_3^{G'}(u)| \ge |H_2^G(u)| \ge 2k\); and every \(u \in L_2\) has \(d^+_{G'}(u) \ge k\) and a sink in \(G'[O_{G'}(u)]\) of outdegree \(\ge k - w\), giving \(|H_3^{G'}(u)| \ge |H_2^{G'}(u)| \ge 2k - w\). Since \(|L_1| \ge k\) and \(|L_1| + |L_2| = |H_2(o)| \ge 2k\), (0.1) at \(3 + 3 = 6\) on \(G'\) gives
\[
  \frac{m(m - 1)}{2} \ge k(2k) + k(2k - w) + (m - 2k)\frac{8}{3}(k - w) = \frac{8}{3} m k - \frac{4}{3} k^2 - \left(\frac{8}{3} m - \frac{13}{3} k\right) w.
\]
Writing \(x = m / k > \frac{8}{3}\) and \(y = w / k > \frac{2}{5}\) (and dropping \(-m/2 < 0\) strictly), we obtain \((16 x - 26) y > 16 x - 8 - 3 x^2\), whence
\[
  x + y > x + \frac{16 x - 8 - 3 x^2}{16 x - 26} = \frac{13 x^2 - 10 x - 8}{16 x - 26}.
\]
The exact factorization \(15(13 x^2 - 10 x - 8) - 52(16 x - 26) = (3x - 8)(65x - 154) > 0\) for all \(x > \frac{8}{3} > \frac{154}{65}\) proves \(|H_4(o)| > \frac{52}{15} k = c_4 k\).

For \(j \ge 5\) with \(q \ge 2(j - 1)\), induct on \(j\): let \(G' = G[H_{j-1}(o)]\), \(m = |H_{j-1}(o)| > c_{j-1} k\), \(w = |L_j(o)|\). If \(w \ge k\), \(m + w > (c_{j-1} + 1)k > c_j k\). If \(w < k\), then \(\delta^+(G') \ge k - w \ge 1\) and \(G'\) is `QFree(2(j-1))`, so induction gives \(|H_{j-1}^{G'}(z)| > c_{j-1}(k - w)\) for all \(z \in V(G')\). By (0.1) on \(G'\), \(\frac{m - 1}{2} > c_{j-1}(k - w)\), so \(w > k - \frac{m - 1}{2 c_{j-1}}\) and
\[
  |H_j(o)| = m + w > k + m\!\left(1 - \frac{1}{2 c_{j-1}}\right) + \frac{1}{2 c_{j-1}}
  > k + c_{j-1} k\!\left(1 - \frac{1}{2 c_{j-1}}\right) = \left(c_{j-1} + \frac{1}{2}\right) k = c_j k.
\]
Finally, at any \(q \ge 5\), \(i = \lfloor q/2 \rfloor\) and \(l = \lceil q/2 \rceil\) satisfy \(2(l - 1) \le q\) and \(l \ge 3\), so applying (0.1) at \(i + l = q\) yields \(|V(G)|(|V(G)| - 1) > |V(G)|(c_i + c_l)k\), proving (1.3).

**(B)** Fix \(q \ge 4\) and \(a \in [\frac{1}{2}, 1)\) satisfying (1.4); note that \(2a(1 - a)q \ge (1 - a)(2r) \ge 4(\sqrt{\frac{5}{2} s + \frac{1}{8}} + 1) > 4 > 1\). Induct on \(|V(G)|\) to prove \(|H_t^G(o)| \ge a t \delta^+(G)\) for all \(o \in V(G)\) and \(1 \le t \le s\) (trivial when \(\delta^+(G) = 0\)). Suppose for contradiction that the bound fails on \(G\) with \(k = \delta^+(G) \ge 1\), and choose \(o \in V(G)\) and the **minimal** \(t \in \{1, \dots, s\}\) with \(|H_t(o)| < a t k\). Since \(|H_1(o)| \ge k > a k\), we have \(2 \le t \le s\).

- *Case \(t = 2\):* Put \(V_1 = |O_o| \ge k\) and \(W_2 = |H_2(o) \setminus O_o|\). Since \(V_1 + W_2 < 2 a k\) and \(a < 1\), we have \(W_2 < (2a - 1)k < k\), so \(G[O_o]\) is a proper induced `QFree(q)` subgraph with \(\delta^+(G[O_o]) \ge k - W_2 \ge 1\). By induction on \(G[O_o]\) at \(r\) and \(s\) plus (0.1), \(V_1 \ge a q (k - W_2) + 1\). Since \(a q - 1 > 0\),
  \[
    2 a k > V_1 + W_2 \ge a q k - (a q - 1) W_2 + 1 > a q k - (a q - 1)(2a - 1) k + 1 = \big(2a + 2a(1 - a)q - 1\big) k + 1,
  \]
  contradicting \(2 a (1 - a) q \ge 1\).

- *Case \(3 \le t \le s\):* Put \(i = t - 1 \ge 2\), \(m = t - 2 \ge 1\), \(P = H_m(o)\), \(L = H_i(o) \setminus H_m(o)\), \(S_{i+1} = H_t(o) \setminus H_i(o)\), \(X = |P|\), \(V_L = |L|\), \(W = |S_{i+1}|\). By minimality of \(t\), \(|H_b(o)| \ge a b k\) for all \(1 \le b \le i\). Thus \(W = |H_t(o)| - |H_i(o)| < a k\), giving \(d' := k - W > (1 - a)k > 0\); also \(V_L + W < a t k - a m k = 2 a k\) (so \(V_L < 2 a k\)) and \(X < a t k \le a s k\) with \(X - a m k < 2 a k\). Set \(C_s := \sqrt{\frac{5}{2} s + \frac{1}{8}}\) and \(J := \lceil a k C_s \rceil \ge 1\). We claim there exists \(z \in P\) whose exceptional set \(U_{\mathrm{exc}} := \{u \in P : z \notin H_r^{G[P]}(u)\}\) satisfies \(|U_{\mathrm{exc}} \setminus \{z\}| < 2 a k C_s\):
  - If \(X \le J\), pick any \(z \in P\): \(|U_{\mathrm{exc}} \setminus \{z\}| \le X - 1 \le J - 1 < a k C_s < 2 a k C_s\).
  - If \(X > J\), order \(P\) by increasing shell index \(1, \dots, m\), let \(F \subseteq P\) be the last \(J\) vertices, \(E = P \setminus F\) (\(|E| = y = X - J \ge 1\)), and let \(w \in \{1, \dots, m\}\) be the shell of the last vertex of \(E\) (so \(H_{w-1}(o) \subseteq E \subseteq H_w(o)\)). For every \(u \in L_b(o)\) (\(1 \le b \le m\)), every walk from \(u\) of length \(\le m - b\) stays inside \(P = H_m(o)\), and \(m - b \le t - 3 \le s - 3 < r\); by minimality of \(t\) on \(G\), \(|H_r^{G[P]}(u)| \ge |H_{m-b}^G(u)| \ge a(m - b)k\). Summing over \(u \in E\) by Abel summation and completing the square yields
    \[
      \sum_{u \in E} |H_r^{G[P]}(u)| \ge a k (m - w) y + a k \sum_{c=1}^{w-1} |H_c(o)|
      \ge a k (m - w) y + a^2 k^2 \frac{w(w - 1)}{2}
      \ge a k \!\left(m - \frac{1}{2}\right) y - \frac{y^2}{2} - \frac{a^2 k^2}{8}.
    \]
    Since \(2r \le q\) and \(G\) is `QFree(q)`, \(H_r^{G[P]}\) is oriented on \(E \times E\), contributing at most \(\frac{y(y-1)}{2} < \frac{y^2}{2}\) pairs inside \(E \times E\). Subtracting from \(y J\) and using \(J + y = X\), the number of missing pairs \((u, v) \in E \times F\) with \(v \notin H_r^{G[P]}(u)\) is strictly less than
    \[
      y\!\left(X - a m k + \frac{a k}{2}\right) + \frac{a^2 k^2}{8} < a s k \cdot \frac{5}{2} a k + \frac{a^2 k^2}{8} = a^2 k^2 C_s^2.
    \]
    Averaging over \(z \in F\) yields \(z \in F\) with \(|\{u \in E : z \notin H_r^{G[P]}(u)\}| < a^2 k^2 C_s^2 / J \le a k C_s\), so \(|U_{\mathrm{exc}} \setminus \{z\}| \le (J - 1) + a k C_s < 2 a k C_s\).

  Now set \(G' := G[P \cup L] = G[H_i(o)]\) (\(|V(G')| < |V(G)|\) since \(o \notin H_i(o)\)). Every \(u \in P\) has \(O_G(u) \subseteq P \cup L\) (outdegree \(\ge k\)) and every \(u \in L\) loses at most \(W\) exits into \(S_{i+1}\), so \(\delta^+(G') \ge d' > (1 - a) k\). By induction on \(G'\) at radius \(r \le s\), \(|H_r^{G'}(z)| \ge a r d' > a(1 - a) r k\). On the other hand, no \(u \in P \cap H_r^{G'}(z)\) can reach \(z\) within \(r\) steps in \(P\) (since \(2r \le q\)) nor equal \(z\), so \(H_r^{G'}(z) \subseteq (U_{\mathrm{exc}} \setminus \{z\}) \sqcup L\), giving \(|H_r^{G'}(z)| < 2 a k C_s + 2 a k = 2 a k (C_s + 1)\). Comparing yields \((1 - a) r < 2(C_s + 1)\), contradicting (1.4). Applying (0.1) at \(r + s = q\) gives \(|V(G)| \ge a q \delta^+(G) + 1\).

**(C)** Induct on \(k \ge 1\). At \(k = 1\), walking gives \(|H_j(o)| \ge j\) for \(1 \le j \le q\) and \(|V(G)| \ge q + 1\); at \(q = 2\), orientation gives \(|V(G)| \ge 2k + 1\) and \(|H_1(o)| \ge k\). Assume \(k \ge 2\), \(q \ge 3\), \(q \ge 2k - 4\), and suppose \(j \in \{2, \dots, l\}\) (\(l := \lceil q/2 \rceil\)) is the first deficient horizon at a root \(o\), with \(e := jk - |H_j(o)| \ge 1\), \(b := |L_j(o)| \le k - e\), \(c := |L_{j-1}(o)|\), and \(a_0 := |H_{j-1}(o)| = jk - e - b\). Note \(c + b = |H_j(o)| - |H_{j-2}(o)| \le (jk - e) - (j - 2)k = 2k - e\). On \(G[H_{j-1}(o)]\), only the \(c\) rows of \(L_{j-1}(o)\) lose exits (at most \(b \le k - 1\) each, so every row retains an exit). To bring \(G[H_{j-1}(o)]\) to outdegree floor \(D \in \{k - 1, k\}\), clone a retained head of each deficient row by its deficiency into an independent fiber with complete joins along old arcs; projection preserves `QFree(q)`, and the resulting order is at most \(a_0 + c(b - 1)_+\) (at \(D = k - 1\)) and \(a_0 + c b\) (at \(D = k\)).
- If \(q \ge 2k - 2\), induction gives \(|V| \ge q(k - 1) + 1\) at floor \(k - 1\). For \(b = 0\), \(a_0 \le jk - 1 \le (2j - 1)(k - 1) \le q(k - 1)\); for \(b \ge 1\),
  \[
    a_0 + c(b - 1) \le jk - 1 - b + (2k - 1 - b)(b - 1) = jk - 2k + b(2k - 1 - b) \le jk + k^2 - 3k \le q(k - 1)
  \]
  (using \(q \ge 2k - 2\) when \(j \le k - 1\), and \((2j - 1)(k - 1) - (jk + k^2 - 3k) = (j - k)(k - 2) + 1 > 0\) when \(j \ge k\)), contradiction!
- If \(q \in \{2k - 4, 2k - 3\}\), then \(l = q - k + 2\) and \(q \ge 2(k - 1) - 2\), so floor \(k - 1\) still requires order \(\ge q(k - 1) + 1\). Again \(b = 0\) fails, and \(q(k - 1) + 1 \le a_0 + c(b - 1) \le jk - 2k + b(2k - e - b)\) fails whenever \(j < l\) (by at least \(2k - q \ge 3\)) or \(e \ge 2\) (by at least \(2k - q - 1 \ge 2\)). Thus only \(e = 1, j = l\) can fail, giving \(|H_i(o)| \ge ik\) and \(|H_l(o)| \ge lk - 1\) everywhere; by (0.1) at \(i + l = q\), every `QFree(q)` digraph of floor \(k\) has order \(\ge qk - \eta\) where \(\eta := \mathbf{1}[i = l]\). Completing \(G[H_{l-1}(o)]\) to floor \(k\) yields a `QFree(q)` digraph \(G^*\) of order \(m \in [qk - \eta,\ l k - 1 - b + b(2k - 1 - b)] \subseteq [qk - \eta,\ qk]\) using \(T = m - a_0 \ge k(k - 2) + 1 + b - \eta > 0\) added independent copies distributed across \(c \le 2k - 1\) targets. Different copies in a fiber have no walk of length \(\le q\) between them, creating \(\sum t_y(t_y + 1) \ge T^2 / c + T\) non-comparable ordered pairs in (0.1). For odd \(q\) (\(\eta = 0\)), (0.1) gives \(m(m - 1) \ge m(qk - 1) + \text{gaps}\), so \(\text{gaps} \le m(m - qk) \le 0\), contradicting \(T > 0\)! For even \(q = 2k - 4\) (\(\eta = 1, k \ge 4\)), \(m(m - 1) \ge m(qk - 2) + \text{gaps}\) allows at most \(m(m + 1 - qk) \le m\) gaps, whereas \(T \ge k(k - 2) > 2k - 1 \ge c\) forces \(\sum t_y(t_y + 1) > 2T \ge 2k(k - 2) = qk \ge m\), contradiction! \(\square\)

---

### 1.3. Unconditional All-\(q\), All-\(d\) Unit-Excess Theorem and General Positive-Excess Lower Bounds

Combining Theorem 1.1(1) with Lemma 1.2 produces our two headline positive-excess directed Freiman–Plünnecke theorems.

### Theorem 1.3 (Unconditional All-\(q\), All-\(d\) Unit-Excess Directed Freiman–Plünnecke Theorem)
*Let \(q \ge 2\) and \(d \ge 1\) be arbitrary integers. Let \(D = (V, A)\) be **any** finite nonempty `QFree(q)` digraph of arbitrary order \(n\) (strong connectivity is not required) with \(\delta^+(D) \ge d\), acyclic first layers \(D[O_x]\), and **unit 2-step excess** \(|H_2(x)| \le 2d + 1\) for every \(x \in V\). Then:*
1. *For every \(x \in V\) and every \(1 \le j \le \lceil q/2 \rceil\),*
   \[
     |H_j(x)| \ge j d.
   \]
2. *For every \(d\)-out-regular spanning subgraph \(D' \subseteq D\) and every sink selector \(f(x) \in O_{D'}(x)\), whenever \(d \ge \lfloor q/2 \rfloor + 3\) (and in fact whenever \(d \ge 5\) at \(q \in \{5, 7\}\) or \(d \ge 4\) at \(q = 6\)), the minimal shell-collision gap satisfies \(r_{\min}(D', f) \ge \lceil q/2 \rceil\), so the first \(\lceil q/2 \rceil\) shells \(O_{D'}(x), O_{D'}(f(x)), \dots, O_{D'}(f^{\lceil q/2 \rceil - 1}(x))\) are pairwise disjoint.*
3. *Consequently, **$n \ge q d + 1$ holds unconditionally for all \(q \ge 2\) and all \(d \ge 1\)**.*

**Proof.** By Lemma 0.1, pass to a \(d\)-out-regular spanning subgraph \(D' \subseteq D\) that is `QFree(q)` with acyclic first layers and \(|H_2^{D'}(x)| \le 2d + 1\). It suffices to prove \(|H_j^{D'}(x)| \ge j d\) for all \(1 \le j \le \lceil q/2 \rceil\) (then (0.1) at \(\lfloor q/2 \rfloor + \lceil q/2 \rceil = q\) immediately gives \(n \ge qd + 1\)).
- If \(q \in \{2, 3, 4\}\), Lemma 1.2(A)(1) already gives \(|H_j^{D'}(x)| \ge j d\) for \(1 \le j \le \lceil q/2 \rceil \le 2\) and \(n \ge qd + 1\).
- If \(q \ge 5\) and \(d \le \lfloor q/2 \rfloor + 2\), then \(2d - 4 \le 2\lfloor q/2 \rfloor \le q\), so Lemma 1.2(C) directly gives \(|H_j^{D'}(x)| \ge j d\) for all \(1 \le j \le \lceil q/2 \rceil\) and \(n \ge qd + 1\).
- Assume \(q \ge 5\) and \(d \ge \lfloor q/2 \rfloor + 3\) (note \(d \ge 5 > 2\)), and fix any sink selector \(f(x) \in O_{D'}(x)\). Suppose for contradiction that for some \(x \in V\) the first \(l := \lceil q/2 \rceil\) shells \(O_{D'}(x), \dots, O_{D'}(f^{l-1}(x))\) are not pairwise disjoint, so a minimal collision gap \(r \in \{2, \dots, l - 1\}\) occurs along that orbit. By Theorem 1.1(1) at \(t = 1\), the induced subgraph \(G := D'[U]\) is `QFree(q)` with acyclic first layers, order \(|U| \le (r + 1)d - 1 \le l d - 1\), and \(\delta^+(G) \ge d - 2 \ge 1\). On the other hand, Lemma 1.2(A)(3) gives \(|U| > C_q(d - 2) + 1\). Comparing the two bounds requires
  \[
    C_q(d - 2) + 1 < l d - 1 \iff (C_q - l) d < 2 C_q - 2.
  \]
  Check every \(q \ge 5\) directly:
  - \(q = 5\) (\(l = 3, C_5 = \frac{14}{3}\)): \(\frac{5}{3} d < \frac{22}{3} \iff d \le 4\), contradicting \(d \ge 5\)!
  - \(q = 6\) (\(l = 3, C_6 = \frac{16}{3}\)): \(\frac{7}{3} d < \frac{26}{3} \iff d \le 3\), contradicting \(d \ge 4\) (and \(d \ge 6\))!
  - \(q = 7\) (\(l = 4, C_7 = \frac{92}{15}\)): \(\frac{32}{15} d < \frac{154}{15} \iff d \le 4\), contradicting \(d \ge 5\) (and \(d \ge 6\))!
  - \(q \ge 8\) (\(l \le \frac{q + 1}{2}\), \(C_q = \frac{q}{2} + \frac{44}{15}\)): we have \(C_q - l \ge \frac{44}{15} - \frac{1}{2} = \frac{73}{30}\) and \(2 C_q - 2 = q + \frac{58}{15}\), forcing
    \[
      d < \frac{30}{73} q + \frac{116}{73}.
    \]
    Yet \(d \ge \lfloor q/2 \rfloor + 3 \ge \frac{q + 5}{2}\), and \(\frac{q + 5}{2} - (\frac{30}{73} q + \frac{116}{73}) = \frac{13 q + 133}{146} > 0\) for all \(q \ge 0\), a contradiction!

Thus \(r_{\min}(D', f) \ge l = \lceil q/2 \rceil\), so for every \(x \in V\) and every \(1 \le j \le l\), \(|H_j(x)| \ge |H_j^{D'}(x)| \ge |\bigsqcup_{s=0}^{j-1} O_{D'}(f^s(x))| = j d\), and (0.1) forces \(n \ge qd + 1\). \(\square\)

### Theorem 1.4 (General Positive-Excess Linear Lower Bounds and Two-Ended Average-Excess Squeeze)
*Let \(q \ge 5\), \(d \ge 1\), \(t \ge 1\), and let \(D = (V, A)\) be any `QFree(q)` digraph of arbitrary order \(n\) with \(\delta^+(D) \ge d\) and acyclic first layers \(D[O_x]\).*
1. *(All-\(q\) explicit linear lower bounds on \(r_{\min}\), \(|H_j(x)|\), and \(n\))* Suppose \(|H_2(x)| \le 2d + t\) for all \(x \in V\) and \(d > 2t\). Then for every \(d\)-out-regular spanning subgraph \(D' \subseteq D\) and every sink selector \(f\), the minimal shell-collision gap satisfies
   \[
     r_{\min}(D', f) \ge \left\lceil C_q \!\left(1 - \frac{2t}{d}\right) + \frac{2}{d} \right\rceil - 1, \tag{1.6}
   \]
   forcing \(|H_j(x)| \ge j d\) for every \(x \in V\) and every \(1 \le j \le \min(q, r_{\min}(D', f))\). In particular, **\(n \ge qd + 1\) holds unconditionally** whenever
   \[
     (C_q - \lceil q/2 \rceil)\, d + 2 \ge 2 C_q\, t \quad \Longleftrightarrow \quad \begin{cases}
       t \le \frac{5}{28} d + \frac{3}{14} & (q = 5), \\[3pt]
       t \le \frac{7}{32} d + \frac{3}{16} & (q = 6), \\[3pt]
       t \le \frac{8}{46} d + \frac{15}{92} & (q = 7), \\[3pt]
       d \ge \frac{30}{73} q t + \frac{176}{73} t - \frac{60}{73} & (q \ge 8).
     \end{cases} \tag{1.7}
   \]
2. *(\(q\)-independent linear-in-\(d\) excess regime)* For any \(q \ge 4\) and any rational \(a_q \in [\frac{1}{2}, 1)\) satisfying (1.4) (which achieves \(a_q > \frac{1}{2}\) for all \(q \ge 96\) and \(a_q = 1 - O(q^{-1/2})\) as \(q \to \infty\)), under \(|H_2(x)| \le 2d + t\) (\(d > 2t\)) we obtain
   \[
     r_{\min}(D', f) \ge \left\lceil a_q q \!\left(1 - \frac{2t}{d}\right) + \frac{2}{d} \right\rceil - 1. \tag{1.8}
   \]
   Consequently, whenever
   \[
     t \le \frac{1}{2}\!\left(1 - \frac{\lceil q/2 \rceil}{a_q q}\right) d = \left(\frac{1}{4} - O\!\left(q^{-1/2}\right)\right) d,
   \]
   we have \(r_{\min}(D', f) \ge \lceil q/2 \rceil\), \(|H_j(x)| \ge jd\) (\(\forall 1 \le j \le \lceil q/2 \rceil\)), and **\(n \ge qd + 1\)**.
3. *(Two-ended average-excess squeeze at \(q = 5, 6\))* Drop the pointwise upper bound on \(|H_2(x)|\), and let \(\bar{\tau} := \frac{1}{n} \sum_{x \in V} (|H_2(x)| - 2d) \ge 0\) be the **average** 2-step excess of \(D\). Then:
   - At \(q = 5\): **\(\bar{\tau} \ge \frac{\sqrt{30} - 4}{7}\, d \approx 0.21104\, d\) forces \(n \ge 5d + 1\)** (squeezing all arbitrary-degree acyclic-first-layer `QFree(5)` digraphs from below at pointwise \(t \le \frac{5}{28} d \approx 0.17857\, d\) and from above at average \(\bar{\tau} \ge 0.21104\, d\));
   - At \(q = 6\): **\(\bar{\tau} \ge \frac{\sqrt{7} - 1}{3}\, d \approx 0.54858\, d\) forces \(n \ge 6d + 1\)** (alongside pointwise \(t \le \frac{7}{32} d = 0.21875\, d\)).

**Proof.**
*(1)–(2)* At a minimal collision gap \(r = r_{\min}(D', f) \in \{2, \dots, q - 1\}\), Theorem 1.1(1) gives a `QFree(q)` induced subgraph \(G = D'[U]\) with acyclic first layers, order \(|U| \le (r + 1)d - 1\), and \(\delta^+(G) \ge d - 2t \ge 1\). Applying Lemma 1.2(A)(3) gives \((r + 1)d - 1 > C_q(d - 2t) + 1 \implies r + 1 > C_q(1 - 2t/d) + 2/d\), which proves (1.6) (since \(r\) is an integer) and yields \(r_{\min} \ge \lceil q/2 \rceil\) whenever \(C_q(d - 2t) + 1 \ge \lceil q/2 \rceil d - 1\), i.e. (1.7). Substituting Lemma 1.2(B) in place of Lemma 1.2(A)(3) gives \((r + 1)d - 1 \ge a_q q(d - 2t) + 1\), proving (1.8) and the linear-in-\(d\) threshold \(t \le \frac{1}{2}(1 - \frac{\lceil q/2 \rceil}{a_q q}) d\).

*(3)* By (1.2), writing \(m_2(x) := |H_2(x)| \ge 2d\), every \(x \in V\) satisfies \(|H_3(x)| > f(m_2(x))\), where \(f(m) := \frac{3 m^2 + 2 d m}{4 m - 2 d}\). Put \(u := 2 m - d \ge 3 d > 0\) (\(m = \frac{u + d}{2}\)); then
\[
  f(m) = \frac{3}{8} u + \frac{5}{4} d + \frac{7 d^2}{8 u}, \qquad
  g(m) := m + f(m) = \frac{7 m^2}{4 m - 2 d} = \frac{7}{8}\!\left(u + 2 d + \frac{d^2}{u}\right).
\]
Both \(f\) and \(g\) are strictly convex on \(m \ge 2d\) (since \(f''(m) = \frac{7 d^2}{u^3} > 0\) and \(g''(m) = \frac{7 d^2}{u^3} > 0\)). By (0.1) and Jensen's inequality on \(\bar{m}_2 := \frac{1}{n}\sum_{x \in V} m_2(x) = 2d + \bar{\tau}\):
- At \(q = 5\): \(n - 1 \ge \frac{1}{n}\sum_{x \in V} (|H_2(x)| + |H_3(x)|) > \frac{1}{n}\sum_{x \in V} g(m_2(x)) \ge g(\bar{m}_2)\). Whenever \(7 \bar{m}_2^2 - 20 d \bar{m}_2 + 10 d^2 \ge 0\) (i.e. \(\bar{m}_2 \ge \frac{10 + \sqrt{30}}{7} d \iff \bar{\tau} \ge \frac{\sqrt{30} - 4}{7} d\)), we have \(g(\bar{m}_2) \ge 5d\), forcing \(n - 1 > 5d - 1\) and \(n \ge 5d + 1\) (indeed \(n > 5d + 1\) strictly!).
- At \(q = 6\): \(n - 1 \ge \frac{2}{n}\sum_{x \in V} |H_3(x)| > 2 f(\bar{m}_2)\). Whenever \(3 \bar{m}_2^2 - 10 d \bar{m}_2 + 6 d^2 \ge 0\) (i.e. \(\bar{m}_2 \ge \frac{5 + \sqrt{7}}{3} d \iff \bar{\tau} \ge \frac{\sqrt{7} - 1}{3} d\)), we have \(2 f(\bar{m}_2) \ge 6d\), forcing \(n \ge 6d + 1\). \(\square\)

---

## 2. Relaxing Acyclicity of \(D[O_x]\): Automatic Acyclicity Through \(d \le q + 1\) and Blow-Up Tower Rigidity

We now remove the acyclicity hypothesis on \(D[O_x]\) from `Carbon #7 Theorem 3.1`. When \(d \le \lfloor q/2 \rfloor\), \(|O_x| \le |H_2(x)| \le 2d \le q\) forces \(D[O_x]\) to be acyclic trivially. Remarkably, for all \(q \ge 3\), no cyclic first layer can survive even up through \(d = q + 1\)—and at the exact threshold \(d = q + 2\), cyclic traps rigidly force the cyclic blow-up hierarchy \(C_m[C_{q+1}]\).

### Theorem 2.1 (Unconditional Automatic Acyclicity Through \(d \le q + 1\), All \(q \ge 3\))
*Let \(q \ge 3\) (\(g = q + 1\)), let \(1 \le d \le q + 1\), and let \(D = (V, A)\) be any strongly connected `QFree(q)` digraph of arbitrary order \(n\) with \(\delta^+(D) \ge d\) and \(|H_2(x)| \le 2d\) for every \(x \in V\). Then **every first layer \(D[O_x]\) is automatically acyclic**, so `Carbon #7 Theorem 3.1` applies unconditionally: \(D\) is \(d\)-out-regular, \(|H_j(x)| = j d\) for all \(1 \le j \le q\), and \(n \ge qd + 1\).*

*Moreover, the cutoff bound \(q \ge 3\) is sharp: at \(q = 2, d = 3 = q + 1\), the prime regular Paley tournament \(QR_7 = \operatorname{Cay}(\mathbb{Z}_7, \{1, 2, 4\})\) satisfies \(|H_2(x)| = 6 = 2d\) while \(D[O_x] \cong C_3\) is cyclic.*

**Proof.** Suppose for contradiction that \(D[O_x]\) contains a directed cycle for some \(x \in V\). Then \(|O_x| \ge g = q + 1 \ge d\). Let \(K \subseteq O_x\) be a terminal strongly connected component (sink-SCC) of \(D[O_x]\), so \(O(K) \cap O_x \subseteq K\).

- *Case 1: \(|K| = 1\) (\(K = \{s\}\), a sink of \(D[O_x]\)).* Then \(O_s \cap O_x = \varnothing\), so \(2d \ge |H_2(x)| \ge |O_x| + |O_s| \ge |O_x| + d\), forcing \(|O_x| \le d \le g\). Combined with \(|O_x| \ge g\), this forces \(d = g\) and \(|O_x| = g\). Removing the sink \(s\) leaves \(O_x \setminus \{s\}\) of size \(q\), which is acyclic by `QFree(q)`, so \(D[O_x]\) itself is acyclic, contradiction.

- *Case 2: \(|K| \ge 2\).* Since \(D[K]\) is strong and `QFree(q)`, \(|K| \ge g = q + 1\). Could \(|O_x| = 2d\)? Then \(O(O_x) \subseteq O_x\) makes \(O_x\) nonempty and out-closed, contradicting strong connectivity and looplessness (\(x \notin O_x\)). Hence \(g \le |K| \le |O_x| \le 2d - 1 \le 2q + 1\).

  - *Subcase 2a: \(|K| = |O_x| = 2q + 1\) (only possible when \(d = q + 1 = g\)).* Then \(|H_2(x) \setminus O_x| \le 1\), so every \(u \in O_x\) sends at most \(1\) arc outside \(O_x\) and hence has internal outdegree \(d^+_{D[O_x]}(u) \ge d - 1 = q\). Thus \(D[O_x]\) is a `QFree(q)` digraph of order \(2q + 1\) with \(\delta^+(D[O_x]) \ge q\); by orientation \(e(O_x) \le \binom{2q+1}{2} = q(2q + 1)\), so \(D[O_x]\) is a \(q\)-regular tournament on \(2q + 1 \ge 7\) vertices. Every tournament with \(\delta^+ \ge 1\) contains a directed \(3\)-cycle (take a shortest directed cycle), contradicting `QFree(q)` for \(q \ge 3\).

  - *Subcase 2b: \(|K| \le 2q\).* Every `QFree(q)` digraph of order \(\le 2q\) has minimum outdegree \(\le 1\) (since \(\delta^+ \ge 2\) implies order \(\ge 2q + 1\) by Lemma 1.2(C) at \(k = 2\)). Thus some \(u \in K\) has \(d^+_K(u) = 1\), hence \(|O_u \setminus O_x| \ge d - 1\), giving \(2d \ge |H_2(x)| \ge |O_x| + (d - 1) \implies |O_x| \le d + 1\). Set \(B_x := H_2(x) \setminus O_x\).
    - If \(d \le q - 1\): \(|O_x| \le d + 1 \le q < g\), contradicting \(|O_x| \ge g\).
    - If \(d = q\): \(|O_x| = |K| = g\), so \(D[O_x] \cong C_g\), \(|B_x| = q - 1\), and every \(u \in O_x\) sends to all of \(B_x\). Then \(D[B_x]\) (order \(q - 1\)) is acyclic and has a sink \(b^* \in B_x\) with \(O_{b^*} \cap (O_x \cup B_x) = \varnothing\) (no \(2\)-cycle with \(O_x\)). For any \(u \in O_x\) with next two cycle vertices \(u_1, u_2 \in O_x\), \(H_2(u) \supseteq \{u_1, u_2\} \sqcup B_x \sqcup O_{b^*}\) has size \(\ge 2 + (q - 1) + q = 2q + 1 > 2d\), contradiction!
    - If \(d = q + 1 = g\) and \(|O_x| = g + 1\): then \(|B_x| = g - 1 = q\), so \(D[B_x]\) is acyclic and has a sink \(b^* \in B_x\).
      - If \(|K| = g\): \(D[K] \cong C_g\) sends completely to \(B_x\), so \(O_{b^*} \cap (K \cup B_x) = \varnothing\), giving \(|H_2(u)| \ge |\{u_1, u_2\} \sqcup B_x \sqcup O_{b^*}| \ge 2 + (g - 1) + g = 2g + 1 > 2d\) for any \(u \in K\), contradiction!
      - If \(|K| = g + 1\): take a shortest directed cycle \(C\) of \(D[K]\). Either \(D[K] \cong C_{g+1}\) (every \(u \in K\) has \(d^+_K(u) = 1\) and sends completely to \(B_x\), giving the same contradiction \(|H_2(u)| \ge 2g + 1\)), or \(C = (c_0 \to \dots \to c_{g-1} \to c_0) \cong C_g\) plus one vertex \(v \notin C\). By `QFree(q)`, any \(c_i \in I_K(v)\) and \(c_j \in O_K(v)\) satisfy \(j - i \in \{1, 2\} \pmod g\); since \(g \ge 4\) and \(K\) is strong, either \(I_K(v) = \{c_0\}\) with \(O_K(v) \subseteq \{c_1, c_2\}\) (so only vertices in \(\{c_0, v\}\) can have \(d^+_K \ge 2\); taking \(u = c_1\) gives \(c_2, c_3 \notin \{c_0, v\}\), whence \(O_{b^*}\) avoids \(\{c_2, c_3\} \sqcup B_x\) and \(|H_2(c_1)| \ge 2 + (g - 1) + g = 2g + 1\)), or \(I_K(v) = \{c_0, c_1\}\) with \(O_K(v) = \{c_2\}\) (so only \(\{c_0, c_1\}\) have \(d^+_K \ge 2\); taking \(u = v\) gives \(c_2, c_3 \notin \{c_0, c_1\}\) and \(|H_2(v)| \ge 2 + (g - 1) + g = 2g + 1\)), contradiction!
    - If \(d = q + 1 = g\) and \(|O_x| = g\): then \(D[O_x] \cong C_g\) (\(a_0 \to \dots \to a_{g-1} \to a_0\)), and \(|B_x| \in \{g - 1, g\}\).
      - If \(|B_x| = g - 1\): every \(a_i\) sends completely to \(B_x\), a sink \(b^* \in B_x\) avoids \(O_x \cup B_x\), and \(|H_2(a_0)| \ge 2 + (g - 1) + g = 2g + 1 > 2d\), contradiction!
      - If \(|B_x| = g\): each \(a_i \in O_x\) omits a unique \(m(a_i) \in B_x\), and not all \(m(a_i)\) are equal (by definition of \(B_x\)). Any "bad" vertex \(b \in B_x\) sending \(b \to a_j\) must be omitted by all \(q - 1\) consecutive vertices \(a_j, a_{j+1}, \dots, a_{j+q-2}\) (else \(b \to a_j \to \dots \to a_{j+k} \to b\) has length \(k + 2 \le q\)).
        - For \(q \ge 4\): \(2(q - 1) > q + 1 = g\), so at most one bad vertex exists. Choose consecutive \(a \to a'\) on \(O_x\) with \(m(a) \ne m(a')\) and \(m(a) = b_{\mathrm{bad}}\) if a bad vertex exists. Then \(H_2(a) \supseteq \{a', a''\} \sqcup B_x\) (size \(g + 2\)), leaving at most \(g - 2\) vertices outside \(O_x \cup B_x\). Every \(b \in S := B_x \setminus \{m(a)\}\) (\(|S| = q\)) is non-bad (sends \(0\) arcs to \(O_x\)), so \(b\) sends \(\ge g - (g - 2) = 2\) arcs into \(B_x\) and hence \(\ge 1\) arc inside \(S\), forcing a directed cycle in \(D[S]\) of length \(\le q\), contradiction!
        - For \(q = 3\) (\(g = 4\)): at most two bad vertices \(b_1, b_2\) exist, and if there are two they must partition \(C_4\) into runs \(m(a_0) = m(a_1) = b_1\) and \(m(a_2) = m(a_3) = b_2\). At \(a_1 \to a_2\), \(H_2(a_1) \supseteq \{a_2, a_3\} \sqcup B_x\) (size \(6\)), leaving at most \(2\) vertices outside \(O_x \cup B_x\); thus the two non-bad vertices \(b_3, b_4 \in B_x\) each have \(d^+_{D[B_x]}(b_i) \ge 4 - 2 = 2\). Meanwhile \(b_2 \in O_{a_1}\) can send only to \(a_2\) in \(O_x\) (since \(b_2 \to a_3 \to a_0 \to b_2\) would be a \(3\)-cycle), so \(d^+_{D[B_x]}(b_2) \ge 4 - 1 - 2 = 1\); symmetrically at \(a_3 \to a_0\), \(d^+_{D[B_x]}(b_1) \ge 1\). Hence \(e(B_x) \ge 2 + 2 + 1 + 1 = 6 = \binom{4}{2}\), making \(D[B_x]\) a \(4\)-vertex tournament with \(\delta^+ \ge 1\), which necessarily contains a directed \(3\)-cycle, contradiction!

This rules out all cyclic first layers for \(q \ge 3, d \le q + 1\). \(\square\)

### Theorem 2.2 (Exact Blow-Up Tower Rigidity at \(d = q + 2\) and General \(d = (q + 1)d_0 + 1\))
*Let \(q \ge 2\) (\(g = q + 1\)), and let \(D = (V, A)\) be a strongly connected `QFree(q)` digraph of arbitrary order \(n\) with \(\delta^+(D) \ge d\) and \(|H_2(z)| \le 2d\) for every \(z \in V\).*
1. *(Exact \(C_m[C_{q+1}]\) rigidity at \(d = q + 2\))* Put \(d = q + 2 = g + 1\). Suppose some vertex \(x \in V\) has a cyclic terminal SCC \(K_x \subseteq O_x\) of order \(g\) (hence \(D[K_x] \cong C_g\)) satisfying either (i) \(|O(K_x) \setminus K_x| = g\) (any \(q \ge 2$), or (ii) \(d_x^+ = g + 1\) (any \(q \ge 4\)). Then
   \[
     D \cong C_m[C_{q+1}] \qquad \text{for some integer } m \ge q + 1,
   \]
   forcing \(D\) to be \(d\)-regular, \(|H_j(z)| = j d\) for all \(1 \le j \le q\) and \(z \in V\), and \(n = m(q + 1) \ge (q + 1)^2 = qd + 1\) (with equality iff \(D \cong T_2 = C_{q+1}[C_{q+1}]\)).
2. *(General blow-up hierarchy at \(d = (q + 1)d_0 + 1\))* Let \(d_0 \ge 1\) satisfy \(d_0 \le 5\) or \(q \ge 2d_0 - 4\) (so `DATG #106 Theorem 1` holds at degree \(d_0\)), put \(m_0 := q d_0 + 1\) and \(d := d_0 + m_0 = (q + 1)d_0 + 1\). Suppose some vertex \(x \in V\) has a terminal SCC \(K_x \subseteq O_x\) of order \(m_0\) with \(|O(K_x) \setminus K_x| = m_0\). Then
   \[
     D \cong C_m[H_0, H_1, \dots, H_{m-1}] \qquad \text{for some integer } m \ge q + 1,
   \]
   where every layer \(H_r\) is a tight doubly \(d_0\)-regular `QFree(q)` digraph of order \(m_0\) with \(|H_2^{H_r}| = 2d_0\); consequently \(D\) is \(d\)-regular, \(|H_j(z)| = jd\) for all \(1 \le j \le q\), and \(n = m m_0 \ge (q + 1)m_0 = qd + 1\).
3. *(Sharpness at \(q = 2, d = 4 = q + 2\))* The prime \(4\)-regular circulant tournament \(\operatorname{Cay}(\mathbb{Z}_9, \{1, 2, 3, 5\})\) has strongly connected \(D[O_x]\) of order \(4\) and \(|H_2(x)| = 8 = 2d\), yet is not a blow-up \(C_m[C_3]\).

**Proof.**
*(2) (which simultaneously proves (1)(i) at \(d_0 = 1\)).* Put \(L_0 := K_x\) (\(|L_0| = m_0\)) and \(L_1 := O(L_0) \setminus L_0\) (\(|L_1| = m_0\)). Every \(u \in L_0\) sends at most \(m_0\) arcs outside \(L_0\), hence has internal outdegree \(\ge d - m_0 = d_0\) in \(D[L_0]\). Since \(D[L_0]\) is `QFree(q)` of order \(m_0 = q d_0 + 1\) with \(\delta^+(D[L_0]) \ge d_0\), `DATG #106 Theorem 1` (at \(d_0 = 1\), simply `QFree(q)` on \(q + 1\) vertices!) forces \(D[L_0]\) to be doubly \(d_0\)-regular with \(|H_2^{L_0}(u)| = 2d_0\) for all \(u \in L_0\). Consequently, every \(u \in L_0\) has \(d^+(u) \ge d = d_0 + m_0\) with \(d_0\) exits inside \(L_0\) and at most \(m_0\) exits outside \(L_0\), forcing \(d^+(u) = d\) and a **complete join \(L_0 \Rightarrow L_1\)**.

By complete join \(L_0 \Rightarrow L_1\) and `QFree(q)`, \(L_1\) sends no arc back to \(L_0\). For any \(u \in L_0\), \(O_u = O_{L_0}(u) \sqcup L_1\), so \(H_2(u) = H_2^{L_0}(u) \sqcup L_1 \sqcup (O(L_1) \setminus L_1)\) (disjoint union!). Since \(|H_2(u)| \le 2d = 2d_0 + 2m_0\) and \(|H_2^{L_0}(u)| = 2d_0\), we obtain \(|O(L_1) \setminus L_1| \le m_0\). Thus every \(v \in L_1\) has internal outdegree \(\ge d - m_0 = d_0\) in \(D[L_1]\) of order \(m_0 = q d_0 + 1\). Again \(D[L_1]\) must be doubly \(d_0\)-regular with \(|H_2^{L_1}(v)| = 2d_0\), forcing \(|O(L_1) \setminus L_1| = m_0\) and a complete join \(L_1 \Rightarrow L_2 := O(L_1) \setminus L_1\).

Inductively define layers \(L_0 \Rightarrow L_1 \Rightarrow L_2 \Rightarrow \cdots\), each of order \(m_0\) with \(O_u = O_{L_r}(u) \sqcup L_{r+1}\) for all \(u \in L_r\). Notice that for every \(u \in L_r\), \(L_{r+1}\) is the **unique** terminal SCC of \(D[O_u]\) (since \(O_{L_r}(u) \Rightarrow L_{r+1}\) is complete and \(L_{r+1}\) is strongly connected sending nothing back to \(L_r\)). Hence if \(L_r \cap L_s \ne \varnothing\) for some \(r < s\), picking \(v \in L_r \cap L_s\) forces \(L_{r+1} = L_{s+1}\), and then \(O_{L_r}(v) = O_v \setminus L_{r+1} = O_{L_s}(v)\); iterating along strongly connected \(L_r\) gives \(L_r = L_s\). Thus the layers form a disjoint periodic cycle \(L_0 \Rightarrow L_1 \Rightarrow \dots \Rightarrow L_{m-1} \Rightarrow L_0\) with \(m \ge q + 1\) (by `QFree(q)`). Since \(O(L_r) = L_r \cup L_{r+1}\), \(\bigsqcup_{r=0}^{m-1} L_r\) is nonempty and out-closed, hence equals \(V\) by strong connectivity! Thus \(D \cong C_m[H_0, \dots, H_{m-1}]\), where \(H_j(z) = H_j^{H_r}(z) \sqcup \bigsqcup_{t=1}^j L_{r+t}\) has exact size \(j d_0 + j m_0 = j d\) for all \(1 \le j \le q\) (using `DATG #106 Theorem 1` inside each \(H_r\)).

*(1)(ii)* Assume \(q \ge 4\), \(d = g + 1\), \(d_x^+ = g + 1\), and \(K_x \subseteq O_x\) is a terminal SCC of size \(g\) (\(O_x = \{w_x\} \sqcup K_x\), \(D[K_x] \cong C_g\)). Set \(B_x := O(K_x) \setminus K_x\); then \(O_x \sqcup B_x \subseteq H_2(x)\) forces \(|B_x| \in \{g, g + 1\}\). If \(|B_x| = g\), part (1)(i) gives \(D \cong C_m[C_g]\). Suppose for contradiction that \(|B_x| = g + 1\); then each \(a \in K_x\) omits a unique \(m(a) \in B_x\), not all equal. Since \(q \ge 4 \implies 2(q - 1) > g\), at most one bad vertex \(b_{\mathrm{bad}} \in B_x\) can send to \(K_x\). Choose consecutive \(a \to a'\) on \(K_x\) with \(m(a) \ne m(a')\) and \(m(a) = b_{\mathrm{bad}}\) if one exists. Then \(H_2(a) \supseteq \{a', a''\} \sqcup B_x\) (size \(g + 3\)), leaving at most \(g - 1\) vertices in \(C := H_2(a) \setminus (K_x \sqcup B_x)\). Every \(b \in S := B_x \setminus \{m(a)\}\) (\(|S| = g\)) sends \(0\) arcs to \(K_x\) and at most \(g - 1\) arcs outside \(K_x \sqcup B_x\), hence \(\ge 2\) arcs into \(B_x = S \sqcup \{m(a)\}\) and \(\ge 1\) arc inside \(S\). Since \(|S| = g\) and \(D\) is `QFree(q)`, \(D[S] \cong C_g\) is forced, every \(b \in S\) has internal outdegree \(1\) in \(S\), and therefore every \(b \in S\) must send to \(m(a)\) and to all \(g - 1\) vertices of \(C\). Set \(K' := \{m(a)\} \sqcup C\) (\(|K'| = g\)); then \(S \Rightarrow K'\) is a complete join (forbidding \(K' \to S\)). For any \(b \in S\), \(O_b = \{b_1\} \sqcup K'\). If \(D[K']\) were acyclic, a sink \(z \in K'\) would avoid \(S \sqcup K'\), giving \(|H_2(b)| \ge |\{b_1, b_2\} \sqcup K' \sqcup O_z| = 2 + g + (g + 1) = 2g + 3 > 2d\), impossible. Thus \(D[K'] \cong C_g\) is a terminal SCC of \(D[O_b]\) of size \(g\), and since \(H_2(b) \supseteq \{b_1, b_2\} \sqcup K' \sqcup (O(K') \setminus K')\) has size \(\le 2g + 2\), we get \(|O(K') \setminus K'| = g\). Applying part (1)(i) at \(b\) forces \(D \cong C_m[C_g]\), contradicting \(|B_x| = g + 1\). Part (3) is verified directly in `Suite 2` of `verify_neon2.py`. \(\square\)

---

## 3. Upgraded Markov-Selector and Multi-Step Block Fiber-SOS Certificates (`Certificate MGF`)

### 3.1. Unified Markov / Multi-Step Block / Weighted Fiber-SOS and Asymmetric Laplacian Absorption

Let \(D = (V, A)\) be any sinkless `QFree(q)` digraph (\(q \ge 2\)). Replacing the single deterministic selector \(f(x) \in O_x\) of `Carbon #7 §3.2` by a family of **fractional / Markov-kernel** transition matrices \(Q_0, Q_1, \dots, Q_{q-2} \in \mathbb{R}_{\ge 0}^{V \times V}\) satisfying:
- \(Q_0 = I\), and for every \(t \in \{1, \dots, q - 2\}\), \(Q_t\) is row-stochastic (\(Q_t \ge 0\), \(Q_t \mathbf{1} = \mathbf{1}\)) with reach-bounded support \(\operatorname{supp}(Q_t) \subseteq \{(x, z) : z \in H_t(x)\}\) (in particular, \(Q_t = P^t\) for any row-stochastic Markov kernel \(P\) supported on \(A\), or time-inhomogeneous \(Q_t = P^{(1)} \cdots P^{(t)}\)).

Define
\[
  S_Q := I + \sum_{t=0}^{q-2} Q_t = 2 I + \sum_{t=1}^{q-2} Q_t, \qquad
  m_Q(x, y) := \sum_{t=0}^{q-2} (Q_t A)_{xy},
\]
\[
  R_{xy}^{(Q)} := \mathbf{1}\big[y \notin \{x\} \sqcup I_x\big] \cdot \big(1 - m_Q(x, y)\big), \qquad
  \mathcal{K}_Q := \sum_{t=1}^{q-2} \operatorname{Sym}(I - Q_t) + q\,\operatorname{Sym}\!\big(R^{(Q)}\big).
\]

### Theorem 3.1 (Markov-Kernel Identity `(MGF-2)`, Weighted Multi-Step Block Fiber-SOS `(MGF-SOS)`, and Laplacian Absorption)
*Let \(q \ge 2\), let \(D = (V, A)\) be any sinkless `QFree(q)` digraph, and let \(Q_0 = I, Q_1, \dots, Q_{q-2}\) be row-stochastic with \(\operatorname{supp}(Q_t) \subseteq H_t\).*
1. *(Exact Markov quadratic identity)* For every \(w \in \mathbb{R}^V\),
   \[
     q\,(\mathbf{1}^\top w)^2 - w^\top S_Q M_D w = w^\top \mathcal{K}_Q w. \tag{MGF-2}
   \]
   *Whenever \(\mathcal{K}_Q\) is copositive on \(\mathbb{R}_{\ge 0}^V\)—in particular whenever \(\mathcal{K}_Q = \mathcal{P} + \mathcal{N}\) with \(\mathcal{P} \succeq 0\) and entrywise \(\mathcal{N} \ge 0\)—one has \(v_q(D) \le 1\).*
2. *(Weighted Multi-Step Block Fiber-SOS)* For \(q \ge 3\), let \(\mathcal{B} = \{B_1, \dots, B_r\}\) be any partition of \(\{1, \dots, q - 2\}\) into nonempty blocks, let \(\overline{Q}_B := \frac{1}{|B|} \sum_{t \in B} Q_t\) be the row-stochastic block-averaged kernel, and for each \(B \in \mathcal{B}\) choose a positive diagonal matrix \(D_B = \operatorname{diag}(d_B) > 0\). Define the explicit rational PSD Gram matrix
   \[
     \mathcal{P}_{Q, D}^{\mathcal{B}} := \frac{1}{2} \sum_{B \in \mathcal{B}} |B|\,\big(D_B^{-1/2} - \overline{Q}_B D_B^{1/2}\big)\big(D_B^{-1/2} - \overline{Q}_B D_B^{1/2}\big)^\top \;\succeq\; 0, \tag{MGF-SOS}
   \]
   whose quadratic form is the manifestly nonnegative rational sum of squares \(w^\top \mathcal{P}_{Q, D}^{\mathcal{B}} w = \sum_{B \in \mathcal{B}} \frac{|B|}{2} \sum_{v \in V} \frac{1}{d_B(v)}\big(w_v - d_B(v) \sum_{y \in V} (\overline{Q}_B)_{y v} w_y\big)^2 \ge 0\). Then the exact remainder \(\mathcal{N}_{Q, D}^{\mathcal{B}} := \mathcal{K}_Q - \mathcal{P}_{Q, D}^{\mathcal{B}}\) is given by
   \[
     \mathcal{N}_{Q, D}^{\mathcal{B}} = \sum_{B \in \mathcal{B}} |B|\!\left(I - \frac{1}{2} D_B^{-1} - \frac{1}{2} \overline{Q}_B D_B \overline{Q}_B^\top\right) + q\,\operatorname{Sym}\!\big(R^{(Q)}\big). \tag{3.1}
   \]
   *In the unweighted case \(D_B = I\), the diagonal of \(\mathcal{N}_{Q, I}^{\mathcal{B}}\) is automatically nonnegative,*
   \[
     \big(\mathcal{N}_{Q, I}^{\mathcal{B}}\big)_{xx} = \frac{1}{2} \sum_{B \in \mathcal{B}} |B|\!\left(1 - \big\|(\overline{Q}_B)_{x:}\big\|_2^2\right) \ge 0, \tag{3.2}
   \]
   *and strictly positive whenever row \(x\) splits mass across \(\ge 2\) columns (by Markov branching or multi-step coupling \(|B| \ge 2\)); the off-diagonal entries (\(y_1 \ne y_2\)) are*
   \[
     \big(\mathcal{N}_{Q, I}^{\mathcal{B}}\big)_{y_1, y_2} = \frac{q}{2}\big(R_{y_1, y_2}^{(Q)} + R_{y_2, y_1}^{(Q)}\big) - \frac{1}{2} \sum_{B \in \mathcal{B}} |B|\,\big(\overline{Q}_B \overline{Q}_B^\top\big)_{y_1, y_2}. \tag{3.3}
   \]
   *(Note: for deterministic \(Q_t = P_f^t\) and singleton blocks \(\mathcal{B} = \{\{1\}, \dots, \{q - 2\}\}\), (3.3) gives \(\frac{q}{2}(R_{y_1, y_2}^{(f)} + R_{y_2, y_1}^{(f)}) - \frac{1}{2} c_f(y_1, y_2) \ge 0\), sharpening `Carbon #7`'s `(GF-Crit)` collision factor by an exact factor of \(2\).)*
3. *(Asymmetric Laplacian Diagonal Absorption — `Certificate MGF`)* Let \(E_- := \big\{\{u, v\} \in \binom{V}{2} : (\mathcal{N}_{Q, D}^{\mathcal{B}})_{uv} < 0\big\}\) with magnitudes \(c_{uv} := -(\mathcal{N}_{Q, D}^{\mathcal{B}})_{uv} > 0\). If there exist positive rational weights \(\alpha_{uv} > 0\) (\(u < v\), \(\{u, v\} \in E_-\)) such that
   \[
     \sum_{v > u : \{u, v\} \in E_-} \frac{c_{uv}}{\alpha_{uv}} + \sum_{v < u : \{v, u\} \in E_-} c_{vu}\,\alpha_{vu} \;\le\; \big(\mathcal{N}_{Q, D}^{\mathcal{B}}\big)_{uu} \qquad (\forall\, u \in V), \tag{MGF-Lap}
   \]
   then setting the explicit rational rank-1 sum of squares
   \[
     \mathcal{P}^{\mathrm{Lap}} := \sum_{\{u, v\} \in E_-,\, u < v} c_{uv} \left(\frac{1}{\alpha_{uv}} e_u e_u^\top - e_u e_v^\top - e_v e_u^\top + \alpha_{uv} e_v e_v^\top\right) \;\succeq\; 0
   \]
   produces the constructive DNN decomposition \(\mathcal{K}_Q = \big(\mathcal{P}_{Q, D}^{\mathcal{B}} + \mathcal{P}^{\mathrm{Lap}}\big) + \mathcal{N}^{\mathrm{MGF}}\) with \(\mathcal{N}^{\mathrm{MGF}} \ge 0\) entrywise, certifying **\(v_q(D) \le 1\)**.

**Proof.**
*(1)* Since \(\operatorname{supp}(Q_t) \subseteq H_t\), every \((x, y) \in \operatorname{supp}(Q_t A)\) satisfies \(y \in H_{t+1}(x) \subseteq H_{q-1}(x)\), which misses \(\{x\} \sqcup I_x\) by `QFree(q)`. Hence \(R^{(Q)} = (J - I) - A^\top - \sum_{t=0}^{q-2} Q_t A\). Expanding \(qJ - S_Q M_D\) identically as in `Carbon #7 Theorem 3.2(1)` gives
\[
  q J - S_Q M_D = \sum_{t=1}^{q-2}(I - Q_t) + q\Big((J - I) - A^\top - \sum_{t=0}^{q-2} Q_t A\Big) + q(A^\top - A).
\]
Symmetrizing kills \(q(A^\top - A)\) and yields `(MGF-2)`. Because every row of \(S_Q\) is nonnegative with row sum \(2 + (q - 2) = q\), copositivity of \(\mathcal{K}_Q\) forces \(q \min_z (M_D w)_z \le w^\top S_Q M_D w \le q\) for all \(w \in \Delta(V)\), so \(v_q(D) \le 1\).

*(2)* Expanding each block of `(MGF-SOS)` gives
\[
  \frac{|B|}{2}\big(D_B^{-1/2} - \overline{Q}_B D_B^{1/2}\big)\big(D_B^{-1/2} - \overline{Q}_B D_B^{1/2}\big)^\top
  = \frac{|B|}{2} D_B^{-1} - |B|\operatorname{Sym}(\overline{Q}_B) + \frac{|B|}{2} \overline{Q}_B D_B \overline{Q}_B^\top.
\]
Since \(|B|\operatorname{Sym}(\overline{Q}_B) = \sum_{t \in B} \operatorname{Sym}(Q_t)\) and \(\bigsqcup_{B \in \mathcal{B}} B = \{1, \dots, q - 2\}\), subtracting \(\mathcal{P}_{Q, D}^{\mathcal{B}}\) from \(\mathcal{K}_Q\) yields (3.1). At \(D_B = I\), every row \((\overline{Q}_B)_{x:} \in \Delta(V)\) satisfies \(\|(\overline{Q}_B)_{x:}\|_2^2 \le (\sum_v (\overline{Q}_B)_{xv})^2 = 1\) with equality iff the row is a standard basis vector \(e_v^\top\), yielding (3.2)–(3.3).

*(3)* Each summand of \(\mathcal{P}^{\mathrm{Lap}}\) equals \(c_{uv}(\alpha_{uv}^{-1/2} e_u - \alpha_{uv}^{1/2} e_v)(\alpha_{uv}^{-1/2} e_u - \alpha_{uv}^{1/2} e_v)^\top \succeq 0\). Subtracting \(\mathcal{P}^{\mathrm{Lap}}\) from \(\mathcal{N}_{Q, D}^{\mathcal{B}}\) zeros out every negative off-diagonal entry in \(E_-\), leaves all other off-diagonal entries unchanged (\(\ge 0\)), and leaves diagonal entries nonnegative precisely by `(MGF-Lap)`. \(\square\)

---

### 3.2. Exact Positive-Equality Characterization of `Certificate MGF`

### Theorem 3.2 (Positive-Equality Rigidity, De-Randomization, and Genuine Fractional PSD Equality)
*Let \(q \ge 2\), let \(D\) be a sinkless `QFree(q)` digraph admitting a positive primal equalizer \(M_D w = \mathbf{1}\) (\(w \in \Delta(V)\), \(w > 0\)), and suppose \(D\) passes `Certificate MGF` via \(\mathcal{K}_Q = \mathcal{P} + \mathcal{N}\) (\(\mathcal{P} \succeq 0\), \(\mathcal{N} \ge 0\)).*
1. *(Universal DNN equality law)* Necessarily \(\mathcal{N} = 0\) identically, \(\mathcal{P} w = 0\), and \(p := \frac{1}{q} S_Q^\top w > 0\) is the unique positive dual equalizer (\(M_D^\top p = \mathbf{1}\)).
2. *(De-randomization under pure unabsorbed unweighted Fiber-SOS)* If \(q \ge 3\) and \(\mathcal{P} = \mathcal{P}_{Q, I}^{\mathcal{B}}\) with \(\mathcal{N} = \mathcal{N}_{Q, I}^{\mathcal{B}} \ge 0\) (no Laplacian absorption), then for every block \(B \in \mathcal{B}\) and every \(x \in V\), \(\|(\overline{Q}_B)_{x:}\|_2^2 = 1\), so every \(\overline{Q}_B\) is a deterministic permutation matrix \(P_{f_B}\) with \(w_{f_B(x)} = w_x\) and \(\operatorname{Sym}(R^{(Q)}) = 0\). In particular, for a Markov chain \(Q_t = P^t\), every block must be a singleton (\(|B| = 1\)) and \(P\) must be a deterministic permutation!
3. *(Stationarity & edge-ratio law under Laplacian absorption, and genuine fractional PSD equality)* If \(q \ge 3\) and \(\mathcal{P} = \mathcal{P}_{Q, D}^{\mathcal{B}} + \mathcal{P}^{\mathrm{Lap}}\), then \(\mathcal{N}^{\mathrm{MGF}} = 0\) identically, every block satisfies the weighted stationarity equation
   \[
     \overline{Q}_B^\top w = D_B^{-1} w \qquad (\text{exact Markov stationarity } \overline{Q}_B^\top w = w \text{ when } D_B = I), \tag{3.4}
   \]
   and every active Laplacian edge \(\{u, v\} \in E_-\) (\(u < v\)) satisfies \(w_u = \alpha_{uv} w_v\). Moreover, **genuinely fractional** stationary Markov kernels *do* achieve positive equality under DNN `Certificate MGF` (\(\mathcal{K}_P = \mathcal{P} + 0\), \(\mathcal{P} \succeq 0\)): explicitly, on \(I(7, 2)\) at \(q = 3\) with \(P_\theta = \theta C + (1 - \theta) C^2\) (\(\theta = \frac{1}{10}\)), \(P_\theta^\top w = w = \frac{1}{7}\mathbf{1}\) and \(\mathcal{K}_{P_{1/10}} \succeq 0\) admits an exact rational rank-\(6\) \(LDL^\top\) factorization on its leading \(6 \times 6\) block with \(\ker(\mathcal{K}_{P_{1/10}}) = \operatorname{span}(\mathbf{1})\).

**Proof.**
*(1)* Plugging \(M_D w = \mathbf{1}\) into `(MGF-2)` gives \(0 = w^\top \mathcal{P} w + w^\top \mathcal{N} w\); since \(w > 0\), \(\mathcal{P} \succeq 0\), and \(\mathcal{N} \ge 0\), we obtain \(\mathcal{N} = 0\) and \(\mathcal{P} w = 0\), whence \(\mathcal{K}_Q w = 0\) and \((qJ - M_D^\top S_Q^\top)w = 2\mathcal{K}_Q w - (qJ - S_Q M_D)w = 0\), giving \(M_D^\top(\frac{1}{q} S_Q^\top w) = \mathbf{1}\).

*(2)* From \(\mathcal{N}_{Q, I}^{\mathcal{B}} = 0\) and (3.2), \(\|(\overline{Q}_B)_{x:}\|_2^2 = 1\) for all \(B \in \mathcal{B}, x \in V\), forcing every row of \(\overline{Q}_B\) to be a single basis vector \(e_{f_B(x)}^\top\) (which for \(Q_t = P^t\) rules out \(|B| \ge 2\) since \(f(x) \ne f^2(x)\) by `QFree(q)`). From \(\mathcal{P}_{Q, I}^{\mathcal{B}} w = 0\), \(w_v = \sum_{y : f_B(y) = v} w_y\) for all \(v \in V\); since \(w > 0\), no fiber is empty, forcing \(f_B\) to be a permutation with \(w_{f_B(x)} = w_x\), whence \(\overline{Q}_B \overline{Q}_B^\top = I\) and (3.3) forces \(\operatorname{Sym}(R^{(Q)}) = 0\).

*(3)* Since \(\mathcal{P}_{Q, D}^{\mathcal{B}} \succeq 0\) and \(\mathcal{P}^{\mathrm{Lap}} \succeq 0\), \(\mathcal{P} w = 0\) implies both \(w^\top \mathcal{P}_{Q, D}^{\mathcal{B}} w = 0\) (so every square \(w_v - d_B(v)\sum_y (\overline{Q}_B)_{yv} w_y = 0\), proving (3.4)) and \(w^\top \mathcal{P}^{\mathrm{Lap}} w = 0\) (so \(\alpha_{uv}^{-1/2} w_u = \alpha_{uv}^{1/2} w_v \iff w_u = \alpha_{uv} w_v\) for every \(\{u, v\} \in E_-\)). On \(I(7, 2)\) at \(q = 3\), \(P = \frac{1}{10} C + \frac{9}{10} C^2\) is circulant doubly stochastic (\(P^\top \mathbf{1} = \mathbf{1}\)), so \(\mathcal{K}_P\) is symmetric circulant with \(\mathcal{K}_P \mathbf{1} = 0\); its leading \(6 \times 6\) principal submatrix has six strictly positive rational \(LDL^\top\) pivots (verified exactly in `Suite 3` of `verify_neon2.py`), certifying \(\mathcal{K}_P \succeq 0\) with \(\ker(\mathcal{K}_P) = \operatorname{span}(\mathbf{1})\). \(\square\)

---

### 3.3. Strict All-\(q\) Separation Beyond Deterministic `Certificate GF`

We now construct an explicit infinite family \(F_{\mathrm{MGF}}(q)\) (\(q \ge 2\)) of linear order \(O(q)\) proving that `Certificate MGF` strictly transcends **every** deterministic selector in `Carbon #7`'s `Certificate GF`—not merely `(GF-Crit)`, but even full copositivity of \(\mathcal{K}_f\)!

*(Scope note at \(q = 2\).)* At \(q = 2\), the sum \(\sum_{t=1}^{q-2}\) is empty, so \(S_f = S_Q = 2I\) and \(\mathcal{K}_f = \mathcal{K}_Q = 2(J - I - A - A^\top) \ge 0\) is independent of \(f\) or \(Q\) and passes universally on every `QFree(2)` digraph (just as `DATG #98 Cert B` passes universally at \(q = 2\)). Thus strict separation against `Certificate GF` and `Cert B` is mathematically meaningful precisely for all \(q \ge 3\); our family \(F_{\mathrm{MGF}}(q)\) is defined uniformly for all \(q \ge 2\), separates `Certificate MGF` from the uniform dual and `Cert A` at every \(q \ge 2\), and additionally separates `Certificate MGF` from `Cert B`, `DATG #108` Thm 2 / §4.2, and **all** deterministic `Certificate GF` at every \(q \ge 3\).

### Theorem 3.3 (Strict All-\(q\) Separation on Strong Prime Irregular Nonnormal `QFree(q + 2)` Digraphs \(F_{\mathrm{MGF}}(q)\))
*For every integer \(q \ge 2\), set \(w := 4\), \(K := 5w = 20\),*
\[
  M = M(q) := \begin{cases}
    20 & (q = 2), \\[4pt]
    5 \cdot \max\!\left(\left\lceil \frac{4q + 9}{5} \right\rceil,\ \left\lceil \frac{256\, q^2}{57 (q - 2)^2} \right\rceil\right) & (q \ge 3),
  \end{cases}
  \qquad
  m_C := \max\!\left(K + 2,\ \left\lfloor \frac{M + q K}{q - 1} \right\rfloor + 2\right).
\]
*Form the digraph \(F_{\mathrm{MGF}}(q)\) of order \(n = 1 + M + q K + m_C\) on disjoint vertex layers \(\{x\} \sqcup A \sqcup S_0 \sqcup \dots \sqcup S_{q-1} \sqcup C\), where \(A = \{a_0, \dots, a_{M-1}\}\), \(S_j = \{s_{j, c, b} : c \in \mathbb{Z}_5,\ b \in \{0, 1, 2, 3\}\}\) (identifying \(S_{q-1} = \{u_0, \dots, u_{K-1}\}\)), and \(C = \{c_0, \dots, c_{m_C - 1}\}\), with arcs:*
- *Hub to circulant ring: \(x \to a_r\) for all \(0 \le r < M\);*
- *Internal ring \(D[A] \cong I(M, 4)\): \(a_r \to a_{r+1}, a_{r+2}, a_{r+3}, a_{r+4} \pmod M\);*
- *Color-partitioned multi-rail exit: \(a_r \to s_{0, r \bmod 5, b}\) for all \(0 \le r < M\) and \(0 \le b < w\);*
- *Parallel rail spine: \(s_{j, c, b} \to s_{j+1, c, b}\) for all \(0 \le j \le q - 2\), \(c \in \mathbb{Z}_5\), \(0 \le b < w\);*
- *Pre-fan subset distinguishers: pick \(m_C\) distinct nonempty subsets \(U_0, \dots, U_{m_C - 1} \subseteq \{0, \dots, K - 1\}\) with \(U_r = \{r\}\) for \(0 \le r < K\) and \(|U_i| = 2\) for \(K \le i < m_C\) (valid since \(m_C \le 134 < 210 = K + \binom{K}{2}\) for all \(q \ge 2\)), put \(u_r \to c_i \iff r \in U_i\), and put \(c_i \to x\) for all \(0 \le i < m_C\).*

*Then for **every** integer \(q \ge 2\):*
1. *\(F_{\mathrm{MGF}}(q)\) is **strongly connected, prime, two-sided irregular, nonnormal**, and has directed girth \(\ge q + 3\) (hence **`QFree(q + 2)`** and **`QFree(q)`**), with order \(n = O(q)\) (\(M = 5(q + 3)\) for all \(q \ge 7\)).*
2. *The **uniform dual fails strictly** at column \(x\): \(1 + q d^-(x) > n\).*
3. *`DATG #98` **Certificate A** fails strictly: \(m_C \ge 22\) vertices share \(O_{c_i} = \{x\}\), so \(\operatorname{per}(A) = 0\).*
4. *For all \(q \ge 3\), `DATG #98` **Certificate B** fails strictly (\(V_{q+2} = A^\top\) by girth \(\ge q + 3\)), and **`DATG #108` Theorem 2 / §4.2** (shortcut-free cores + outdegree-1 insertions) does not apply (\(D[A] \cong I(M, 4)\) has dense transitive triangles with \(\delta^+(A) = 8\)).*
5. *For **every** \(q \ge 3\) and **every** deterministic selector \(f : V \to V\) with \(f(v) \in O_v\), **`Carbon #7`'s `Certificate GF` fails even copositivity**: writing \(f(x) = a_r \in A\), the exact integer vector \(w := 2 e_x + \sum_{j=1}^4 e_{a_{r+j}} \in \mathbb{Z}_{\ge 0}^V\) satisfies*
   \[
     w^\top \mathcal{K}_f w \;\le\; -16 < 0. \tag{3.5}
   \]
6. ***Our upgraded `Certificate MGF` passes constructively** for every \(q \ge 2\) via the explicit rational Markov kernel \(P(x, a_r) = \frac{1}{M}\), \(P(a_r, s_{0, r \bmod 5, b}) = \frac{1}{4}\), \(P(s_{j, c, b}, s_{j+1, c, b}) = 1\), \(P(u_r, c_r) = 1\), \(P(c_i, x) = 1\), unweighted Fiber-SOS \(\mathcal{P}_P^{\mathrm{ind}}\), and exact rational asymmetric Laplacian absorption \(\mathcal{P}^{\mathrm{Lap}}\) on the \(M\) pairs \((x, a_s)\) with weight \(\alpha = \frac{2q}{\delta_x}\).*

**Proof.**
*(1)* Every cycle either stays inside \(D[A] \cong I(M, 4)\) (advancing \(\le 4\) per step, hence length \(\ge \lceil M / 4 \rceil \ge q + 3\) since \(M \ge 4q + 9\) for \(q \ge 3\) and \(M = 20 \ge 4 \cdot 4 + 4\) at \(q = 2\)), or traverses the \(q + 3\) layers \(x \to A \to S_0 \to \dots \to S_{q-1} \to C \to x\) (length \(\ge q + 3\)). Every vertex reaches \(C \to x\) and is reached from \(x\), proving strong connectivity. At \(c_K\), \(d^+(c_K) = 1 \ne 2 = d^-(c_K)\), while \(d^+(x) = M \ge 20\), giving two-sided irregularity and nonnormality. For primality, let \(U \subseteq V\) be a module with \(|U| \ge 2\):
- If \(U \cap C \ne \varnothing\): since distinct \(c_i, c_j \in C\) have distinct \(U_i \ne U_j \subseteq S_{q-1}\), we cannot have \(U \subseteq C\). Pick \(c_i \in U\) and \(v \in U \setminus C\). Since \(O_{c_i} = \{x\}\) and no vertex outside \(C\) sends to \(x\), \(x \in U\). Then every \(c_j \notin U\) sends to \(x \in U\) and misses \(c_i \in U\), forcing \(C \subseteq U\); every \(a_r \notin U\) receives from \(x \in U\) and misses \(c_i \in U\), forcing \(A \subseteq U\); every \(s_{0, c, b} \notin U\) receives from \(a_c \in U\) and misses \(x \in U\), forcing \(S_0 \subseteq U\), and inductively \(S_1, \dots, S_{q-1} \subseteq U\), so \(U = V\).
- If \(U \cap C = \varnothing\): then \(x \notin U\) (else any \(c_0 \in C\) sends to \(x \in U\) and misses \(v \in U \setminus \{x\}\)). Next \(U \cap S_{q-1} = \varnothing\) (any \(u_r \in U\) is distinguished from all other vertices by \(c_r \notin U\), whose sole predecessor is \(u_r\)), and by backward induction \(U \cap S_j = \varnothing\) for \(j = q - 2, \dots, 0\) (each \(s_{j+1, c, b} \notin U\) has sole predecessor \(s_{j, c, b}\)). Thus \(U \subseteq A\). Pick distinct \(a_r, a_{r'} \in U\): if \(r \not\equiv r' \pmod 5\), \(s_{0, r \bmod 5, 0} \notin U\) distinguishes them; thus all vertices of \(U\) share one color \(c \pmod 5\), so \(a_{r+1} \notin U\) (color \(c + 1\)), yet \(|r' - r| \ge 5\) forces \(a_{r+1} \in O_A(a_r) \setminus O_A(a_{r'})\), distinguishing \(a_r\) from \(a_{r'}\), contradiction. Hence \(F_{\mathrm{MGF}}(q)\) is prime.

*(2)–(4)* By definition of \(m_C\), \((q - 1)m_C > M + q K \iff 1 + q m_C > 1 + M + q K + m_C = n\), breaking the uniform dual at \(x\). `Cert A` fails since \(m_C \ge 22\) vertices share \(O_{c_i} = \{x\}\). For \(q \ge 3\), girth \(\ge q + 3\) forces `DATG #98`'s \(V_{q+2} = A^\top\), making `Cert B` strictly negative on some column for every \(\nu \in \Delta(V)\).

*(5)* Fix \(q \ge 3\) and ANY deterministic selector \(f(v) \in O_v\). Since \(O_x = A\), \(f(x) = a_r\) for some \(r \in \mathbb{Z}_M\). Set \(y_j := a_{r+j \bmod M}\) (\(j = 1, 2, 3, 4\)) and \(w := 2 e_x + \sum_{j=1}^4 e_{y_j} \ge 0\). For each \(j \in \{1, 2, 3, 4\}\), we have \(y_j \in O_x \cap O_{a_r} = O_x \cap O_{f(x)}\), so \(m_f(x, y_j) \ge 2 \implies R_{x, y_j}^{(f)} \le -1\), while \(x \in I_{y_j} \implies R_{y_j, x}^{(f)} = 0\), giving \(2(\mathcal{K}_f)_{x, y_j} \le q(-1) = -q\). For each \(1 \le i < j \le 4\), \(1 \le j - i \le 3 \le 4 \implies y_i \to y_j\), so \(R_{y_i, y_j}^{(f)} \le 0\) and \(R_{y_j, y_i}^{(f)} = 0\), giving \(2(\mathcal{K}_f)_{y_i, y_j} \le 0\). Since \((\mathcal{K}_f)_{uu} = q - 2\) for every \(u \in V\),
\[
  w^\top \mathcal{K}_f w \;\le\; \big(2^2 + 4 \cdot 1^2\big)(q - 2) + \sum_{j=1}^4 2 \cdot 1 \cdot (-q) = 8(q - 2) - 8q = -16 < 0.
\]

*(6)* At \(q = 2\), \(\mathcal{K}_P = 2(J - I - A - A^\top) \ge 0\) trivially. Fix \(q \ge 3\) and the stated Markov kernel \(P\). Every \(P\)-step advances the layer index cyclically by \(+1 \pmod{q + 3}\) through the \(q + 3\) layers \((x, A, S_0, \dots, S_{q-1}, C)\). Hence for every \(t \in \{1, \dots, q - 2\}\):
- Two vertices in **different** layers never collide under \(P^t\), so \((P^t (P^t)^\top)_{uv} = 0\).
- For \(x\) and \(a_s \in A\): \(m_P(x, a_s) = 1 + \frac{4}{M}\) (from \(t = 0\): \(x \to a_s\), and \(t = 1\): \(P(x, \cdot)\) uniform on \(A\) where \(a_s\) has \(4\) predecessors; for \(t \ge 2\), \(P^t(x, \cdot)\) lies on \(S_{t-2}\), hitting \(S_{t-1}\)), and \(R_{a_s, x}^{(P)} = 0\), giving \((\mathcal{N}_P^{\mathrm{ind}})_{x, a_s} = -\frac{2q}{M}\).
- For any other pair \((y_1, a_s)\) with \(y_1 \notin \{x\} \cup A\) (in layer \(C\) or \(S_j\)): at most one pair of steps \((k, k+1)\) visits \((x, A)\), so \(m_P(y_1, a_s) \le 1 + \frac{4}{M} \implies R_{y_1, a_s}^{(P)} \ge -\frac{4}{M}\), while \(a_s \not\to y_1\), \(y_1 \not\to a_s\), and \(P^t(a_s, \cdot)\) hits \(y_1\) at most once with probability \(\frac{1}{4}\) (when \(y_1 \in S_{t+1}\) matches color \(s \bmod 5\)), giving \(R_{a_s, y_1}^{(P)} \ge 1 - \frac{1}{4} = \frac{3}{4}\). Thus \(R_{y_1, a_s}^{(P)} + R_{a_s, y_1}^{(P)} \ge \frac{3}{4} - \frac{4}{M} > 0\) (and zero fiber collision!).
- For \((a_r, a_s) \in A^2\) (\(r \ne s\)): if \(a_r \to a_s\) or \(a_s \to a_r\), then \(r \not\equiv s \pmod 5\), so \(P^t(a_r, \cdot)\) and \(P^t(a_s, \cdot)\) travel along **disjoint** color rails for all \(1 \le t \le q - 2\), giving zero fiber collision and \(R_{a_r, a_s}^{(P)} = R_{a_s, a_r}^{(P)} = 0\) (note \(m_P(a_r, a_s) = 1\) from \(t = 0\) alone since \(t \ge 1\) lives on \(S_{t-1}\)). If \(a_r\) and \(a_s\) are non-adjacent, \(m_P(a_r, a_s) = m_P(a_s, a_r) = 0 \implies R + R^\top = 2\), while fiber collision is at most \(\frac{q - 2}{8} < q\).
- For any pair \((y_1, y_2)\) inside the same layer \(C\) or \(S_j\): \(R + R^\top = 2\) (giving \(+q\)), while fiber collision is at most \(\frac{1}{2}(1 + \frac{1}{M} + \frac{q - 4}{20}) < q\).
- For all remaining cross-layer pairs: zero fiber collision and \(m_P(y_1, y_2) \le 1\), so \(R^{(P)} \ge 0\).

Thus \(E_- = \big\{\{x, a_s\} : 0 \le s < M\big\}\) with exact uniform magnitude \(c = \frac{2q}{M}\). Compute the diagonal slacks (3.2):
\[
  \delta_x = \frac{1}{2}\!\left(1 - \frac{1}{M}\right) + \frac{q - 3}{2}\!\left(1 - \frac{1}{20}\right) > \frac{19}{40}(q - 2) \quad (\text{since } M \ge 55 > 40),
  \qquad
  \delta_{a_s} = \frac{q - 2}{2}\!\left(1 - \frac{1}{4}\right) = \frac{3}{8}(q - 2).
\]
Choosing \(\alpha := \frac{2q}{\delta_x} > 0\), the total Laplacian diagonal cost at \(x\) is \(M \cdot \frac{2q/M}{\alpha} = \delta_x\), and at each \(a_s \in A\) is
\[
  \frac{2q}{M} \cdot \alpha = \frac{4 q^2}{M \, \delta_x} < \frac{4 q^2}{\frac{1280 q^2}{57(q - 2)^2} \cdot \frac{19}{40}(q - 2)} = \frac{3}{8}(q - 2) = \delta_{a_s},
\]
verifying `(MGF-Lap)` strictly for every \(q \ge 3\). \(\square\)

| Test / Certificate on \(F_{\mathrm{MGF}}(q)\) | \(q = 2\) (\(n = 123\)) | All \(q \ge 3\) (\(n = O(q)\)) | Mechanism |
|---|---|---|---|
| **Uniform dual** \(1 + q\Delta^- \le n\) | **Fails** | **Fails** | Fan \(C \to x\) forces \(1 + q m_C > n\) |
| **`DATG #98` Cert A** (permutation transport) | **Fails** (\(\operatorname{per} = 0\)) | **Fails** (\(\operatorname{per} = 0\)) | \(m_C \ge 22\) vertices share \(O_{c_i} = \{x\}\) |
| **`DATG #98` Cert B** (\(V_{q+2}\) compensation) | Passes (universal) | **Fails** (\(V_{q+2} = A^\top\)) | Girth \(\ge q + 3 > q + 2\) |
| **`DATG #108` Thm 2 / §4.2** (shortcut-free + ins.) | N/A | **Inapplicable** | \(D[A] \cong I(M, 4)\) has dense transitive triangles, \(\delta^+(A) = 8\) |
| **`Carbon #7` `Certificate GF`** (ALL det. \(f\), even COP!) | Passes (universal) | **Fails strictly** | \(\forall f\), \(w^\top \mathcal{K}_f w \le -16 < 0\) on \(2e_x + \sum_{j=1}^4 e_{a_{r+j}}\) |
| **Upgraded `Certificate MGF`** (Theorem 3.1) | **Passes** | **Passes constructively** | Markov \(P\) + Fiber-SOS + exact asymmetric Laplacian \(\mathcal{P}^{\mathrm{Lap}}\) |

---

### 3.4. Pure Multi-Step Block-Coupled Separation at a Fixed Deterministic Selector

Even **without** any Markov randomization (\(Q_t = P_f^t\) deterministic!), multi-step block coupling \(\mathcal{B} = \{\{1, \dots, q - 2\}\}\) strictly separates from single-step independent Fiber-SOS on prime nonnormal digraphs.

### Theorem 3.4 (Pure Deterministic Multi-Step Block-Coupled Fiber-SOS Separation)
*For every \(q \ge 5\) and every \(n \ge q + 3\), consider the strong prime nonnormal `QFree(q)` digraph \(C_n^+ := C_n + \{0 \to 2\}\) (arcs \(i \to i + 1 \pmod n\) plus \(0 \to 2\)) equipped with the canonical unique-sink deterministic selector \(f(0) = 2\) and \(f(i) = i + 1 \pmod n\) for \(i \ne 0\). Then:*
1. ***Independent-step Fiber-SOS fails strictly** (even with arbitrary Laplacian absorption): \(\mathcal{N}_{f, I}^{\mathrm{ind}}\) has identically zero diagonal and \((\mathcal{N}_{f, I}^{\mathrm{ind}})_{0, 1} = -\frac{q - 2}{2} < 0\).*
2. ***Full multi-step block-coupled Fiber-SOS (\(\mathcal{B} = \{\{1, \dots, q - 2\}\}\), \(D_B = I\)) + Laplacian absorption passes constructively** for all \(q \ge 5\) and all \(n \ge 2q - 1\) (and at the minimal girth order \(n = q + 3\) as verified through \(q \le 9\)), using equal-weight Laplacian \(\alpha \equiv 1\) for all \(q \ge 6\) and the single asymmetric weight \(\alpha_{0, n-1} = 2\) (all other \(\alpha = 1\)) at \(q = 5\).*

**Proof.**
*(1)* Since \(f\) is deterministic, \(\|(P_f^t)_{u:}\|_2^2 = 1\), so \((\mathcal{N}_{f, I}^{\mathrm{ind}})_{uu} = 0\) for all \(u \in V\). Since \(0 \to 1\), \(m_f(0, 1) = 1 \implies R_{0, 1}^{(f)} = 0\), and \(0 \in I_1 \implies R_{1, 0}^{(f)} = 0\), while \(f^t(0) = f^t(1) = t + 1 \pmod n\) for every \(1 \le t \le q - 2\), giving \((\mathcal{N}_{f, I}^{\mathrm{ind}})_{0, 1} = -\frac{q - 2}{2} < 0\).

*(2)* Let \(k := q - 2 \ge 3\) and \(\overline{Q} := \frac{1}{k}\sum_{t=1}^k P_f^t\). By `QFree(q)`, every vertex \(u\) visits \(k\) distinct vertices in steps \(1, \dots, k\), so \(\|\overline{Q}_{u:}\|_2^2 = \frac{1}{k}\) and every vertex gains exact diagonal surplus
\[
  \delta_u := \big(\mathcal{N}_{f, I}^{\mathrm{coup}}\big)_{uu} = \frac{k}{2}\!\left(1 - \frac{1}{k}\right) = \frac{q - 3}{2}.
\]
Assume \(n \ge 2q - 1\) (the shorter case \(n = q + 3\) is verified directly in `Suite 4B`). Because \(n \ge 2q - 1\), no non-adjacent pair \((u, v)\) can reach each other in both directions within \(q - 1\) steps; thus every non-adjacent pair \((u, v)\) has \(R_{u, v}^{(f)} + R_{v, u}^{(f)} \ge 1\), giving \(\frac{q}{2}(R_{u, v}^{(f)} + R_{v, u}^{(f)}) \ge \frac{q}{2} > \frac{1}{2} \ge \frac{k}{2}(\overline{Q}\overline{Q}^\top)_{u, v}\)! Hence the **only** negative off-diagonal entries of \(\mathcal{N}_{f, I}^{\mathrm{coup}}\) occur on pairs with \(R_{u, v}^{(f)} + R_{v, u}^{(f)} = 0\), which are precisely the \(n + 1\) arcs of \(C_n^+\):
- \((0, 1)\): exact shared orbit of size \(k\), so \(c_{0, 1} = \frac{k}{2} \cdot \frac{k}{k^2} = \frac{1}{2}\);
- \((u, f(u))\) for each \(u \in V\) (namely \((0, 2)\), \((1, 2)\), \((2, 3), \dots, (n - 1, 0)\)): orbit overlap \(k - 1 = q - 3\), so \(c_{u, f(u)} = \frac{q - 3}{2(q - 2)}\).

Now check `(MGF-Lap)` at every vertex \(u \in V\):
- For \(u \notin \{0, 1, 2, n - 1\}\): \(u\) lies in two negative edges \((u - 1, u)\) and \((u, u + 1)\), total equal-weight cost \(\frac{q - 3}{q - 2} < 1 \le \frac{q - 3}{2} = \delta_u\) (for all \(q \ge 5\)).
- At \(u = 2\): three incident negative edges \((0, 2), (1, 2), (2, 3)\), total equal-weight cost \(\frac{3(q - 3)}{2(q - 2)} \le \frac{q - 3}{2} \iff q \ge 5\)!
- At \(u = 1\): two incident negative edges \((0, 1)\) and \((1, 2)\), total equal-weight cost \(\frac{1}{2} + \frac{q - 3}{2(q - 2)} = \frac{2q - 5}{2(q - 2)} \le \frac{q - 3}{2} \iff q^2 - 7q + 11 \ge 0 \iff q \ge 5\)!
- At \(u = 0\): three incident negative edges \((0, 1), (0, 2), (n - 1, 0)\), total equal-weight cost \(\frac{1}{2} + \frac{q - 3}{q - 2} = \frac{3q - 8}{2(q - 2)}\):
  - For all \(q \ge 6\): \(\frac{3q - 8}{2(q - 2)} \le \frac{q - 3}{2} \iff q^2 - 8q + 14 \ge 0\), true for all \(q \ge 6\)!
  - At \(q = 5\) (\(\delta_u = 1\), \(c_{0, 1} = \frac{1}{2}\), \(c_{0, 2} = c_{0, n-1} = \frac{1}{3}\)): set \(\alpha_{0, n-1} = 2\) (all other \(\alpha = 1\)). Then vertex \(0\) pays \(\frac{1}{2} + \frac{1}{3} + \frac{1/3}{2} = 1 = \delta_0\), and vertex \(n - 1\) pays \(\frac{1}{3} + 2 \cdot \frac{1}{3} = 1 = \delta_{n-1}\)! \(\square\)

---

## 4. Exact Sharp Obstructions and Extremal Phase Diagram

We now pinpoint every exact threshold of the positive-excess directed Freiman–Plünnecke theory via three explicit infinite `QFree(q)` families.

### Theorem 4.1 (Three Exact Sharp Threshold Families for Non-Disjoint Shells)
1. *(Unit-excess and small-excess collision family \(X(q, d, t)\), plus sharp \(2t\) tube-loss blow-up \(X(q, d_0, 1)[E_t]\))*
   For every \(q \ge 3\), \(d \ge 2\), and \(1 \le t \le d - 1\), put \(m := q(d + t) - t\) and
   \[
     X(q, d, t) := \operatorname{Cay}\big(\mathbb{Z}_m,\ \{1, 2, \dots, d - 1,\ d + t\}\big).
   \]
   Then \(X(q, d, t)\) is strongly connected, vertex-transitive, \(d\)-regular, `QFree(q)`, has acyclic first layers \(D[O_x]\) with **unique** sink \(f(x) = x + (d + t)\) whenever \(t \le d - 2\), has **exact 2-step excess \(|H_2(x)| = 2d + t\)**, and realizes a shell collision at gap **\(r_{\min} = q - 1\)** with \(O_0 \cap O_{f^{q-1}(0)} = \{t\} \ne \varnothing\). In particular, **all-\(q\)-shell disjointness breaks immediately at unit excess \(t = 1\) for every \(q \ge 3, d \ge 2\)**. Moreover, for every \(q \ge 3, d_0 \ge 2, t \ge 1\), the blow-up \(X(q, d_0, 1)[E_t]\) has degree \(d = d_0 t\), exact excess \(|H_2(x)| = 2d + t\), tube size \(|U_{q-1}(0)| = q d - t\), and **exact minimum internal tube outdegree \(\delta^+(D[U_{q-1}(0)]) = d - 2t\)**, proving the \(2t\) degree-loss constant in Theorem 1.1(1) is **exact and unimprovable**.
2. *(Exact half-degree floor-collapse family \(B(q, t)\))*
   For every \(q \ge 3\) and \(t \ge 1\), put \(d := 2t\) and
   \[
     B(q, t) := \operatorname{Cay}\big(\mathbb{Z}_{3q - 1},\ \{1, 3\}\big)[E_t].
   \]
   Then \(B(q, t)\) is strong, \(d\)-regular, `QFree(q)`, has independent (hence acyclic) first layers, has **exact half-degree excess \(|H_2(x)| = 5t = 2d + t\) (\(t = \frac{1}{2} d\))**, and under the valid sink selector \(f(i, a) = (i + 1, a)\) realizes a **gap-\(2\) shell collision \(r_{\min} = 2\)** (\(O_{(0, 0)} \cap O_{f^2(0, 0)} = L_3\)) with **exact zero internal tube outdegree \(\delta^+(D[U_2]) = 0 = d - 2t\)**. Thus \(t = \frac{1}{2} d\) is the exact threshold at which the absorbing-tube degree floor vanishes and \(r_{\min}\) collapses to \(2\).
3. *(Arbitrary intermediate-gap wraparound family \(W(q, d, s)\))*
   For every \(q \ge 4\), \(d \ge 2\), and \(2 \le s \le \lfloor (q + 1)/2 \rfloor\), set \(L := s(d - 1) + 2\), \(m := (q - s + 1) L - 1\), and
   \[
     W(q, d, s) := \operatorname{Cay}\big(\mathbb{Z}_m,\ \{1, 2, \dots, d - 1,\ L\}\big).
   \]
   Then \(W(q, d, s)\) is strong, vertex-transitive, \(d\)-regular, `QFree(q)`, has acyclic first layers with sink \(f(x) = x + L\), has exact 2-step excess \(t = d - 1\) (\(|H_2(x)| = 3d - 1\)), and realizes the prescribed collision gap **\(r_{\min} = q - s\)** (spanning every integer \(r_{\min} \in [\lceil q/2 \rceil, q - 2]\), with \(O_0 \cap O_{f^{q-s}(0)} = \{1\}\)).

**Proof.**
*(1)* In \(X(q, d, t)\), every sum of \(1 \le j \le q - 1\) steps from \(S = \{1, \dots, d - 1, d + t\}\) lies in \([j, (q - 1)(d + t)] = [j, m - d]\), avoiding \(0 \pmod m\). For \(j = q\): using \(q\) copies of \(d + t\) gives \(q(d + t) = m + t \equiv t \not\equiv 0 \pmod m\) (since \(1 \le t < m\)); using at least one step \(\le d - 1\) gives a sum in \([q, (q - 1)(d + t) + (d - 1)] = [q, m - 1]\), avoiding \(0 \pmod m\). Hence \(X(q, d, t)\) is `QFree(q)`. Inside \(O_0 = S\), every arc strictly increases the residue in \(\{1, \dots, d + t\}\) (since \(2(d + t) < m\) for \(q \ge 3\)), so \(D[O_0]\) is acyclic with sink \(d + t\) (unique when \(t \le d - 2\) because \((d - 1) + (t + 1) = d + t\) and \(t + 1 \le d - 1\)). Directly \(O_0 \cup O_{d+t} = \{1, \dots, d-1, d+t\} \sqcup \{d+t+1, \dots, 2d+t-1, 2d+2t\}\) and \(O(\{1, \dots, d-1\}) \setminus (O_0 \sqcup O_{d+t}) = \{d, \dots, d + t - 1\}\) (size \(t\)), so \(|H_2(0)| = 2d + t\). For \(1 \le r \le q - 2\), \(O_{r(d+t)} \subseteq [r(d+t) + 1, (r + 1)(d + t)] \subseteq [d + t + 1, m - d]\), disjoint from \(O_0\); at \(r = q - 1\), \((q - 1)(d + t) = m - d\), so \(O_{m-d} = \{m - d + 1, \dots, m - 1, t\}\), intersecting \(O_0\) in \(\{t\}\). In the blow-up \(X(q, d_0, 1)[E_t]\), every vertex in the cell of \(m_0 - 1\) (which lies in \(O_{f^{q-1}(0)}\)) has out-neighborhood covering the two omitted cells of \(0\) and \(d_0\) outside \(U_{q-1}(0)\), leaving exact internal outdegree \(d - 2t\).

*(2)* In \(\operatorname{Cay}(\mathbb{Z}_{3q-1}, \{1, 3\})\) (\(q \ge 3\)), which is \(X(q, 2, 1)\), `QFree(q)` holds by part (1), \(O_0 = \{1, 3\}\) is independent, and \(H_2(0) = \{1, 2, 3, 4, 6\}\) has size \(5\). Blowing up by \(E_t\) preserves `QFree(q)` by projection, gives \(d = 2t\) and \(|H_2| = 5t = 2d + t\), and under \(f(i, a) = (i + 1, a)\) yields \(O_{(0, 0)} = L_1 \cup L_3\), \(O_{(1, 0)} = L_2 \cup L_4\), \(O_{(2, 0)} = L_3 \cup L_5\), so \(O_{(0, 0)} \cap O_{f^2(0, 0)} = L_3\) (\(r_{\min} = 2\)), while every vertex in \(L_5 \subset U_2\) sends solely to \(L_6 \cup L_8\) (outside \(U_2 = L_1 \cup \dots \cup L_5\) since \(3q - 1 \ge 8\)), attaining internal outdegree \(0 = d - 2t\).

*(3)* In \(W(q, d, s)\) (\(2 \le s \le \lfloor (q + 1)/2 \rfloor\), \(L = s(d - 1) + 2\), \(m = (q - s + 1)L - 1\)), check all \(j\)-step sums (\(1 \le j \le q\)) from \(S = \{1, \dots, d - 1, L\}\): first note \(q L < 2 m\) because \(2m - q L = (q - 2s + 2)L - 2 \ge 1 \cdot L - 2 = s(d - 1) \ge 2 > 0\), so the only multiple of \(m\) that any \(j\)-step sum could equal is \(m\) itself! Using \(k\) copies of \(L\) and \(j - k\) elements of \(\{1, \dots, d - 1\}\):
- If \(k \ge q - s + 1\): sum \(\ge (q - s + 1) L = m + 1 > m\) (and \(\le q L < 2m\)), avoiding \(m\).
- If \(k \le q - s\): writing \(p := q - s - k \ge 0\), we have \(j - k \le q - k = s + p\), so the sum is at most \((q - s - p)L + (s + p)(d - 1) = (q - s)L + s(d - 1) - p\big(L - (d - 1)\big) \le (q - s)L + (L - 2) = m - 1 < m\) (since \(L = s(d - 1) + 2 > d - 1\)), avoiding \(m\).

Thus \(W(q, d, s)\) is `QFree(q)`. Since \(L = s(d - 1) + 2 \ge 2d\), \(D[O_0]\) is acyclic with sink \(L\), and \(H_2(0) = \{1, \dots, 2d - 2\} \sqcup \{L, \dots, L + d - 1\} \sqcup \{2L\}\) has exact size \(3d - 1 = 2d + (d - 1)\). For \(1 \le r \le q - s - 1\), \(O_{r L} \subseteq [r L + 1, (r + 1) L] \subseteq [L + 1, m - L + 1]\), disjoint from \(O_0\); at \(r = q - s\), \((q - s) L = m - L + 1\), so \((q - s) L + L \equiv 1 \pmod m \in O_0\), giving \(O_0 \cap O_{f^{q-s}(0)} = \{1\}\) and \(r_{\min} = q - s\). \(\square\)

### Exact Phase Diagram of Positive-Excess Group-Free Directed Freiman–Plünnecke Theory (Acyclic \(D[O_x]\))

| Excess Regime \(|H_2(x)| \le 2d + t\) | Minimal Collision Gap \(r_{\min}\) | Order Bound \(n \ge qd + 1\) | Sharp Extremal Witness |
|---|---|---|---|
| **\(t = 0\)** (zero excess, or single \(q\)-orbit) | \(r_{\min} \ge q\) (all \(q\) shells disjoint) | **PROVED** (\(\forall q \ge 2, d \ge 1\)) | `Carbon #7 Thm 3.1` & **Thm 1.1(2)**; tight on \(I(qd+1, d)\) |
| **\(t = 1\)** (unit excess) | **Breaks at \(r_{\min} = q - 1\)**; proved \(r_{\min} \ge \lceil q/2 \rceil\) (\(d \ge \lfloor q/2 \rfloor + 3\)) | **PROVED UNCONDITIONALLY** (\(\forall q \ge 2, d \ge 1\)) | **Thm 1.3** + \(X(q, d, 1)\) (unique sink, \(r_{\min} = q - 1\)) |
| **\(1 \le t < (\frac{1}{4} - o_q(1)) d\)** | \(r_{\min} \ge \lceil q/2 \rceil\) | **PROVED** (Thm 1.4(1)–(2)) | \(X(q, d_0, 1)[E_t]\) achieves sharp \(2t\) tube degree loss |
| **\(\frac{1}{4} d \le t < \frac{1}{2} d\)** | Linear lower bound \(r_{\min} \ge \lceil a_q(1 - \frac{2t}{d})q \rceil - 1\) | Open in general; squeezed at \(q = 5, 6\) | **Thm 1.4(1)–(3)** |
| **\(t = \frac{1}{2} d\)** (exact floor collapse) | **Collapses to \(r_{\min} = 2\)** (\(\delta^+(D[U_2]) = 0\)) | Open in general | **Thm 4.1(2)**: \(B(q, t) = \operatorname{Cay}(\mathbb{Z}_{3q-1}, \{1, 3\})[E_t]\) |
| **\(t = d - 1\)** | Every \(r_{\min} \in [\lceil q/2 \rceil, q - 2]\) realized | Squeezed at \(q = 5, 6\) (\(\bar{\tau} \ge 0.211d, 0.549d\)) | **Thm 4.1(3)**: \(W(q, d, s)\) |

---

## 5. Reproducible Exact Verification and Honest Closure Scorecard

Run the standalone zero-float standard-library exact verifier from the repository root in WSL Ubuntu:

```bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/neon2_positive_excess_directed_freiman_and_fiber_sos_allq/verify_neon2.py
```

**Recorded verification metrics.** Exit code **`0`**, **`0` warnings** (`-W error`), **`16.51 s`** elapsed wall-clock time (`16.45 s` user, `0.03 s` sys), **`21,368 KiB`** (~20.9 MB) peak RSS, **`0` `__pycache__`** or `.pyc` files (`-B`), and **`175,057` exact integer/`Fraction` assertion checks** passed. Suite `[0]` parses `verify_neon2.py` with Python's `ast` module and enforces zero `float`/`complex` literals or names, zero `ast.Div` (`/`), and stdlib-only imports.

| Verifier Suite | Verified Scope & Exact Computations | Exact Checks |
|---|---|---:|
| `[0]` AST Policy Audit | Asserts `__debug__`, zero `float`/`complex`, zero `ast.Div` (`/`), stdlib-only imports | `4,090` |
| `[1]` Positive-Excess Freiman & Bounds | Exact \(c_3, c_4\) factorizations; zero-gap unit-excess coverage across ALL \(5 \le q \le 200\); rational Sublinear-Loss thresholds \(a_q\) (\(q \in \{100, 150, 200, 500, 1000\}\)); \(q = 5, 6\) two-ended squeeze; single-orbit localized zero-excess on \(C_{2q+2} + \{0 \to 2\}\) (\(2 \le q \le 7\)) | `543` |
| `[2]` Cyclic Layers & Blow-Up Towers | Sharpness witnesses \(QR_7\) (\(q=2, d=3\)) and \(\operatorname{Cay}(\mathbb{Z}_9, \{1,2,3,5\})\) (\(q=2, d=4\)); towers \(C_m[C_{q+1}]\) (\(2 \le q \le 6\)) and \(C_m[I(2q+1, 2)]\) (\(2 \le q \le 5\)); exhaustive check of all `324` strong `QFree(3)` digraphs on \(n = 5\) vertices | `458` |
| `[3]` `Certificate MGF` & Equality Rigidity | Exact `(MGF-2)` and weighted multi-step block `(MGF-SOS)` identities over non-uniform rational vectors (\(2 \le q \le 6\)); genuine fractional positive equality on \(I(7, 2)\) at \(q = 3\) via exact rational rank-\(6\) \(LDL^\top\) factorization of \(\mathcal{K}_{P_{1/10}}\); uniform fractional Markov + layerwise Laplacian on \(C_{q+1}[E_k]\) (\(3 \le q \le 6, k \in \{2,3,4\}\)) | `7,473` |
| `[4]` Strict All-\(q\) Separations | Full exact verification of \(F_{\mathrm{MGF}}(q)\) (\(2 \le q \le 6\), orders `123..399`): strong, **full exact primality**, girth \(\ge q + 3\), nonnormal, uniform dual & Cert A/B failure, **all \(M\) deterministic `Certificate GF` copositivity failures (\(w^\top \mathcal{K}_f w \le -16\))**, and **full \(n^2\)-entry constructive `Certificate MGF` passage**; plus pure deterministic multi-step coupled separation on \(C_n + \{0 \to 2\}\) (\(5 \le q \le 9\)) | `161,038` |
| `[5]` Sharp Obstruction Families | \(X(q, d, t)\) (\(3 \le q \le 8, 2 \le d \le 6, 1 \le t < d\)); sharp \(2t\) tube-loss blow-ups \(X(q, d_0, 1)[E_t]\) (\(3 \le q \le 6\)); exact collapse family \(B(q, t)\) (\(3 \le q \le 8, 1 \le t \le 4\)); arbitrary-gap family \(W(q, d, s)\) (\(4 \le q \le 9, 2 \le d \le 5, 2 \le s \le \lfloor (q+1)/2 \rfloor\)) | `1,455` |
| **Total** | **All suites 100% exact over `int` and `fractions.Fraction`** | **`175,057`** |

### Honest Closure Scorecard

| Target / Problem | Status for All \(q \ge 2\) | What Closes Here vs. What Remains Open |
|---|---|---|
| **Unit-excess Directed Freiman–Plünnecke (\(|H_2| \le 2d + 1\), acyclic \(D[O_x]\))** | **CLOSED UNCONDITIONALLY (All \(q \ge 2\), All \(d \ge 1\))** | **Theorem 1.3** proves \(|H_j(x)| \ge jd\) (\(\forall 1 \le j \le \lceil q/2 \rceil\)) and \(n \ge qd + 1\) for all \(q \ge 2, d \ge 1\); **Theorem 4.1(1)** proves all-\(q\)-shell disjointness already fails at \(t = 1\) (\(r_{\min} = q - 1\)). |
| **Single-orbit & cycle-average zero-excess CH** | **CLOSED (All \(q \ge 2\), All \(d \ge 1\))** | **Theorem 1.1(2) & Corollary 1.1** prove one \(q\)-orbit of zero excess (or \(|B| \le 1\), or cycle-average excess \(< 1/q\)) forces \(n \ge qd + 1\). |
| **General positive-excess Directed Freiman (\(|H_2| \le 2d + t\))** | **CLOSED IN LINEAR LOW-EXCESS & HIGH-AVERAGE REGIMES; INTERMEDIATE BAND OPEN** | **Theorem 1.4** proves sharp linear lower bounds on \(r_{\min}\) for all \(t < d/2\), \(n \ge qd + 1\) for \(t \le (\frac{1}{4} - O(q^{-1/2}))d\), and two-ended squeezes at \(q = 5\) (\([0.1786d, 0.2110d]\)) and \(q = 6\) (\([0.2188d, 0.5486d]\)); the intermediate band remains open. |
| **Relaxing acyclicity of \(D[O_x]\) at zero excess (\(|H_2| \le 2d\))** | **CLOSED THROUGH \(d \le q + 1\) (\(q \ge 3\)) & TOWER RIGIDITY AT \(d = (q+1)d_0 + 1\); GENERAL \(d \ge q + 2\) STRONG \(D[O_x]\) OPEN** | **Theorem 2.1** proves automatic acyclicity for \(d \le q + 1, q \ge 3\) (sharp at \(QR_7\)); **Theorem 2.2** proves rigid blow-up \(C_m[C_{q+1}]\) / \(C_m[H_0, \dots, H_{m-1}]\) classification (sharp at \(\operatorname{Cay}(\mathbb{Z}_9, \{1,2,3,5\})\)); general \(d \ge q + 2\) with arbitrary strong \(D[O_x]\) at \(q \ge 3\) remains open. |
| **Markov-Selector & Multi-Step Block Fiber-SOS (`Certificate MGF`)** | **CLOSED (Identity, Equality, & Strict All-\(q\) Separations)** | **Theorems 3.1–3.4** establish `(MGF-2)`, weighted block `(MGF-SOS)`, Laplacian absorption, exact equality/stationarity rigidity, strict separation over ALL deterministic `Certificate GF` on \(F_{\mathrm{MGF}}(q)\) (\(q \ge 3\)), and pure multi-step coupled separation on \(C_n + \{0 \to 2\}\) (\(q \ge 5\)). |
| **Unrestricted Caccetta–Häggkvist & unrestricted weighted CH (\(q \ge 3\))** | **OPEN** | Not claimed closed; demarcated honestly above. |
