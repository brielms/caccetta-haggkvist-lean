# VC-Dimension-2 Weighted Caccetta–Häggkvist, Bilateral Stopping Cycles, and Group-Free Directed Freiman–Plünnecke Ball Expansion

**Carbon #7 · All-Cutoff Pure Sovereign DATG Investigation · Integers \(q \ge 2\)**

**Scope.** Finite nonempty simple digraphs at all integer cutoffs \(q \ge 2\). Every theorem below is a self-contained paper proof in pure directed algebraic and combinatorial graph theory (Sovereign DATG), accompanied by a standalone zero-float standard-library rational verifier [`verify_carbon7.py`](./verify_carbon7.py). No external numerical solver, floating-point approximation, or \(q \in \{3,4\}\)-only casework proof is used. Unrestricted Caccetta–Häggkvist (CH), unrestricted `DATG #104` Conjecture `B2` (outside the proved structural classes), and unrestricted `DATG #104` Conjecture `A2` for \(q \ge 3\) remain open and are demarcated explicitly in the closure scorecard (§4).

---

## Abstract

We investigate three interconnected all-\(q\) (\(q \ge 2\)) problems at the boundary of `DATG #98`, `DATG #104`, `DATG #106`, and `DATG #44`:

1. **VC-Dimension \(\le 2\) Weighted All-\(q\) CH and `DATG #104` Conjecture `B2` (§1).** Extending `DATG #98 Theorem 11` (which closed row VC-dimension \(\le 1\)), we prove sharp weighted all-\(q\) CH (\(v_q(D) \le 1\)) with complete positive-equality classification for two hereditary VC-dimension-2 classes across all \(q \ge 2\): (i) **`101`-free (linear-interval) `QFree(q)` digraphs** (**Theorem 1.1**), where positive equality holds *if and only if* \(D \cong K_1\) or \(D \cong C_{q+1}\) with uniform laws; and (ii) **contiguous forward circular-interval `QFree(q)` digraphs** \(O_x = \{x+1, \dots, x+d_x\}\) of arbitrary variable outdegrees (**Theorem 1.2**), removing *both* the \((q-1)\)-step winding hypothesis and the farthest-successor permutation hypothesis of `DATG #98 Theorem 3`, with positive equality at \(q \ge 3\) iff \(D \cong I(qd+1, d)\) (\(d \ge 0\)) under uniform laws. Turning to **`DATG #104` Conjecture `B2`**, we establish a universal **Forced Upper-4-Pattern / Out-Twin Dichotomy** (**Theorem 1.3**): in any digraph with \(\delta^+ \ge 2\) and no private head pair, every inclusion-maximal row \(O_x\) either has a distinct out-twin \(x' \ne x\) with \(O_{x'} = O_x\) (which in a positive-tight `QFree(q)` graph is impossible at \(q = 2\) and forces a proper induced weighted CH failure \(H \subsetneq D\) for \(q \ge 3\)), or contains a triple \(T \subseteq O_x\) exhibiting all four upper patterns \(\{111, 110, 101, 011\}\) (and at \(q \ge 3\) automatically `000` as well, forcing a singleton exclusion \(I_{z_1} \subseteq I_{z_2} \cup I_{z_3}\) when \(\operatorname{VC}(\mathcal{O}) \le 2\)). This **proves Conjecture `B2`** across all out-twin-free / induced-CH-safe `{111,110,101,011}`-free `QFree(q)` digraphs (**Theorem 1.4**), a class containing every canonical extremizer \(I(qd+1, d)\) (\(q \ge 2, d \ge 2\)) and all short-span circular-arc digraphs. Complementarily, we construct two infinite all-\(q\) (\(q \ge 2\)) boundary counterexample families \(G_{q,k} = C_{q+1}[E_k] - M\) (\(k \ge 4\)) and \(H_{q,d} = C_{q+1}[I(qd+1, d)]\) (\(d \ge 2\) for \(q \ge 3\), \(d \in \{2, 3\}\) for \(q = 2\); in particular \(H_{q,2}\) for all \(q \ge 2\)) (**Theorem 1.5**) proving that dropping *either* `positive tight` *or* `prime` individually destroys Conjecture `B2` at every cutoff \(q \ge 2\).

2. **Bilateral \(g\)-Set Erasure Stopping Sets and `DATG #104` Conjecture `A2` (§2).** For \(g = q + 1\), we **prove Conjecture `A2` unconditionally at \(q = 2\)** (**Theorem 2.1**): positive tightness in `QFree(2)` forces a tournament, reducing bilateral non-singleton stopping contacts on any \(3\)-set to \(\{(3,0), (0,3)\}\). For all \(q \ge 2\), we prove exact one-sidedness, the short-return distance lower bound \(\operatorname{dist}_D(v, u) \ge |I_v \cap S| + |O_u \cap S| - 3 \ge 1\) between incoming and outgoing exterior contacts, and exact exterior mass conservation (**Theorem 2.2**), identifying the unique positive-both witness on \(n = 6\) at \(q = 3\) (\(B = 21/17 > 1\)) and the exact minimum \(B = 104/83 > 1\) across all \(12{,}801\) `QFree(3)` realizations on \(n = 7\). We further **prove Conjecture `A2` for all \((q+1)\)-layer cyclic digraphs whose exterior layers satisfy weighted CH** (**Theorem 2.3**) and **for all doubly \(d\)-regular `QFree(q)` digraphs of tight order \(n = qd+1\) with \(|H_2^\pm| = 2d\) through the tower threshold \(d \le q + 2\)** (**Theorem 2.4**; unconditional for \(d \le 5\) or \(q \ge 2d-4\) via `DATG #106 Theorem 1`). Finally, we prove a **Soft-Diagonal Supercritical Barrier** (**Theorem 2.5**): for every \(q \ge 3\), replacing one exterior layer's diagonal by an explicit rational supercritical value \(\gamma^* > 1\) produces an exact positive-tight bilateral-stopping non-module realization, proving that Conjecture `A2` for \(q \ge 3\) cannot be established by local equations around \(S\) without bounding exterior game values by \(1\).

3. **Group-Free Directed Freiman–Plünnecke Structure Theory and Constructive Sink-Chain Fiber-SOS Certificates (§3).** Removing the tight-order hypothesis \(n = qd+1\) and any degree cap \(d \le q\) from `DATG #106 §2.6`, we prove a **Group-Free Zero-Excess Directed Freiman–Plünnecke Theorem** (**Theorem 3.1**): in *any* strongly connected `QFree(q)` digraph (\(q \ge 2\)) of arbitrary order \(n\) with \(\delta^+(D) \ge d \ge 1\), acyclic first layers \(D[O_x]\), and \(|H_2(x)| \le 2d\) everywhere, \(D\) is \(d\)-out-regular, \(O(O_x) \subseteq O_x \sqcup O_{f(x)}\) for any sink \(f(x)\) of \(D[O_x]\), all sinks of \(D[O_x]\) share the exact same out-neighborhood, all \(q\) shells \(O_x, O_{f(x)}, \dots, O_{f^{q-1}(x)}\) are **pairwise disjoint** (proved via an absorbing-ball short-return contradiction at the minimum collision gap), and \(|H_j(x)| = jd\) for all \(1 \le j \le q\) (forcing \(n \ge qd+1\)). For arbitrary `QFree(q)` digraphs with positive doubling excess or non-bijective selectors \(f(x) \in O_x\), we derive an exact group-free quadratic matrix identity `(GF-2)` and an algebraic **Fiber Sum-of-Squares Decomposition `(GF-SOS)`** yielding a constructive doubly-nonnegative/SOS weighted all-\(q\) CH certificate (**`Certificate GF`, Theorem 3.2**) with sharp positive-equality rigidity (**Theorem 3.3**) and strict all-\(q\) separation (**Theorem 3.4**) on an explicit infinite family \(F_{\mathrm{GF}}(q)\) (\(q \ge 2\)) of strong, prime, two-sided irregular, nonnormal `QFree(q)` digraphs where the uniform dual, `DATG #98 Certificate A` (\(\operatorname{per}(A) = 0\)), and `DATG #98 Certificate B` (\(q \ge 3\)) all strictly fail.

---

## 0. Preliminaries and Self-Contained Induced-Antichain Reduction

Let \(D = (V, A)\) be a finite nonempty simple digraph with \(n = |V|\), \(A_{xy} = \mathbf{1}[x \to y]\) (tails on rows, heads on columns), open out-neighborhoods \(O_x = \{y \in V : x \to y\}\), open in-neighborhoods \(I_y = \{x \in V : x \to y\}\), degrees \(d_x^+ = |O_x|\), \(d_y^- = |I_y|\), minima \(\delta^\pm(D)\), and \(g = q + 1\) for an integer cutoff \(q \ge 2\). Write \(\Delta(V) = \{w \in \mathbb{R}_{\ge 0}^V : \sum_{x \in V} w_x = 1\}\) for the probability simplex, \(J = \mathbf{1}\mathbf{1}^\top\), and \(M = M_D = I + qA\).

- **`QFree(q)`**: \(D\) has no positive closed walk of length in \(\{1, \dots, q\}\) (equivalently, no directed cycle of length \(\le q\); in particular \(D\) is loopless and oriented: \(A + A^\top \le J - I\)).
- **Positive reach balls**: For \(j \ge 1\), \(H_j(x) = \{y \in V : \text{there is a directed walk } x \to \dots \to y \text{ of length in } \{1, \dots, j\}\}\), with \(H_0(x) = \varnothing\). If \(D\) is `QFree(q)`, then \(x \notin H_q(x)\) and \(H_{q-1}(x) \cap (\{x\} \sqcup I_x) = \varnothing\).
- **Shifted game value and positive tightness**: By finite minimax (`DATG #104 §1`),
  \[
    v_q(D) = \max_{w \in \Delta(V)} \min_{x \in V} (M w)_x = \min_{p \in \Delta(V)} \max_{y \in V} (M^\top p)_y.
  \]
  Since \(\det M \equiv 1 \pmod q\) and every cofactor sum of \(M\) is \(\equiv 1 \pmod q\), \(M\) is invertible over \(\mathbb{Q}\) and neither \(M^{-1}\mathbf{1}\) nor \(M^{-\top}\mathbf{1}\) has a zero coordinate. A dual certificate is any \(p \in \Delta(V)\) satisfying \(M^\top p \le \mathbf{1}\), certifying \(v_q(D) \le 1\) (**weighted CH** on \(D\)). A **positive tight pair** consists of strictly positive probability laws \(w > 0, p > 0\) (\(w, p \in \Delta(V)\)) satisfying \(M w = \mathbf{1}\) and \(M^\top p = \mathbf{1}\).
- **Modules and primality**: \(U \subseteq V\) is a *module* if every outside vertex \(z \in V \setminus U\) satisfies \((O_z \cap U \in \{\varnothing, U\})\) and \((I_z \cap U \in \{\varnothing, U\})\). \(D\) is *prime* if every module has cardinality in \(\{0, 1, n\}\).
- **VC-dimension**: For a set system \(\mathcal{F} \subseteq 2^V\), \(\operatorname{VC}(\mathcal{F})\) is the largest cardinality of a subset \(T \subseteq V\) shattered by \(\mathcal{F}\) (\(\{F \cap T : F \in \mathcal{F}\} = 2^T\)). We write \(\mathcal{O}_D = \{O_x : x \in V\}\) and \(\mathcal{I}_D = \{I_y : y \in V\}\).

We include self-contained proofs of two foundational descent lemmas (cf. `DATG #4 §8.1–8.2`) used repeatedly in §§1–2.

### Lemma 0.1 (Strictification from One Excess Row)
*Let \(D\) be any finite digraph and \(a \in \mathbb{R}_{>0}^V\) satisfy \(M_D a \ge a(V)\mathbf{1}\) with strict inequality \((M_D a)_{i_0} > a(V)\) at some row \(i_0 \in V\), where \(a(V) = \sum_{x \in V} a_x\). Then \(v_q(D) > 1\).*

**Proof.** Set \(y = M_D^{-\top}\mathbf{1}\). Since every cofactor sum of \(M_D \equiv I \pmod q\) is \(\equiv 1 \pmod q\), \(y_{i_0} \ne 0\). Put \(g = \mathbf{1} - (\mathbf{1}^\top y / y_{i_0}) e_{i_0}\) and \(h = M_D^{-1} g\). Then
\[
  \mathbf{1}^\top h = y^\top M_D h = y^\top g = \mathbf{1}^\top y - \mathbf{1}^\top y = 0,
\]
and \((M_D h)_i = 1 > 0\) for all \(i \ne i_0\). Since \(a > 0\) and \((M_D a)_{i_0} > a(V)\), choosing \(\varepsilon > 0\) sufficiently small yields \(a' = a + \varepsilon h > 0\) with \(a'(V) = a(V) > 0\) and \((M_D a')_i > a'(V)\) for every \(i \in V\). Normalizing \(w = a'/a'(V) \in \Delta(V)\) gives \(\min_i (M_D w)_i > 1\), so \(v_q(D) > 1\). \(\square\)

### Lemma 0.2 (Induced-Minimal Antichain Law and Positive-Tight Comparability Descent)
1. *(Induced-minimal weighted failure)* Suppose \(H\) is a `QFree(q)` digraph with \(v_q(H) > 1\) such that every nonempty proper induced subgraph \(H[U]\) (\(\varnothing \ne U \subsetneq V(H)\)) satisfies \(v_q(H[U]) \le 1\). Then \(H\) is strongly connected, there exist strictly positive laws \(w, p \in \Delta(V(H))\) and \(v = v_q(H) > 1\) with \(M_H w = M_H^\top p = v\mathbf{1}\), and **both open neighborhood systems \(\mathcal{O}_H\) and \(\mathcal{I}_H\) are strict antichains**: for all distinct \(x \ne y\) in \(V(H)\), \(O_H(x) \not\subseteq O_H(y)\) and \(I_H(x) \not\subseteq I_H(y)\).
2. *(Positive-tight comparability descent)* Suppose \(D\) is a positive-tight `QFree(q)` digraph (\(M_D w = M_D^\top p = \mathbf{1}\) with \(w, p \in \Delta(V)\), \(w > 0, p > 0\)). If there exist distinct vertices \(x \ne y\) with \(O_D(x) \subseteq O_D(y)\) (respectively \(I_D(x) \subseteq I_D(y)\)), then \(x \not\to y\), \(y \not\to x\), and \(D\) contains a **proper induced subgraph \(H = D[U]\) (\(\varnothing \ne U \subsetneq V\)) strictly violating weighted CH (\(v_q(H) > 1\))**.

**Proof.**
*(1)* Let \(N = M_H - J\). Any \(w \in \Delta(V(H))\) with \(N w > 0\) has \(\operatorname{supp}(w) = V(H)\), else restricting \(w\) to \(\operatorname{supp}(w)\) gives a proper induced failure. Similarly, restricting to a terminal strongly connected component shows \(H\) is strong. If \(N z \ge 0\) and \(z\) had a negative coordinate, moving \(w + t z\) (\(t > 0\)) to the first zero coordinate gives a boundary vector \(w' \ge 0\), \(w' \ne 0\) with \(N w' > 0\) and smaller support, contradiction. Hence \(N z \ge 0 \implies z \ge 0\). Applying this to \(\pm z\) for \(N z = 0\) proves \(N\) is invertible, and applying it to columns of \(N^{-1}\) proves \(N^{-1} \ge 0\) with no zero row or column. Normalizing \(N^{-1}\mathbf{1}\) and \(N^{-\top}\mathbf{1}\) gives \(w > 0, p > 0\) in \(\Delta(V(H))\) with \(M_H w = M_H^\top p = (1 + (\mathbf{1}^\top N^{-1}\mathbf{1})^{-1})\mathbf{1} = v\mathbf{1}\) (\(v > 1\)).

Now suppose \(O_H(x) \subseteq O_H(y)\) for distinct \(x \ne y\). Since \(H\) is loopless, \(y \notin O_H(y)\), so \(y \notin O_H(x)\) (\(x \not\to y\)). Could \(y \to x\) already hold in \(H\)? If \(y \to x\), then \(x \in O_H(y) \setminus O_H(x)\), so \(w(O_H(y) \setminus O_H(x)) \ge w_x\); subtracting \((M_H w)_x = v\) from \((M_H w)_y = v\) gives
\[
  0 = (w_y - w_x) + q\,w\big(O_H(y) \setminus O_H(x)\big) \ge w_y + (q - 1)w_x > 0,
\]
impossible since \(q \ge 2\) and \(w > 0\). If \(y \not\to x\), form \(H' = H + \{y \to x\}\). Any closed walk in \(H'\) of length \(\ell \le q\) must traverse \(y \to x\) followed by a positive walk \(x \to z_1 \to \dots \to y\) in \(H\) of length \(\ell - 1 \le q - 1\); since \(z_1 \in O_H(x) \subseteq O_H(y)\), replacing \(y \to x \to z_1\) by \(y \to z_1\) produces a closed walk in \(H\) of length \(\ell - 1 \le q - 1\), impossible. Thus \(H'\) is `QFree(q)` with \(v_q(H') \ge v_q(H) > 1\). Pass to an induced-minimal failure \(K = H'[U]\). By the previous calculation applied to \(K\) (whose positive equalizer \(w_K > 0\) is already established), \(K\) cannot contain both \(x\) and \(y\) (as \(y \to x\) and \(O_K(x) \subseteq O_K(y)\) in \(K\)). Thus \(U \subsetneq V(H)\) omits the added arc \(y \to x\), so \(K = H[U]\) is a proper induced failure of \(H\), contradicting minimality of \(H\). Applying the same argument to \(H^{\mathrm{op}}\) excludes \(I_H(x) \subseteq I_H(y)\).

*(2)* Let \(D\) be positive tight with \(O_D(x) \subseteq O_D(y)\) (\(x \ne y\)). Exactly as above, \(x \not\to y\), and \(y \to x\) is impossible by \(0 = (M_D w)_y - (M_D w)_x \ge w_y + (q - 1)w_x > 0\). Insert \(y \to x\) to form \(D' = D + \{y \to x\}\), which is `QFree(q)` by the same first-step replacement argument. On \(D'\), \(w > 0\) satisfies \((M_{D'} w)_u = 1 = w(V)\) for \(u \ne y\) and \((M_{D'} w)_y = 1 + q w_x > 1 = w(V)\). By Lemma 0.1, \(v_q(D') > 1\). Take an induced-minimal weighted failure \(H = D'[U]\) (\(\varnothing \ne U \subseteq V\)). By part (1), \(H\) has a positive equalizer \(w_H > 0\) and \(\mathcal{O}_H\) is an antichain, so \(U\) cannot contain both \(x\) and \(y\) (else \(O_H(x) \subsetneq O_H(y)\) since \(x \in O_H(y) \setminus O_H(x)\)). Thus \(U \subsetneq V\) and \(D'[U] = D[U]\), yielding a proper induced subgraph \(H \subsetneq D\) with \(v_q(H) > 1\). Transposition handles \(I_D(x) \subseteq I_D(y)\). \(\square\)

---

## 1. VC-Dimension \(\le 2\) Weighted All-\(q\) CH and `DATG #104` Conjecture `B2`

### 1.1. Two Sharp VC-Dimension-2 Weighted All-\(q\) CH Closure Theorems

`DATG #98 Theorem 11` proved \(v_q(D) \le 1\) whenever \(\operatorname{VC}(\mathcal{O}_D) \le 1\), with positive equality exclusively on \(K_1\) and \(C_{q+1}\). At \(\operatorname{VC}(\mathcal{O}_D) = 2\), laminar chain decomposition breaks down because pairs of columns are shattered (as in every tight interval \(I(qd+1, d)\) for \(d \ge 2\)). We first prove complete all-\(q\) closure and exact positive-equality rigidity for two natural hereditary VC-dimension-2 classes.

Say a loopless digraph \(D = (V, A)\) is **`101`-free (linear-interval)** if there exists a linear ordering \(1 < 2 < \dots < n\) of \(V\) such that no row \(O_x\) exhibits the pattern `101` on any ordered triple \(1 \le a < b < c \le n\). Since \(x \notin O_x\), forbidding `101` on triples with \(b = x\) forces \(O_x\) to lie strictly on one side of \(x\); thus `101`-freeness is equivalent to every open out-neighborhood \(O_x\) being a contiguous interval \([a_x, b_x] = \{y : a_x \le y \le b_x\} \subseteq V \setminus \{x\}\) (possibly empty). Every linear-interval family has \(\operatorname{VC}(\mathcal{O}_D) \le 2\) (since `101` is missing on every ordered triple \(a < b < c\)), and attains \(\operatorname{VC}(\mathcal{O}_D) = 2\) already on `QFree(q)` digraphs of order \(q + 3\).

### Theorem 1.1 (Sharp VC-Dimension-2 Closure of `101`-Free / Linear-Interval `QFree(q)` Digraphs)
*For every integer \(q \ge 2\) and every finite nonempty `101`-free `QFree(q)` digraph \(D\), one has \(\operatorname{VC}(\mathcal{O}_D) \le 2\) and*
\[
  v_q(D) \le 1.
\]
*Furthermore, \(D\) admits a positive tight pair \(M_D w = M_D^\top p = \mathbf{1}\) (\(w, p > 0\)) if and only if \(D \cong K_1\) or \(D \cong C_{q+1}\) with uniform laws \(w = p = \frac{1}{|V|}\mathbf{1}\).*

**Proof.** Notice first that `101`-freeness is hereditary: for any nonempty \(U \subseteq V\) equipped with the induced linear order, if row \(x \in U\) exhibited `101` on \(u_1 < u_2 < u_3\) in \(D[U]\), it would exhibit `101` on the same ordered triple in \(D\).

Suppose for contradiction that \(v_q(D) > 1\) for some `101`-free `QFree(q)` digraph \(D\), and pass to an induced-minimal failure \(H = D[U]\) (\(|U| = m \ge q + 1\)). Relabel \(U\) in its induced linear order as \(\{1, 2, \dots, m\}\). By heredity, \(H\) is `101`-free, so every open out-neighborhood \(O_H(x)\) is an interval \([a_x, b_x] \subseteq \{1, \dots, m\}\). By Lemma 0.2(1), \(H\) is strong (so every \(O_H(x) = [a_x, b_x]\) is nonempty, \(1 \le a_x \le b_x \le m\)) and \(\mathcal{O}_H = \{[a_x, b_x] : x \in U\}\) is an antichain of \(m\) distinct pairwise incomparable intervals in \(\{1, \dots, m\}\).
- No two distinct vertices \(x \ne y\) can share the same left endpoint \(a_x = a_y\), else the shorter interval is contained in the longer, violating the antichain property. Hence \(\{a_x : x \in U\} = \{1, 2, \dots, m\}\).
- Index the \(m\) intervals by their left endpoints as \(J_k = [k, \beta_k]\) for \(k = 1, \dots, m\) (\(k \le \beta_k \le m\)). For any \(1 \le k < \ell \le m\), we cannot have \(\beta_k \ge \beta_\ell\), else \(J_\ell = [\ell, \beta_\ell] \subseteq [k, \beta_k] = J_k\). Therefore \(1 \le \beta_1 < \beta_2 < \dots < \beta_m \le m\), which forces \(\beta_k = k\) for every \(k = 1, \dots, m\).

Thus \(|O_H(x)| = 1\) for every \(x \in U\). A strong finite digraph of constant outdegree \(1\) is a single directed cycle \(C_m\). Since \(H\) is `QFree(q)`, \(m \ge q + 1\), giving \(v_q(H) = \frac{1 + q}{m} \le \frac{q + 1}{q + 1} = 1\), contradicting \(v_q(H) > 1\). This proves \(v_q(D) \le 1\).

Now suppose \(D\) is `101`-free, `QFree(q)`, and positive tight with \(w, p > 0\) in \(\Delta(V)\). If \(n = 1\), \(D \cong K_1\) with \(w = p = (1)\). Suppose \(n \ge 2\). No vertex can be a sink (a sink \(s\) has \(1 = (M_D w)_s = w_s\), forcing \(w_{V \setminus \{s\}} = 0\)). Could there exist distinct \(x \ne y\) with \(O_D(x) \subseteq O_D(y)\)? By Lemma 0.2(2), that would produce a proper induced subgraph \(H = D[U]\) with \(v_q(H) > 1\); yet \(H\) is `101`-free by heredity and `QFree(q)`, contradicting \(v_q(H) \le 1\) just proved! Hence \(\mathcal{O}_D\) is an antichain of \(n\) nonempty intervals on \(\{1, \dots, n\}\), so again \(|O_D(x)| = 1\) for every \(x \in V\). Thus \(D\) is a disjoint union of directed cycles \(C_{m_1} \sqcup \dots \sqcup C_{m_r}\) with each \(m_t \ge q + 1\). Summing \((M_D w)_x = 1\) over \(C_{m_t}\) gives \((1 + q)w(C_{m_t}) = m_t\), so \(1 = \sum_{t=1}^r w(C_{m_t}) = \sum_{t=1}^r \frac{m_t}{q + 1} \ge r\), forcing \(r = 1\) and \(m_1 = q + 1\), i.e. \(D \cong C_{q+1}\), where \(M_{C_{q+1}}^{-1}\mathbf{1} = \frac{1}{q+1}\mathbf{1}\) uniquely. Conversely \(K_1\) and \(C_{q+1}\) are `101`-free (on \(1 \to 2 \to \dots \to q+1 \to 1\), every row is a singleton interval) and positive tight with uniform laws. \(\square\)

---

Next we turn to **circular** VC-dimension-2 systems containing all canonical extremizers \(I(qd+1, d)\). Recall that `DATG #98 Theorem 3` required *two* global hypotheses on a circular order: (i) every walk of length \(\le q - 1\) advances strictly less than one turn, and (ii) the farthest-successor map \(f\) is a *permutation*. Say a digraph \(D = (V, A)\) is a **contiguous forward circular-interval digraph** if \(V\) admits a cyclic ordering \((0, 1, \dots, n - 1)\) (indices modulo \(n\)) such that for every \(x \in V\), \(O_D(x) = \{x + 1, x + 2, \dots, x + d_x\}\) for some integer \(0 \le d_x \le n - 1\) (empty when \(d_x = 0\)). Here the degrees \(d_x\) vary arbitrarily and right endpoints \(x + d_x \pmod n\) may collide with arbitrary multiplicity.

### Theorem 1.2 (Sharp VC-Dimension-2 Closure of Contiguous Forward Circular-Interval `QFree(q)` Digraphs)
*Let \(q \ge 2\) and let \(D\) be any finite nonempty contiguous forward circular-interval `QFree(q)` digraph on \((0, 1, \dots, n - 1)\). Then:*
1. *Every directed walk in \(D\) of length \(k \in \{1, \dots, q - 1\}\) has integer step sum strictly below \(n\) (less than one turn), and \(\operatorname{VC}(\mathcal{O}_D) \le 2\), \(\operatorname{VC}(\mathcal{I}_D) \le 2\).*
2. *Weighted CH holds unconditionally on \(D\):*
   \[
     v_q(D) \le 1.
   \]
3. *For \(q \ge 3\), \(D\) admits a positive tight pair \(M_D w = M_D^\top p = \mathbf{1}\) (\(w, p > 0\)) if and only if \(D \cong I(qd + 1, d)\) for some integer \(d \ge 0\) (where \(I(1, 0) = K_1\)) with uniform laws \(w = p = \frac{1}{qd + 1}\mathbf{1}\). For \(q = 2\), positive equality holds if and only if \(D\) is a circular tournament with balanced score law \(w_x + 2 w(O_x) = 1\) (\(p = w > 0\)).*

**Proof.**
*(1)* Suppose for contradiction that some walk \(x_0 \to x_1 \to \dots \to x_k\) of length \(1 \le k \le q - 1\) has integer step sizes \(s_t \in \{1, \dots, d_{x_{t-1}}\}\) (\(x_t \equiv x_{t-1} + s_t \pmod n\)) summing to \(S = \sum_{t=1}^k s_t \ge n\), and choose such a walk of **minimum** length \(k \ge 1\). If \(k = 1\), \(s_1 \le d_{x_0} \le n - 1 < n\), impossible. For \(k \ge 2\), minimality of \(k\) gives \(S' := \sum_{t=1}^{k-1} s_t < n\). Put \(s_k^* := n - S'\). Then \(1 \le s_k^* \le s_k \le d_{x_{k-1}}\). Because \(O_D(x_{k-1}) = \{x_{k-1} + 1, \dots, x_{k-1} + d_{x_{k-1}}\}\) is contiguous from \(x_{k-1} + 1\), we have \(x_{k-1} + s_k^* \equiv x_0 \pmod n\) in \(O_D(x_{k-1})\), yielding a closed walk \(x_0 \to x_1 \to \dots \to x_{k-1} \to x_0\) of length \(k \le q - 1 < q\), contradicting `QFree(q)`.

To see \(\operatorname{VC}(\mathcal{O}_D) \le 2\), suppose for contradiction that a triple \(T = \{a, b, c\}\) in clockwise cyclic order \(a \prec b \prec c\) (partitioning \(\mathbb{Z}_n\) into the three half-open clockwise arcs \([a, b)\), \([b, c)\), and \([c, a)\)) is shattered by \(\mathcal{O}_D\). Choose \(x_4 \in V\) realizing `111` (\(a, b, c \in O_D(x_4)\)); by cyclic symmetry assume \(x_4 \in [c, a)\). Since \(O_D(x_4)\) begins at \(x_4 + 1 \in (c, a]\) and advances clockwise through \(a\) and \(b\) to reach \(c\), \(O_D(x_4)\) contains the entire closed clockwise arc \([a, c]\). Next choose \(x_3 \in V\) realizing `101` (\(a, c \in O_D(x_3)\) and \(b \notin O_D(x_3)\)). Because \(O_D(x_3)\) is a contiguous clockwise forward interval missing \(b\) and hitting both \(c\) and \(a\), \(x_3\) cannot lie in \([c, a)\) (advancing clockwise from \(x_3 + 1 \in (c, a]\) to \(c\) passes through \(b\)) nor in \([a, b)\) (advancing clockwise from \(x_3 + 1 \in (a, b]\) to \(a\) passes through \(b\)); hence \(x_3 \in [b, c)\). Consequently \(x_3 \ne x_4\), \(x_3 \in [b, c) \subseteq [a, c] \subseteq O_D(x_4)\) (\(x_4 \to x_3\)), and \(O_D(x_3)\) advances clockwise from \(x_3 + 1 \in (b, c]\) through \(c\) to \(a\), covering \([c, a] \ni x_4\) (\(x_3 \to x_4\)). This produces a directed \(2\)-cycle \(x_3 \leftrightarrow x_4\), contradicting `QFree(q)` for all \(q \ge 2\).

To see \(\operatorname{VC}(\mathcal{I}_D) \le 2\), suppose for contradiction that three rows \(r_1 \prec r_2 \prec r_3\) in clockwise cyclic order are shattered by \(\mathcal{I}_D\), and choose columns \(y_{123}, y_{23}, y_{31} \in V\) with \(I_D(y_{123}) \cap \{r_1, r_2, r_3\} = \{r_1, r_2, r_3\}\), \(I_D(y_{23}) \cap \{r_1, r_2, r_3\} = \{r_2, r_3\}\), and \(I_D(y_{31}) \cap \{r_1, r_2, r_3\} = \{r_3, r_1\}\). Since \(D\) is loopless, \(y_{123} \notin \{r_1, r_2, r_3\}\); by cyclic symmetry assume \(y_{123} \in (r_3, r_1)\). Because \(r_1 \to y_{123}\) and \(O_D(r_1)\) advances clockwise from \(r_1 + 1\) to \(y_{123} \in (r_3, r_1)\), we have \([r_1 + 1, y_{123}] \subseteq O_D(r_1)\), so \(r_1 \to r_3\). Since \(r_1 \not\to y_{23}\), we must have \(y_{23} \in (y_{123}, r_1]\). If \(y_{23} = r_1\), then \(r_3 \to y_{23} = r_1\) gives a \(2\)-cycle \(r_1 \leftrightarrow r_3\), impossible; hence \(y_{23} \in (y_{123}, r_1)\). Then \(r_2 \to y_{23}\) forces \([r_2 + 1, y_{23}] \subseteq O_D(r_2)\), so \(r_2 \not\to y_{31}\) forces \(y_{31} \in (y_{23}, r_2]\). However, \(r_1 \to y_{31}\) while \(r_1 \not\to y_{23}\) implies \(O_D(r_1) \cap [y_{23}, r_1] = \varnothing\), so \(y_{31} \in (r_1, r_2]\). Finally, \(r_3 \to y_{31} \in (r_1, r_2]\) forces \([r_3 + 1, y_{31}] \subseteq O_D(r_3)\); since \(r_1 \in [r_3 + 1, y_{31}]\), this yields \(r_3 \to r_1\) alongside \(r_1 \to r_3\), again contradicting `QFree(q)`. Thus \(\operatorname{VC}(\mathcal{O}_D) \le 2\) and \(\operatorname{VC}(\mathcal{I}_D) \le 2\).

*(2)* Notice that being a contiguous forward circular-interval digraph is **hereditary**: for any nonempty \(U \subseteq V\) in its induced cyclic order, intersecting \(\{x + 1, \dots, x + d_x\}\) with \(U\) yields a contiguous set of successors immediately following \(x\) in \(U\). Suppose for contradiction that \(v_q(D) > 1\), and pass to an induced-minimal failure \(H = D[U]\) (\(|U| = m \ge q + 1\)), relabeled cyclically as \((0, 1, \dots, m - 1)\) with \(O_H(x) = \{x + 1, \dots, x + \tilde{d}_x\}\). By Lemma 0.2(1), \(H\) is strong (so \(1 \le \tilde{d}_x \le m - 1\) for all \(x \in U\)) and \(\mathcal{O}_H\) is an antichain. Define the farthest-successor map \(f : U \to U\) by \(f(x) = (x + \tilde{d}_x) \bmod m\). If \(f(x) = f(y)\) for distinct \(x \ne y\) in \(U\), say \(\tilde{d}_x \le \tilde{d}_y\), then \(O_H(x)\) consists of the \(\tilde{d}_x\) vertices immediately preceding \(f(x) = f(y)\) (including \(f(y)\)), while \(O_H(y)\) consists of the \(\tilde{d}_y\) vertices immediately preceding \(f(y)\), so \(O_H(x) \subseteq O_H(y)\) (and \(\tilde{d}_x = \tilde{d}_y\) would imply \(x \equiv f(x) - \tilde{d}_x \equiv f(y) - \tilde{d}_y \equiv y \pmod m\)), contradicting that \(\mathcal{O}_H\) is an antichain! Thus \(f\) is injective, hence a **permutation** of \(U\). Together with part (1) on \(H\), `DATG #98 Theorem 3` applies directly to \(H\) (or equivalently our self-contained Theorem 3.2 below, where \(f\) is a permutation and \(R^{(f)} \ge 0\) entrywise by part (1)!), giving \(v_q(H) \le 1\), contradiction. Hence \(v_q(D) \le 1\).

*(3)* Suppose \(D\) is positive tight with \(w, p > 0\) in \(\Delta(V)\). If \(n = 1\), \(D = K_1 = I(1, 0)\). For \(n \ge 2\), there are no sinks (\(d_x \ge 1\) for all \(x\)), and Lemma 0.2(2) combined with part (2) on proper induced subgraphs proves \(\mathcal{O}_D\) is an antichain! Exactly as above, \(f(x) = (x + d_x) \bmod n\) is therefore a permutation of \(\mathbb{Z}_n\), and part (1) ensures every \((q - 1)\)-walk advances \(< 1\) turn. At \(q = 2\), \(1 = w^\top(I + 2A)w \le w^\top J w = 1\) with \(w > 0\) forces \(A + A^\top = J - I\) (a tournament) with balanced scores. At \(q \ge 3\), `DATG #98 Theorem 3` (whose proof we also recover from Theorem 3.3 below: \(R^{(f)} = 0\) entrywise forces \(V \setminus \{x\} = I_x \sqcup \bigsqcup_{t=0}^{q-2} O_{f^t(x)}\), and in cells of lengths \(w_i\) starting at \(t_i\), the interval ends \(t_i + w_i + (1 - w_i)/q\) strictly increase and permute the cell ends by a constant shift \(d\), giving \(n = qd + 1\) and unique uniform solution \(w = p = \frac{1}{n}\mathbf{1}\)) yields \(D \cong I(qd + 1, d)\) with uniform laws. \(\square\)

---

### 1.2. Analysis of `DATG #104` Conjecture `B2`: Dichotomy, Proved All-\(q\) Classes, and Boundary Counterexamples

Recall **`DATG #104` Conjecture `B2`**:
> *In a strong prime positive tight `QFree(q)` graph with both open systems of VC dimension at most two and both minimum degrees at least two, some row has a pair of heads hit together by no other row.*

Say \(D\) has the **no-private-pair property `(NP)`** if for every \(x \in V\) and every \(2\)-subset \(\{y, z\} \subseteq O_x\), there exists \(x' \ne x\) with \(\{y, z\} \subseteq O_{x'}\) (equivalently, every nonzero off-diagonal entry of \(A^\top A\) is at least \(2\)).

### Theorem 1.3 (Forced Upper-4-Pattern / Out-Twin Dichotomy and Automatic `000` Law)
1. *(Combinatorial Upper-4-Pattern Lemma)* Let \(K\) be a finite set with \(|K| = d \ge 2\), and let \(\mathcal{F} \subseteq 2^K \setminus \{K\}\) be any family of **proper** subsets of \(K\) covering every \(2\)-element subset of \(K\). Then \(d \ge 3\), and there exists a \(3\)-element subset \(T = \{a, b, c\} \subseteq K\) such that \(\big(\{K\} \cup \mathcal{F}\big)\big|_T\) contains **all four** subsets of \(T\) of size \(\ge 2\): \(\{a, b, c\}, \{a, b\}, \{a, c\}, \{b, c\}\) (patterns `111, 110, 101, 011`).
2. *(Out-twin obstruction at positive tightness)* Let \(D\) be a digraph with \(\delta^+(D) \ge 2\) satisfying `(NP)`, and let \(x \in V\) be any vertex whose row \(O_x\) is inclusion-maximal in \(\{O_u : u \in V\}\). Then **either**:
   - **(Branch I — Out-Twin):** there exists \(x' \ne x\) with \(O_{x'} = O_x\); if \(D\) is positive tight and `QFree(q)`, this is **impossible at \(q = 2\)** and for \(q \ge 3\) forces a **proper induced subgraph \(H \subsetneq D\) violating weighted CH (\(v_q(H) > 1\))**; **or**
   - **(Branch II — Upper-4-Pattern Triple):** \(|O_x| \ge 3\) and some triple \(T = \{a, b, c\} \subseteq O_x\) realizes all four upper patterns `111, 110, 101, 011` in \(\mathcal{O}_D|_T\).
3. *(Automatic `000` Law and Singleton Exclusion under `Prop II.1`)* If \(D\) is positive tight at cutoff \(q \ge 3\) with left law \(p > 0\) (\(M_D^\top p = \mathbf{1}\)), then on **every** triple \(T = \{a, b, c\} \in \binom{V}{3}\),
   \[
     p(I_a \cup I_b \cup I_c) \le p(I_a) + p(I_b) + p(I_c) = \frac{3 - (p_a + p_b + p_c)}{q} < \frac{3}{q} \le 1,
   \]
   so the empty-hit atom \(a_{000}(T) = 1 - p(I_a \cup I_b \cup I_c) > 0\) is **never missing**. Consequently, if \(\operatorname{VC}(\mathcal{O}_D) \le 2\) and Branch II occurs on \(T = \{a, b, c\}\), at least one of the three singleton patterns `100, 010, 001` must vanish on \(T\), forcing an exact column-cover containment \(I_{z_1} \subseteq I_{z_2} \cup I_{z_3}\) for some permutation \((z_1, z_2, z_3)\) of \(T\).

**Proof.**
*(1)* If \(d = 2\), every proper subset of \(K\) has size \(\le 1\) and cannot cover \(K\) itself, impossible. Thus \(d \ge 3\). Choose an inclusion-maximal member \(F_1 \in \mathcal{F}\). Since \(F_1 \subsetneq K\) and \(\mathcal{F}\) covers at least one pair, \(|F_1| \ge 2\) and we may pick \(c \in K \setminus F_1\). Define the trace family on \(F_1\):
\[
  \mathcal{G}_c := \{F \cap F_1 : F \in \mathcal{F},\ c \in F\} \subseteq 2^{F_1}.
\]
For every \(y \in F_1\), the pair \(\{y, c\}\) is covered by some \(F \in \mathcal{F}\), so \(y \in F \cap F_1 \in \mathcal{G}_c\); hence \(\bigcup \mathcal{G}_c = F_1 \ne \varnothing\). On the other hand, no \(G \in \mathcal{G}_c\) can equal \(F_1\): if \(F \cap F_1 = F_1\) with \(c \in F \in \mathcal{F}\), then \(F_1 \cup \{c\} \subseteq F\), strictly containing \(F_1\) and contradicting inclusion-maximality of \(F_1\) in \(\mathcal{F}\). Now choose an inclusion-maximal member \(G_1 \in \mathcal{G}_c\), witnessed by \(F_2 \in \mathcal{F}\) (\(c \in F_2\), \(F_2 \cap F_1 = G_1\)). Since \(\varnothing \ne G_1 \subsetneq F_1\), pick \(b \in F_1 \setminus G_1\). Since \(\bigcup \mathcal{G}_c = F_1\), pick \(G_2 \in \mathcal{G}_c\) with \(b \in G_2\), witnessed by \(F_3 \in \mathcal{F}\) (\(c \in F_3\), \(F_3 \cap F_1 = G_2\)). By inclusion-maximality of \(G_1\) in \(\mathcal{G}_c\) and \(b \in G_2 \setminus G_1\), we cannot have \(G_1 \subseteq G_2\); choose \(a \in G_1 \setminus G_2\). Then \(a, b \in F_1\) and \(c \notin F_1\), while on \(T = \{a, b, c\}\):
\[
  K \cap T = \{a, b, c\},\quad F_1 \cap T = \{a, b\},\quad F_2 \cap T = \{a, c\},\quad F_3 \cap T = \{b, c\},
\]
realizing `111, 110, 101, 011`.

*(2)* Put \(K = O_x\) (\(|K| \ge \delta^+(D) \ge 2\)) and \(\mathcal{F}_x = \{O_u \cap K : u \in V \setminus \{x\}\}\). By inclusion-maximality of \(O_x\), \(K \in \mathcal{F}_x\) if and only if some \(x' \ne x\) satisfies \(O_x \subseteq O_{x'}\), which forces \(O_{x'} = O_x\) (Branch I). If \(O_{x'} = O_x\) in a positive-tight `QFree(q)` graph \(D\), Lemma 0.2(2) produces a proper induced subgraph \(H \subsetneq D\) with \(v_q(H) > 1\) (which is unconditionally impossible at \(q = 2\), since \(w^\top(I + 2A_H)w \le (\sum w_i)^2 = 1\) for every oriented graph \(H\)). If \(K \notin \mathcal{F}_x\), then \(\mathcal{F}_x \subseteq 2^K \setminus \{K\}\) covers every \(2\)-subset of \(K\) by `(NP)`, so part (1) yields Branch II.

*(3)* At positive tightness, \(p_y + q p(I_y) = 1\) gives \(p(I_y) = \frac{1 - p_y}{q}\) for all \(y \in V\). Since \(p_a + p_b + p_c > 0\) and \(q \ge 3\), the union bound gives \(p(I_a \cup I_b \cup I_c) < 3/q \le 1\), so \(a_{000}(T) > 0\). Under Branch II, five of the eight patterns (`000, 011, 101, 110, 111`) have strictly positive \(p\)-mass; since \(\operatorname{VC}(\mathcal{O}_D) \le 2\) forbids all eight patterns from occurring simultaneously, at least one of `100, 010, 001` has zero \(p\)-mass, hence empty row support since \(p > 0\). Vanishing of `100` on \((z_1, z_2, z_3)\) means \(I_{z_1} \setminus (I_{z_2} \cup I_{z_3}) = \varnothing\), i.e. \(I_{z_1} \subseteq I_{z_2} \cup I_{z_3}\). \(\square\)

---

Theorem 1.3 immediately settles Conjecture `B2` across the broad structural class of **upper-4-pattern-free (`{111,110,101,011}`-free)** digraphs — which includes every canonical tight interval \(I(qd+1, d)\) (\(q \ge 2, d \ge 2\)), all short-span circular-arc digraphs, and all pairwise-laminar-intersection systems (where every triple misses at least one weight-2 pattern `110, 101, 011`).

### Theorem 1.4 (Proof of Conjecture `B2` on `{111,110,101,011}`-Free and Short-Span Circular-Arc Classes)
*Let \(q \ge 2\) and let \(D\) be any digraph with \(\delta^+(D) \ge 2\) whose row system \(\mathcal{O}_D\) avoids exhibiting all four upper patterns `{111, 110, 101, 011}` on any triple of columns.*
1. *If \(D\) has no out-twin pair \(O_{x'} = O_x\) among its inclusion-maximal rows — in particular, **unconditionally** whenever \(D\) is a positive-tight `QFree(2)` digraph, whenever \(D\) is an induced-minimal weighted CH failure at any \(q \ge 2\), or whenever \(D\) is a positive-tight `QFree(q)` digraph whose proper induced subgraphs satisfy weighted CH — then **every inclusion-maximal row \(O_x\) of \(D\) contains a private pair of heads hit together by no other row**. In particular, Conjecture `B2` holds on \(D\).*
2. *Every canonical tight interval \(I(qd+1, d)\) (\(q \ge 2, d \ge 2\)), and more generally every circular-arc digraph on a circle of circumference \(C\) in which every row \(O_x\) lies in a clockwise arc of length \(\le L\) with \(2L < C\), is `{111, 110, 101, 011}`-free (and satisfies \(\operatorname{VC}(\mathcal{O}_D) \le 2\)).*

**Proof.**
*(1)* Under the stated hypothesis, Branch II of Theorem 1.3(2) is excluded globally, and Branch I is excluded either directly (out-twin-freeness), by Lemma 0.2(1) (minimal failures have antichain \(\mathcal{O}_D\)), or by Lemma 0.2(2) (an out-twin in a positive-tight `QFree(q)` graph produces a proper induced subgraph \(H \subsetneq D\) with \(v_q(H) > 1\), impossible when proper induced subgraphs satisfy weighted CH, and unconditionally impossible at \(q = 2\)). Thus `(NP)` cannot hold on any inclusion-maximal row \(O_x\).

*(2)* Suppose three distinct points \(a, b, c\) on a circle of circumference \(C > 2L\) realized `111` under some row arc of clockwise span \(\le L\). Ordering the three points clockwise within that arc as \(a \prec b \prec c\), their clockwise gaps satisfy \(g(a \to b) + g(b \to c) \le L\). Hence the complementary clockwise gap satisfies
\[
  g(c \to a) = C - \big(g(a \to b) + g(b \to c)\big) \ge C - L > L.
\]
Any clockwise arc of span \(\le L\) containing \(\{c, a\}\) cannot traverse \(c \to a\) (length \(> L\)), so it must traverse \(a \to b \to c\) and therefore contain \(b\). Thus `101` (\(\{a, c\}\) without \(b\)) is impossible on \(\{a, b, c\}\), proving `{111, 110, 101, 011}`-freeness (and a fortiori \(\operatorname{VC}(\mathcal{O}_D) \le 2\)). For \(I(qd+1, d)\) (\(q \ge 2, d \ge 2\)), \(C = qd + 1 \ge 2d + 1\) and each row \(\{x+1, \dots, x+d\}\) has clockwise span \(L = d - 1\), satisfying \(2L = 2d - 2 < 2d + 1 \le C\). \(\square\)

> **Remark 1.1 (Non-circular prime positive-tight VC-dim-2 graphs outside Theorem 1.4 still satisfy B2).** Theorem 1.4 does not exhaust all prime positive-tight VC-dimension-2 graphs: for example, at \(q = 2, n = 9\), the irregular strong prime positive-tight tournament `adj9 = [424, 85, 329, 162, 77, 150, 297, 342, 58]` (verified in `Suite 2B` of `verify_carbon7.py`, with irregular outdegrees \((4,4,4,3,4,4,4,5,4)\) and unique positive tight law \(w = p = \frac{1}{21}(5,5,1,3,1,1,1,3,1)\)) has \(\operatorname{VC}(\mathcal{O}) = \operatorname{VC}(\mathcal{I}) = 2\) and *does* exhibit `{111, 110, 101, 011}` on some triples, yet still possesses \(14\) private head pairs.

We now prove that **both** the `positive tight` hypothesis and the `prime` hypothesis in Conjecture `B2` are **individually indispensable at every cutoff \(q \ge 2\)**.

### Theorem 1.5 (Two Infinite All-\(q\) Boundary Counterexample Families for Conjecture `B2`)
*Let \(q \ge 2\) and \(g = q + 1\).*
1. *(Dropping `positive tight` alone: \(G_{q,k} = C_g[E_k] - M\))* For every \(k \ge 4\), define \(G_{q,k}\) on \(V = \mathbb{Z}_g \times \mathbb{Z}_k\) (\(n = gk\)) with arcs \((r, a) \to (r + 1, b)\) (first coordinate modulo \(g\)) for all \(b \ne a\) in \(\mathbb{Z}_k\). Then \(G_{q,k}\) is **strongly connected, prime, `QFree(q)`**, doubly \((k-1)\)-regular (\(\delta^\pm = k - 1 \ge 3\)), has **\(\operatorname{VC}(\mathcal{O}) = \operatorname{VC}(\mathcal{I}) = 2\)**, and has **zero private head pairs and zero private tail pairs** (every nonzero off-diagonal codegree equals \(k - 2 \ge 2\)), with subunit game value \(v_q(G_{q,k}) = \frac{1 + q(k-1)}{(q+1)k} < 1\).
2. *(Dropping `prime` alone: \(H_{q,d} = C_g[I(qd+1, d)]\))* For every \(d \ge 2\) when \(q \ge 3\), and for \(d \in \{2, 3\}\) when \(q = 2\) (in particular, uniformly for \(H_{q,2} = C_g[I(2q+1, 2)]\) at every cutoff \(q \ge 2\)), the substitution \(H_{q,d} = C_g[I(qd+1, d)]\) on \(n = g(qd+1)\) vertices is **strongly connected, positive tight** (\(w = p = \frac{1}{n}\mathbf{1}\)), **`QFree(q)`**, doubly \((d + qd + 1)\)-regular (\(\delta^\pm \ge 7\)), has **\(\operatorname{VC}(\mathcal{O}) = \operatorname{VC}(\mathcal{I}) = 2\)**, and has **zero private head pairs and zero private tail pairs** (every nonzero off-diagonal codegree is \(\ge 2\)), failing only primality.

**Proof.**
*(1)* In \(G_{q,k}\) (\(k \ge 4\)), every arc advances the first coordinate by \(+1 \pmod g\), so every closed walk has length a positive multiple of \(g = q + 1 > q\) (`QFree(q)`). Any two consecutive layer steps compose to the complete relation \(K_{k,k}\) (since for any \(a, c \in \mathbb{Z}_k\), there are \(k - 2 \ge 2\) intermediate \(b \notin \{a, c\}\)), so \(G_{q,k}\) is strong. For primality, let \(U \subseteq V\) be a module with \(|U| \ge 2\), and pick two distinct vertices \((r_1, a_1) \ne (r_2, a_2)\) in \(U\):
- If \(r_1 = r_2 = r\) (\(a_1 \ne a_2\)): if \((r - 1, a_1) \notin U\), it misses \((r, a_1) \in U\) and hits \((r, a_2) \in U\), contradicting modularity; symmetrically \((r - 1, a_2) \in U\). Iterating around the \(g\) layers forces \((s, a_1), (s, a_2) \in U\) for all \(s \in \mathbb{Z}_g\). Then for any \(s \in \mathbb{Z}_g\) and any \(c \notin \{a_1, a_2\}\), if \((s - 1, c) \notin U\), it hits \((s, a_1) \in U\) while missing \((s + 1, a_1) \in U\) (since \(g \ge 3 \implies s \not\equiv s + 1 \pmod g\)), contradicting modularity. Hence every \((s - 1, c)\) lies in \(U\), giving \(U = V\).
- If \(U\) has at most one vertex per layer, pick \((r_1, a_1), (r_2, a_2) \in U\) with \(r_1 \ne r_2\). Choose \(c \in \mathbb{Z}_k \setminus \{a_1\}\) such that \((r_1 - 1, c) \notin U\) (since \(|U \cap (\{r_1 - 1\} \times \mathbb{Z}_k)| \le 1\) and \(k - 1 \ge 3\), at least two such \(c\) exist!). Then \((r_1 - 1, c) \notin U\) sends to \((r_1, a_1) \in U\) and misses \((r_2, a_2) \in U\) (as \(r_2 \ne r_1\)), contradiction! Thus \(G_{q,k}\) is prime.

For VC-dimension: every row \(O_{(r,a)} = (\{r+1\} \times \mathbb{Z}_k) \setminus \{(r+1, a)\}\) lies inside a single layer \(L_{r+1}\). Any triple \(T\) meeting \(\ge 2\) layers misses `111`; any triple \(T \subseteq L_{r+1}\) sees only `000` (from rows outside \(L_r\)) and patterns of weight \(\ge 2\) (from rows in \(L_r\), each missing at most one element of \(L_{r+1}\)), so all three singleton patterns `100, 010, 001` are missing! Meanwhile \(\{(1, 0), (1, 1)\}\) is shattered by \((0, 2) \mapsto 11\), \((0, 1) \mapsto 10\), \((0, 0) \mapsto 01\), \((1, 0) \mapsto 00\), so \(\operatorname{VC}(\mathcal{O}) = 2\), and \(\operatorname{VC}(\mathcal{I}) = 2\) by reversal isomorphism. Finally, two columns in different layers have codegree \(0\), and two distinct columns \((r+1, b_1) \ne (r+1, b_2)\) in the same layer have common predecessors \(\{(r, a) : a \notin \{b_1, b_2\}\}\) of size \(k - 2 \ge 2\).

*(2)* Put \(m = qd + 1\) (\(d \ge 2\)). \(H_{q,d} = C_g[I(m, d)]\) is `QFree(q)` by projection, strong, non-prime (each layer \(L_r\) of size \(m\) is a proper module), and doubly regular of degree \(D = d + m = (q+1)d + 1\), with \(1 + q D = 1 + q(qd + d + 1) = (q+1)(qd+1) = n\), hence positive tight with uniform laws \(w = p = \frac{1}{n}\mathbf{1}\). Let us check codegrees of two distinct columns \(u, v\) with \(I_u \cap I_v \ne \varnothing\):
- If \(u, v \in L_r\) are in the same layer, all \(m \ge 5\) vertices of \(L_{r-1}\) send to both \(u\) and \(v\), so \(|I_u \cap I_v| \ge m \ge 5 \ge 2\).
- If \(u \in L_r\) and \(v \in L_s\) are in different layers with \(I_u \cap I_v \ne \varnothing\), a common predecessor \(x\) must hit both \(L_r\) and \(L_s\); since each row in \(L_t\) only hits \(L_t\) and \(L_{t+1}\), \(\{r, s\} = \{t, t + 1\}\), say \(u \in L_t\) and \(v \in L_{t+1}\), with \(I_u \cap I_v = I_{I(m,d)}(u) \subseteq L_t\) (because every vertex of \(L_t\) hits all of \(L_{t+1}\)), which has size **\(d \ge 2\)**!
Thus all nonzero off-diagonal codegrees are \(\ge 2\) in both \(H_{q,d}\) and \(H_{q,d}^{\mathrm{op}}\). Finally, let \(T \in \binom{V}{3}\):
- If \(T\) meets \(3\) distinct layers, every row hits at most \(2\) consecutive layers, so `111` is missing.
- If \(T = \{u_1, u_2, v\}\) has \(u_1, u_2 \in L_t\) and \(v \in L_s\) (\(s \ne t\)):
  - If \(s \not\in \{t - 1, t + 1\}\) (when \(g \ge 4\)): no row hits both \(L_t\) and \(L_s\), so `111` is missing.
  - If \(s = t + 1\): the only rows hitting both \(L_t\) and \(L_{t+1}\) are in \(L_t\) (which hit \(v\) completely), while rows in \(L_{t-1}\) hit \(\{u_1, u_2\}\) completely and miss \(v\); **no row in \(V\) hits \(u_1\) while missing both \(u_2\) and \(v\)** (rows in \(L_t\) hit \(v\); rows in \(L_{t-1}\) hit both \(u_1, u_2\); other rows miss \(u_1\)), so `100` and `010` are both missing!
  - If \(s = t - 1\): symmetrically, rows in \(L_{t-2}\) hit \(v\) and miss \(L_t\), rows in \(L_{t-1}\) hit \(\{u_1, u_2\}\) completely (and at most hit \(v\)), and rows in \(L_t\) miss \(v\); **no row hits \(\{u_1, v\}\) while missing \(u_2\)** (`101` is missing)!
- If \(T = \{a, b, c\} \subseteq L_t\) lies in a single layer (ordered clockwise on \(\mathbb{Z}_m\) with positive clockwise gaps \(g_1 + g_2 + g_3 = m = qd + 1\)): external rows contribute only `111` (from \(L_{t-1}\)) and `000` (from \(V \setminus (L_{t-1} \cup L_t)\)), so \(T\) is shattered in \(H_{q,d}\) if and only if internal rows of \(I(m, d)\) realize all six non-constant patterns `110, 011, 101, 100, 010, 001`. Realizing `110`, `011`, and `101` requires \(g_1 \le d - 1\), \(g_2 \le d - 1\), and \(g_3 \le d - 1\) (while realizing `010`, `001`, and `100` additionally requires \(g_i + g_j \ge d + 1\)). Summing \(g_1, g_2, g_3 \le d - 1\) requires \(qd + 1 = m \le 3d - 3 \iff (q - 3)d \le -4\). For every \(q \ge 3\) and \(d \ge 2\), \((q - 3)d \ge 0 > -4\), so no triple is shattered; for \(q = 2\), \(2d + 1 \le 3d - 3 \iff d \ge 4\), so no triple is shattered for \(d \in \{2, 3\}\) (whereas at \(q = 2, d = 4\), \(T = \{0, 3, 6\} \subseteq L_0\) in \(C_3[I(9, 4)]\) is shattered). Since pairs inside \(L_t\) are shattered in \(I(m, d)\), \(\operatorname{VC}(\mathcal{O}_{H_{q,d}}) = \operatorname{VC}(\mathcal{I}_{H_{q,d}}) = 2\) throughout the stated range (and in particular on \(H_{q,2} = C_{q+1}[I(2q+1, 2)]\) for every \(q \ge 2\)). \(\square\)

**Verdict on `DATG #104` Conjecture `B2`.** **PROVED** for all out-twin-free / induced-CH-safe `{111,110,101,011}`-free `QFree(q)` digraphs across all \(q \ge 2\) (Theorem 1.4, covering all canonical intervals \(I(qd+1, d)\) and short-span circular-arc models, and verified exhaustively on all prime positive-tight VC-dim-\(\le 2\) tournaments of order \(n \le 6\) and all tight `QFree(q)` circulants through \((q=2, d \le 6)\), \((q=3, d \le 5)\), \((q=4, d \le 3)\)); **SHARPLY BOUNDED** at all \(q \ge 2\) by the two infinite families \(G_{q,k}\) (\(k \ge 4\)) and \(H_{q,2}\) (Theorem 1.5), proving both `positive tight` and `prime` are individually necessary; **OPEN** in unrestricted generality when `{111,110,101,011}` occurs inside an inclusion-maximal row while `prime` and `positive tight` hold simultaneously.

---

## 2. Bilateral \(g\)-Set Erasure Stopping Sets and `DATG #104` Conjecture `A2`

Recall from `DATG #104 §A2` that for \(g = q + 1\), a subset \(S \subseteq V\) is **stopping** for \(D\) if \(|S \cap (\{i\} \cup O_i)| \ne 1\) for all \(i \in V\), and **bilaterally stopping** if it is stopping for both \(D\) and \(D^{\mathrm{op}}\) (\(|S \cap (\{i\} \cup O_i)| \ne 1\) and \(|S \cap (\{i\} \cup I_i)| \ne 1\) for all \(i \in V\)). In a `QFree(q)` digraph, every nonempty stopping set \(S\) satisfies \(|S| \ge g\), and at \(|S| = g\) induces a chordless directed \(g\)-cycle \(D[S] \cong C_g\) such that every outside vertex \(u \in V \setminus S\) satisfies \(|O_u \cap S| \ne 1\) and \(|I_u \cap S| \ne 1\).

> **`DATG #104` Conjecture `A2`.** *In a positive tight `QFree(q)` graph, every \(g\)-set stopping for both \(D\) and \(D^{\mathrm{op}}\) is a module.*

### Theorem 2.1 (Unconditional Proof of Conjecture `A2` at \(q = 2\))
*At \(q = 2\) (\(g = 3\)), Conjecture `A2` holds unconditionally: in every positive-tight `QFree(2)` digraph \(D\), every \(3\)-set \(S\) stopping for both \(D\) and \(D^{\mathrm{op}}\) is a module.*

**Proof.** Let \(w, p \in \Delta(V)\) with \(w > 0, p > 0\) satisfy \((I + 2A)w = \mathbf{1}\) and \((I + 2A^\top)p = \mathbf{1}\). Since \(D\) is `QFree(2)`, \(A + A^\top \le J - I\), so \(M + M^\top = 2I + 2(A + A^\top) \le 2J\) entrywise. Pairing with \(w > 0\) gives
\[
  1 = w^\top \mathbf{1} = w^\top M w = \frac{1}{2} w^\top (M + M^\top) w \le \frac{1}{2} w^\top (2J) w = (w^\top \mathbf{1})^2 = 1.
\]
Since \(w_x w_y > 0\) for every pair \((x, y)\), equality forces \(M + M^\top = 2J\), i.e. \(A + A^\top = J - I\): \(D\) is a **tournament**. Consequently, for every exterior vertex \(u \in V \setminus S\), every vertex of \(S\) (\(|S| = 3\)) is linked to \(u\) in exactly one direction, giving
\[
  |O_u \cap S| + |I_u \cap S| = 3.
\]
Bilateral stopping requires \(|O_u \cap S| \in \{0, 2, 3\}\) and \(|I_u \cap S| \in \{0, 2, 3\}\). The only pairs in \(\{0, 2, 3\}^2\) summing to \(3\) are \((3, 0)\) and \((0, 3)\). Thus every \(u \in V \setminus S\) either beats all of \(S\) or loses to all of \(S\), so \(S\) is a module. \(\square\)

---

For general \(q \ge 2\), positive-tight `QFree(q)` graphs with \(q \ge 3\) are sparse (non-tournaments), so exterior vertices with \(O_u \cap S = I_u \cap S = \varnothing\) exist (for instance, layers \(L_2, \dots, L_{q-1}\) in \(T_2 = C_g[C_g]\)). We establish the exact universal laws governing any bilateral stopping \(g\)-cycle.

### Theorem 2.2 (One-Sidedness, Short-Return Distance Law, Exterior Mass Conservation, and Small-Order Exact Minima)
*Let \(q \ge 2\), \(g = q + 1\), and let \(D = (V, A)\) be a `QFree(q)` digraph containing a bilaterally stopping \(g\)-set \(S = \{0, 1, \dots, q\}\) (\(0 \to 1 \to \dots \to q \to 0\) modulo \(g\)).*
1. *(One-sided exterior partition)* No vertex \(u \in V \setminus S\) has both \(O_u \cap S \ne \varnothing\) and \(I_u \cap S \ne \varnothing\). Thus \(V \setminus S = X_{\mathrm{out}} \sqcup X_{\mathrm{in}} \sqcup X_0\), where
   \[
     X_{\mathrm{out}} = \{u \notin S : |O_u \cap S| \ge 2,\ I_u \cap S = \varnothing\},\quad
     X_{\mathrm{in}} = \{v \notin S : |I_v \cap S| \ge 2,\ O_v \cap S = \varnothing\},\quad
     X_0 = \{z \notin S : O_z \cap S = I_z \cap S = \varnothing\}.
   \]
2. *(Exact short-return distance lower bound)* For every \(v \in X_{\mathrm{in}}\) and every \(u \in X_{\mathrm{out}}\), every directed walk from \(v\) to \(u\) in \(D\) has length
   \[
     \operatorname{dist}_D(v, u) \ge |I_v \cap S| + |O_u \cap S| - 3 \ge 1.
   \]
   This bound is sharp at \(|I_v \cap S| = |O_u \cap S| = 2\) (allowing a direct arc \(v \to u\) for every \(q \ge 3\)).
3. *(Exterior mass conservation and cyclic resolvent)* If \(M_D w = M_D^\top p = \mathbf{1}\) with \(w, p \in \Delta(V)\) and \(w, p > 0\), write \(W_U = w(U)\), \(P_U = p(U)\), \(\alpha_i = \sum_{v \in X_{\mathrm{in}} : i \to v} w_v\), and \(\beta_i = \sum_{u \in X_{\mathrm{out}} : u \to i} p_u\) (\(i \in S\)). Then:
   \[
     1 - W_S = \frac{q}{q + 1} \sum_{v \in X_{\mathrm{in}}} |I_v \cap S|\, w_v \iff W_{X_0} + W_{X_{\mathrm{out}}} = \sum_{v \in X_{\mathrm{in}}} \left(\frac{q\,|I_v \cap S|}{q + 1} - 1\right) w_v,
   \]
   \[
     1 - P_S = \frac{q}{q + 1} \sum_{u \in X_{\mathrm{out}}} |O_u \cap S|\, p_u \iff P_{X_0} + P_{X_{\mathrm{in}}} = \sum_{u \in X_{\mathrm{out}}} \left(\frac{q\,|O_u \cap S|}{q + 1} - 1\right) p_u,
   \]
   *(in particular, if \(V \ne S\), both \(X_{\mathrm{in}}\) and \(X_{\mathrm{out}}\) are nonempty)*, and for each \(i \in \mathbb{Z}_g\),
   \[
     \big(1 - (-q)^g\big) w_i = \frac{1 - (-q)^g}{g} - \sum_{k=0}^{g-1} (-q)^{k+1} \alpha_{i+k}.
   \]
4. *(Exhaustive small-order minima at \(q = 3\))* At \(q = 3\) (\(g = 4\)), there is no non-module bilateral stopping extension of \(C_4\) on \(n = 5\) vertices; on \(n = 6\) vertices, among all \(88\) `QFree(3)` realizations (up to \(S\)-symmetry), **uniquely one** graph \(G_6\) (\(I_5 \cap S = \{1, 3\}\), \(O_4 \cap S = \{0, 2\}\), \(5 \to 4\)) satisfies \(M^{-1}\mathbf{1} > 0\) and \(M^{-\top}\mathbf{1} > 0\), attaining signed mass \(B = \mathbf{1}^\top M^{-1}\mathbf{1} = \frac{21}{17} > 1\); and on \(n = 7\) vertices, among all \(12{,}801\) `QFree(3)` realizations, only \(7\) satisfy \(M^{-1}\mathbf{1} > 0\) and \(M^{-\top}\mathbf{1} > 0\), attaining minimum mass \(B = \frac{104}{83} > 1\).

**Proof.**
*(1)* Suppose \(u \notin S\) had \(A := I_u \cap S \ne \varnothing\) and \(B := O_u \cap S \ne \varnothing\). By bilateral stopping, \(|A| \ge 2\) and \(|B| \ge 2\). For any \(a \in A\) and \(b \in B\), \(a = b\) gives a \(2\)-cycle \(a \to u \to a\), impossible; for \(b \ne a\), let \(\delta = (b - a) \bmod g \in \{1, \dots, q\}\). Combining \(a \to u \to b\) with the cycle path \(b \to b + 1 \to \dots \to a\) of length \(g - \delta\) yields a closed walk of length \(2 + g - \delta = q + 3 - \delta\). By `QFree(q)`, \(q + 3 - \delta \ge q + 1 \implies \delta \in \{1, 2\}\). Picking distinct \(a_1 \ne a_2\) in \(A\) forces \(B \subseteq \{a_1 + 1, a_1 + 2\} \cap \{a_2 + 1, a_2 + 2\} \pmod g\), which has cardinality \(\le 1\) since \(g \ge 3\), contradicting \(|B| \ge 2\).

*(2)* Let \(v \in X_{\mathrm{in}}\) (\(|A| = r \ge 2\) for \(A = I_v \cap S\)) and \(u \in X_{\mathrm{out}}\) (\(|B| = s \ge 2\) for \(B = O_u \cap S\)), and suppose a directed walk from \(v\) to \(u\) has length \(\ell \ge 1\). Let \(m = \min_{a \in A, b \in B} ((a - b) \bmod g) \ge 0\). If \(m \ge 1\), then \(A \cap (B + \{0, 1, \dots, m - 1\}) = \varnothing\) in \(\mathbb{Z}_g\). Partitioning \(\mathbb{Z}_g \setminus B\) into cyclic gaps of positive lengths \(g_1, \dots, g_s \ge 1\) summing to \(g\), adding \(\{0, \dots, m - 1\}\) to \(B\) leaves \(\sum_{t=1}^s (g_t - m)_+\) uncovered elements; for \(m \ge 1\), at least \(s - 1\) gaps contribute \(0\) or the sum is maximized when \(s - 1\) gaps equal \(1\) and one gap equals \(g - s + 1\), giving \(r = |A| \le (g - s + 1 - m)_+ \implies m \le g + 1 - r - s = q + 2 - r - s\) (also valid when \(m = 0\) if \(r + s \ge q + 2\)). Choosing \((a, b) \in A \times B\) attaining \(m\) closes a walk \(a \to v \rightsquigarrow u \to b \to \dots \to a\) of length \(\ell + 2 + m \le \ell + q + 4 - r - s\). By `QFree(q)`, \(\ell + q + 4 - r - s \ge q + 1 \implies \ell \ge r + s - 3 \ge 1\). At \(q \ge 3\), choosing \(A = \{q-1, q\}\), \(B = \{1, 2\} \pmod g\) and \(v \to u\) gives \(\min((a - b) \bmod g) = (q - 1 - 2) \bmod g = q - 2\), closing walks of length \(\ge 1 + 1 + 1 + (q - 2) = q + 1 > q\).

*(3)* On \(S\), \((M_D w)_i = w_i + q w_{i+1} + q \alpha_i = 1\) for all \(i \in \mathbb{Z}_g\) (since \(O_i \setminus S \subseteq X_{\mathrm{in}}\) by part (1)). Summing over \(i \in S\) gives \((1 + q) W_S + q \sum_{v \in X_{\mathrm{in}}} |I_v \cap S| w_v = g = q + 1\); dividing by \(q + 1\) and using \(W_S + W_{X_0} + W_{X_{\mathrm{out}}} + W_{X_{\mathrm{in}}} = 1\) gives the primal mass law, and transposition gives the dual mass law. Iterating \(w_i = (1 - q \alpha_i) - q w_{i+1}\) around \(g\) steps gives \(w_i = \sum_{k=0}^{g-1} (-q)^k (1 - q \alpha_{i+k}) + (-q)^g w_i\), which simplifies via \(\sum_{k=0}^{g-1}(-q)^k = \frac{1 - (-q)^g}{1 + q}\) to the stated resolvent identity.

*(4)* If \(n = g + 1\), \(|V \setminus S| = 1\) contradicts \(X_{\mathrm{in}} \ne \varnothing\) and \(X_{\mathrm{out}} \ne \varnothing\) when positive tight. The exhaustive \(q = 3, n \in \{6, 7\}\) enumerations are verified directly in `Suite 3B` of `verify_carbon7.py`; on \(G_6\), \(M^{-1}\mathbf{1} = \frac{1}{17}(2, 5, 2, 5, 5, 2)^\top\) and \(M^{-\top}\mathbf{1} = \frac{1}{17}(5, 2, 5, 2, 2, 5)^\top\) sum to \(B = \frac{21}{17}\). \(\square\)

---

We next prove Conjecture `A2` across two major all-\(q\) regimes — \((q+1)\)-layer cyclic architectures and tight counting-boundary regular graphs — and then prove the soft-diagonal supercritical barrier showing why unrestricted Conjecture `A2` for \(q \ge 3\) is coupled to exterior CH bounds.

### Theorem 2.3 (Modularity of Bilateral Stopping \(g\)-Cycles in \((q+1)\)-Layer Cyclic Digraphs under Layerwise CH)
*Let \(q \ge 2\), \(g = q + 1\), and suppose \(V = L_0 \sqcup L_1 \sqcup \dots \sqcup L_q\) where \(L_0 = S \cong C_g\) is bilaterally stopping, every arc of \(D\) lies either inside some layer \(D[L_r]\) or from \(L_r\) to \(L_{r+1 \bmod g}\), and every exterior layer satisfies weighted CH: \(v_q(D[L_r]) \le 1\) for \(r = 1, \dots, q\). If \(D\) is positive tight (\(M_D w = M_D^\top p = \mathbf{1}\) with \(w, p > 0\) in \(\Delta(V)\)), then \(S \Rightarrow L_1\) and \(L_q \Rightarrow S\) are complete joins, so **\(S\) is a module**.*

**Proof.** Note \(v_q(D[L_0]) = v_q(C_g) = 1 \le 1\) as well, with unique dual \(\pi^{(0)} = \frac{1}{g}\mathbf{1}_{L_0} > 0\). For each \(r \in \{0, 1, \dots, q\}\), since \(v_q(D[L_r]) \le 1\), choose a dual probability law \(\pi^{(r)} \in \Delta(L_r)\) satisfying \(M_{D[L_r]}^\top \pi^{(r)} \le \mathbf{1}_{L_r}\). Pairing \(\pi^{(r)}\) against \((M_D w)|_{L_r} = \mathbf{1}_{L_r}\) (and writing \(W_r = w(L_r) > 0\)) yields
\[
  1 = (\pi^{(r)})^\top \mathbf{1}_{L_r}
    = (\pi^{(r)})^\top M_{D[L_r]} w|_{L_r} + q\,(\pi^{(r)})^\top A(L_r, L_{r+1}) w|_{L_{r+1}}
    \le W_r + q\,W_{r+1},
\]
because \((M_{D[L_r]}^\top \pi^{(r)})^\top w|_{L_r} \le \mathbf{1}_{L_r}^\top w|_{L_r} = W_r\) and every row of \(A(L_r, L_{r+1})\) is a \(\{0,1\}\)-vector so \(A(L_r, L_{r+1}) w|_{L_{r+1}} \le W_{r+1} \mathbf{1}_{L_r}\). Summing \(1 \le W_r + q W_{r+1}\) over \(r = 0, 1, \dots, q\) gives
\[
  q + 1 \le (1 + q) \sum_{r=0}^q W_r = q + 1.
\]
Thus every inequality binds! At \(r = 0\), \(\pi^{(0)} = \frac{1}{g}\mathbf{1}_S > 0\) and \(w|_{L_1} > 0\), so \(\frac{1}{g}\mathbf{1}_S^\top A(S, L_1) w|_{L_1} = W_1\) forces \(A_{s, v} = 1\) for **every** \(s \in S\) and **every** \(v \in L_1\) (\(S \Rightarrow L_1\) is complete). Applying the identical pairing to \(D^{\mathrm{op}}\) against \(M_D^\top p = \mathbf{1}\) with \(p|_{L_q} > 0\) and \(\pi^{(0)} = \frac{1}{g}\mathbf{1}_S > 0\) forces \(A_{u, s} = 1\) for **every** \(u \in L_q\) and **every** \(s \in S\) (\(L_q \Rightarrow S\) is complete). Since \(L_2, \dots, L_{q-1}\) have zero incidences with \(S\), \(S\) is a module. \(\square\)

### Theorem 2.4 (Counting-Boundary Doubly-Regular Exclusion and Tower Modularity through \(d \le q + 2\))
*Let \(q \ge 3\), \(g = q + 1\), and let \(D\) be a doubly \(d\)-regular `QFree(q)` digraph of tight order \(n = qd + 1\) satisfying two-sided two-ball tightness \(|H_2^+(x)| = |H_2^-(x)| = 2d\) for all \(x \in V\) (which holds **unconditionally** whenever \(d \le 5\) or \(q \ge 2d - 4\) by `DATG #106 Theorem 1` applied to \(D\) and \(D^{\mathrm{op}}\)). Let \(S \subseteq V\) be any bilaterally stopping \(g\)-set.*
1. *If \(2 \le d \le q + 1\), **no such \(S\) exists** (not even as a module).*
2. *If \(d = q + 2\) (\(n = (q + 1)^2 = g^2\)), **\(S\) must be a module** (and at \(q = 3, d = 5, n = 16\), every bilateral stopping \(4\)-set of a tight regular `QFree(3)` graph is a module unconditionally).*

**Proof.** Write \(S = \{0, 1, \dots, q\}\) (\(0 \to 1 \to \dots \to q \to 0\)). For each \(s \in S\), \(O_s = \{s + 1\} \sqcup A_s\) where \(A_s = O_s \cap X_{\mathrm{in}}\) has cardinality \(|A_s| = d - 1\). For every \(v \in A_s \subseteq X_{\mathrm{in}}\), Theorem 2.2(1) gives \(O_v \cap S = \varnothing\), so \(O(A_s) \cap S = \varnothing\). Since \(O_{s+1} = \{s + 2\} \sqcup A_{s+1}\), we have the disjoint union
\[
  H_2(s) = \{s + 1, s + 2\} \sqcup \big(A_s \cup A_{s+1} \cup O(A_s)\big),
\]
so \(|H_2(s)| = 2d\) forces
\[
  \big|A_s \cup A_{s+1} \cup O(A_s)\big| = 2d - 2. \tag{2.1}
\]

*(1)* Suppose \(2 \le d \le q + 1\). Then \(1 \le |A_s| = d - 1 \le q\). Because \(D\) is `QFree(q)`, every induced subgraph of order \(\le q\) is **acyclic**, so \(D[A_s]\) has a sink \(v^* \in A_s\) (\(O_{v^*} \cap A_s = \varnothing\)). Since \(d^+(v^*) = d\) and \(O_{v^*} \cap (S \cup A_s) = \varnothing\), we get
\[
  \big|A_s \cup A_{s+1} \cup O(A_s)\big| \ge |A_s \sqcup O_{v^*}| = (d - 1) + d = 2d - 1 > 2d - 2,
\]
contradicting (2.1).

*(2)* Suppose \(d = q + 2\), so \(|A_s| = d - 1 = q + 1 = g\) and \(2d - 2 = 2g\). If \(D[A_s]\) were acyclic, a sink \(v^* \in A_s\) would again give \(|A_s \sqcup O_{v^*}| = g + (g + 1) = 2g + 1 > 2g\), impossible. The only non-acyclic `QFree(q)` digraph of order \(g = q + 1\) is a chordless directed \(g\)-cycle, so \(D[A_s] \cong C_g\) (every \(v \in A_s\) has \(|O_v \cap A_s| = 1\) and \(|O_v \setminus A_s| = d - 1 = g\)). For any fixed \(v_0 \in A_s\), \(|A_s \sqcup (O_{v_0} \setminus A_s)| = g + g = 2g\) already exhausts the bound (2.1)! Consequently, putting \(B_s := O_{v_0} \setminus A_s\) (\(|B_s| = g\)):
- Every \(v \in A_s\) must satisfy \(O_v \setminus A_s = B_s\) (so \(A_s \Rightarrow B_s\) is a complete \(g \times g\) join), and
- \(A_{s+1} \subseteq A_s \sqcup B_s\).

Could \(A_{s+1} \cap B_s \ne \varnothing\)? Pick any \(w \in A_{s+1} \cap B_s\). Since \(w \in B_s\), \(w\) already receives \(g\) arcs from \(A_s \subseteq X_{\mathrm{in}}\). Since \(w \in A_{s+1} \subseteq X_{\mathrm{in}}\) and \(S\) is bilaterally stopping, \(w\) must also receive **at least \(2\)** arcs from \(S\) (\(|I_w \cap S| \ge 2\)). Because \(S \cap A_s = \varnothing\),
\[
  d^-(w) \ge |I_w \cap A_s| + |I_w \cap S| \ge g + 2 = q + 3 > q + 2 = d = d^-(w),
\]
a contradiction! Therefore \(A_{s+1} \cap B_s = \varnothing\), so \(A_{s+1} \subseteq A_s\); since \(|A_{s+1}| = g = |A_s|\), \(A_{s+1} = A_s\) for every \(s \in S\). Because every vertex in \(X_{\mathrm{in}}\) receives at least two arcs from \(S\), \(X_{\mathrm{in}} = \bigcup_{s \in S} A_s = A_0\), and \(S \Rightarrow X_{\mathrm{in}}\) is a complete join. Applying the identical argument to \(D^{\mathrm{op}}\) (which is likewise doubly \(d\)-regular of order \(qd + 1\) with \(|H_2^-(x)| = 2d\)) proves that \(X_{\mathrm{out}} \Rightarrow S\) is also a complete join. Since \(X_0\) has no arcs to or from \(S\), \(S\) is a module. \(\square\)

### Theorem 2.5 (Soft-Diagonal Supercritical Barrier for Conjecture `A2` at \(q \ge 3\))
*For every integer \(q \ge 3\) (\(g = q + 1 \ge 4\)), consider the `QFree(q)` digraph \(D_q\) on \(V = L_0 \sqcup L_1 \sqcup \dots \sqcup L_q\) (\(n = g^2\), \(D_q[L_r] \cong C_g\)) obtained from \(T_2 = C_g[C_g]\) by deleting one \(\mathbb{Z}_g\)-orbit of \(g\) cross-arcs between \(S = L_0\) and \(L_1\) (so each \(s_i \in S\) sends to \(q = g - 1 \ge 2\) vertices of \(L_1\), and each \(v \in L_1\) has \(|I_v \cap S| = q \in [2, g - 1]\)). Then \(S\) is bilaterally stopping in \(D_q\) and **not** a module, and there exists a unique rational diagonal multiplier \(d_2 = d_2(q) > 1\) (corresponding to effective layer-2 game value \(\gamma_2 = \frac{d_2 + q}{g} > 1\)) such that the soft-diagonal matrix \(M^{(d_2)} = \operatorname{diag}(\delta) + q A_{D_q}\) (with \(\delta_x = 1\) for \(x \notin L_2\) and \(\delta_x = d_2\) for \(x \in L_2\)) admits strictly positive probability laws \(w, p \in \Delta(V)\) (\(w > 0, p > 0\)) satisfying*
\[
  M^{(d_2)} w = \mathbf{1} \qquad \text{and} \qquad \big(M^{(d_2)}\big)^\top p = \mathbf{1}.
\]

**Proof.** \(D_q\) is a subgraph of \(T_2\), hence `QFree(q)`, and every vertex \(v \in L_1\) has \(|I_v \cap S| = q \ge 2\) (since \(q \ge 3\)) and \(q < g\) (non-module), while \(|O_u \cap S| = g\) on \(L_q\) and \(0\) elsewhere. By \(\mathbb{Z}_g\)-symmetry on each layer \(L_r\), set \(w_x = W_r / g\) and \(p_x = P_r / g\) for \(x \in L_r\). The \(n \times n\) systems \(M^{(d_2)} w = \mathbf{1}\) and \((M^{(d_2)})^\top p = \mathbf{1}\) with \(\sum_{r=0}^q W_r = \sum_{r=0}^q P_r = 1\) reduce exactly to:
\[
  W_0 + \frac{q^2}{g} W_1 = 1,\qquad W_1 + q W_2 = 1,\qquad \gamma_2 W_2 + q W_3 = 1,\qquad W_t + q W_{t+1} = 1 \ \ (3 \le t \le q),
\]
and on the dual side:
\[
  P_0 + q P_q = 1,\qquad P_1 + \frac{q^2}{g} P_0 = 1,\qquad \gamma_2 P_2 + q P_1 = 1,\qquad P_t + q P_{t-1} = 1 \ \ (3 \le t \le q),
\]
where \(\gamma_2 = \frac{d_2 + q}{g}\) (for \(q = 3\), the range \(3 \le t \le q\) consists of the single equation \(W_3 + 3 W_0 = 1\), respectively \(P_3 + 3 P_2 = 1\)). Set \(\delta_r = W_r - \frac{1}{g}\) (\(0 \le r \le q\)), so \(\sum_{r=0}^q \delta_r = 0\):
- \(\delta_t = (-q)^{q+1-t} \delta_0\) for \(t = 3, \dots, q + 1\), whose sum over \(t = 3, \dots, q\) plus \(t = q + 1\) (\(r = 0\)) is
  \[
    \delta_0 + \sum_{t=3}^q (-q)^{q+1-t} \delta_0 = \delta_0 \sum_{j=0}^{q-2} (-q)^j = \frac{1 - (-q)^{q-1}}{g} \delta_0.
  \]
- From \(W_1 + q W_2 = 1\), \(\delta_1 + q \delta_2 = 0 \implies \delta_2 = -\frac{1}{q}\delta_1\), so \(\delta_1 + \delta_2 = \frac{q - 1}{q} \delta_1\).
- From \(W_0 + \frac{q^2}{g} W_1 = 1\),
  \[
    \left(\frac{1}{g} + \delta_0\right) + \frac{q^2}{g}\left(\frac{1}{g} + \delta_1\right) = 1 \iff \delta_0 + \frac{q^2}{g}\delta_1 = 1 - \frac{g + q^2}{g^2} = \frac{q}{g^2} \implies \delta_1 = \frac{1}{q g} - \frac{g}{q^2}\delta_0.
  \]
- Substituting into \(0 = (\delta_1 + \delta_2) + (\delta_0 + \sum_{t=3}^q \delta_t)\) gives
  \[
    \frac{q - 1}{q}\left(\frac{1}{q g} - \frac{g}{q^2}\delta_0\right) + \frac{1 - (-q)^{q-1}}{g}\delta_0 = 0
    \iff \left[\frac{(q - 1)g^2 - q^3\big(1 - (-q)^{q-1}\big)}{q^3 g}\right] \delta_0 = \frac{q - 1}{q^2 g}.
  \]
For every \(q \ge 3\), put \(D_q^* := (q - 1)g^2 - q^3(1 - (-q)^{q-1}) = (q - 1)(q + 1)^2 - q^3 + (-1)^{q-1} q^{q+2}\). Since \(q^{q+2} \ge 3^5 = 243 > |(q-1)(q+1)^2 - q^3| = |q^2 - q - 1|\), \(D_q^* \ne 0\) and
\[
  |\delta_0| = \frac{q(q - 1)}{|D_q^*|} \le \frac{q(q - 1)}{q^{q+2} - q^3} = \frac{q - 1}{q^2(q^{q-1} - 1)} < \frac{1}{q^{q}}.
\]
Consequently, for every \(q \ge 3\):
- \(|\delta_t| = q^{q+1-t}|\delta_0| \le q^{q-2}|\delta_0| < \frac{1}{q^2} < \frac{1}{g}\), so \(W_t = \frac{1}{g} + \delta_t > 0\) for all \(t \in \{0, 3, 4, \dots, q\}\);
- \(\delta_1 = \frac{1}{q g} - \frac{g}{q^2}\delta_0 > \frac{1}{q g} - \frac{g}{q^{q+2}} > 0\), so \(W_1 > \frac{1}{g} > 0\), and \(W_2 = \frac{1}{g} - \frac{1}{q}\delta_1 = \frac{1}{g} - \frac{1}{q^2 g} + \frac{g}{q^3}\delta_0 > \frac{q^2 - 1}{q^2 g} - \frac{g}{q^{q+3}} > 0\);
- Summing all \(g\) primal equations gives \(g - \frac{q}{g} W_1 + (\gamma_2 - 1) W_2 = g\), so
  \[
    \gamma_2 = 1 + \frac{q W_1}{g W_2} > 1 \implies d_2 = g \gamma_2 - q = 1 + \frac{q W_1}{W_2} > 1.
  \]
- On the dual side, set \(\eta_r = P_r - \frac{1}{g}\) (\(0 \le r \le q\)). From \(P_0 + q P_q = 1\) and \(P_t + q P_{t-1} = 1\) (\(3 \le t \le q\)), backward substitution from \(\eta_0\) yields \(\eta_t = (-q)^{-(q + 1 - t)} \eta_0\) for all \(2 \le t \le q\), while \(P_1 + \frac{q^2}{g} P_0 = 1\) gives \(\eta_1 = \frac{q}{g^2} - \frac{q^2}{g}\eta_0\). Imposing \(\sum_{r=0}^q \eta_r = 0\) gives
  \[
    \left(\frac{q^2}{g} - \sum_{j=0}^{q-1} (-q)^{-j}\right) \eta_0 = \frac{q}{g^2}.
  \]
  Since \(\sum_{j=0}^{q-1}(-q)^{-j} = \frac{1 - (-q)^{-q}}{1 + 1/q} = \frac{q(1 - (-q)^{-q})}{g} \le \frac{q(1 + q^{-3})}{g}\) and \(\frac{q^2}{g} - \frac{q(1 + q^{-3})}{g} = \frac{q(q - 1 - q^{-3})}{g} \ge \frac{q}{g}\) for all \(q \ge 3\), we obtain
  \[
    0 < \eta_0 \le \frac{q / g^2}{q / g} = \frac{1}{g} \cdot \frac{1}{q - 1 - q^{-3}} < \frac{1}{g} \quad (\forall q \ge 3)!
  \]
  In fact, for \(q \ge 3\), \(q - 1 - q^{-3} \ge 2 - \frac{1}{27} = \frac{53}{27}\), so \(0 < \eta_0 \le \frac{27}{53 g}\). Then:
  - \(P_0 = \frac{1}{g} + \eta_0 > \frac{1}{g} > 0\);
  - For \(2 \le t \le q\), \(|\eta_t| \le \frac{1}{q}\eta_0 \le \frac{9}{53 g} < \frac{1}{g}\), so \(P_t = \frac{1}{g} + \eta_t > 0\);
  - For \(t = 1\): \(P_1 = 1 - \frac{q^2}{g}\left(\frac{1}{g} + \eta_0\right) = \frac{2q + 1}{g^2} - \frac{q^2}{g}\eta_0\). Using the exact formula \(\eta_0 = \frac{q / g^2}{\frac{q^2 - q(1 - (-q)^{-q})}{g}} = \frac{1}{g\big(q - 1 + (-q)^{1-q}\big)}\), we get
    \[
      \frac{q^2}{g}\eta_0 = \frac{q^2}{g^2\big(q - 1 + (-q)^{1-q}\big)}.
    \]
    For \(q \ge 3\), \((2q + 1)\big(q - 1 + (-q)^{1-q}\big) - q^2 = q^2 - q - 1 + (2q + 1)(-q)^{1-q} \ge (9 - 3 - 1) - \frac{7}{9} = \frac{38}{9} > 0\), so **\(P_1 > 0\) strictly for every \(q \ge 3\)**!
  Finally, since \(\mathbf{1}^\top w = 1\) and \(M^{(d_2)} w = \mathbf{1}\), pairing gives \(\sum_{r=0}^q P_r = p^\top \mathbf{1} = p^\top M^{(d_2)} w = \mathbf{1}^\top w = 1\), so \((M^{(d_2)})^\top p = \mathbf{1}\) automatically holds at the same \(\gamma_2\)! \(\square\)

**Verdict on `DATG #104` Conjecture `A2`.** **PROVED UNCONDITIONALLY** at \(q = 2\) (Theorem 2.1), on all \((q+1)\)-layer cyclic `QFree(q)` digraphs whose exterior layers satisfy weighted CH (Theorem 2.3), and on all tight-order doubly \(d\)-regular `QFree(q)` digraphs with \(|H_2^\pm| = 2d\) through \(d \le q + 2\) (Theorem 2.4; unconditional for \(d \le 5\) or \(q \ge 2d - 4\)); **COUPLED TO EXTERIOR CH** for \(q \ge 3\) by Theorem 2.5 (any supercritical exterior layer diagonal \(d_2 > 1\) yields an explicit counterexample); **OPEN** for general unstructured `QFree(q)` digraphs at \(q \ge 3\).

---

## 3. Group-Free Directed Freiman–Plünnecke Structure Theory and Constructive Sink-Chain Fiber-SOS Certificates

### 3.1. Zero-Excess Group-Free Directed Freiman–Plünnecke Propagation without \(n = qd + 1\)

In `DATG #106 §2.6`, assuming tight order \(n = qd + 1\), \(|H_2(x)| = 2d\), and acyclic first layers \(D[O_x]\), saturation at \(n = qd + 1\) was used to conclude \(H_q(x) = V \setminus \{x\}\) and hence disjointness of the \(q\) shells \(O_x, O_{f(x)}, \dots, O_{f^{q-1}(x)}\). Without \(n = qd + 1\), saturation fails completely (for instance on \(I(n, d)\) with \(n \gg qd + 1\) or \(C_m[E_d]\) with \(m \gg q + 1\)). Nevertheless, we prove by an **absorbing-ball short-return contradiction** at the minimum collision gap that **zero 2-step doubling excess \(|H_2(x)| \le 2d\) alone propagates exact linear ball growth \(|H_j(x)| = jd\) through all radii \(1 \le j \le q\) on any strong `QFree(q)` digraph of arbitrary order \(n\) and arbitrary degree \(d\)**!

### Theorem 3.1 (Group-Free Zero-Excess Directed Freiman–Plünnecke Theorem)
*Let \(q \ge 2\), \(d \ge 1\), and let \(D = (V, A)\) be any strongly connected `QFree(q)` digraph of arbitrary order \(n\) with \(\delta^+(D) \ge d\) such that every first layer \(D[O_x]\) (\(x \in V\)) is acyclic (which holds automatically whenever \(\Delta^+(D) \le q\)) and \(|H_2(x)| \le 2d\) for every \(x \in V\). For each \(x \in V\), choose any sink \(f(x) \in O_x\) of \(D[O_x]\). Then:*
1. *\(D\) is \(d\)-out-regular (\(|O_x| = d\) for all \(x \in V\)), \(|H_2(x)| = 2d\), \(O_x \cap O_{f(x)} = \varnothing\), and*
   \[
     O(O_x) \subseteq O_x \sqcup O_{f(x)} \qquad (\forall x \in V).
   \]
   *Moreover, every sink \(s'\) of \(D[O_x]\) satisfies \(O_{s'} = O_{f(x)}\) (all sinks of \(D[O_x]\) are out-twins).*
2. *For every \(x \in V\) and every \(j \ge 1\), \(H_j(x) = \bigcup_{r=0}^{j-1} O_{f^r(x)}\).*
3. *For every \(x \in V\), the \(q\) sets \(O_x, O_{f(x)}, O_{f^2(x)}, \dots, O_{f^{q-1}(x)}\) are **pairwise disjoint**, so*
   \[
     H_j(x) = \bigsqcup_{r=0}^{j-1} O_{f^r(x)} \quad \text{and} \quad |H_j(x)| = j d \qquad (\forall x \in V,\ \forall 1 \le j \le q).
   \]
   *In particular, \(n \ge qd + 1\) unconditionally.*
4. *(Quantitative branching upper bound for positive 2-step excess)* More generally, on any \(d\)-out-regular digraph where every \(x \in V\) admits \(f(x) \in O_x\) with \(|H_2(x) \setminus (O_x \cup O_{f(x)})| \le t\) (\(t \ge 0\)), one has \(|H_j(x)| \le j d + t \sum_{r=0}^{j-2} (j - 1 - r)\, d^r\) for all \(j \ge 2\) (recovering \(|H_j(x)| \le jd\) at \(t = 0\)).

**Proof.**
*(1)* For each \(x \in V\), since \(f(x) \in O_x\) is a sink of \(D[O_x]\), \(O_{f(x)} \cap O_x = \varnothing\). Thus
\[
  2d \ge |H_2(x)| = |O_x \cup O(O_x)| \ge |O_x \sqcup O_{f(x)}| = d_x^+ + d_{f(x)}^+ \ge d + d = 2d.
\]
Equality forces \(d_x^+ = d\) for every \(x \in V\), \(|H_2(x)| = 2d\), and \(H_2(x) = O_x \sqcup O_{f(x)}\), whence \(O(O_x) \subseteq O_x \sqcup O_{f(x)}\). If \(s' \in O_x\) is any sink of \(D[O_x]\), then \(O_{s'} \subseteq O(O_x) \subseteq O_x \sqcup O_{f(x)}\) and \(O_{s'} \cap O_x = \varnothing\), so \(O_{s'} \subseteq O_{f(x)}\); since \(|O_{s'}| = d = |O_{f(x)}|\), \(O_{s'} = O_{f(x)}\).

*(2)* Induct on \(j \ge 1\). At \(j = 1\), \(H_1(x) = O_x\). Assuming \(H_j(x) = \bigcup_{r=0}^{j-1} O_{f^r(x)}\), part (1) gives
\[
  H_{j+1}(x) = O_x \cup O\big(H_j(x)\big) = O_x \cup \bigcup_{r=0}^{j-1} O\big(O_{f^r(x)}\big) \subseteq O_x \cup \bigcup_{r=0}^{j-1} \big(O_{f^r(x)} \cup O_{f^{r+1}(x)}\big) = \bigcup_{r=0}^j O_{f^r(x)}.
\]
Conversely, for \(0 \le r \le j\), \(x \to f(x) \to \dots \to f^r(x)\) is a walk of length \(r\), so every \(y \in O_{f^r(x)}\) is reached from \(x\) in \(r + 1 \le j + 1\) steps, giving \(\bigcup_{r=0}^j O_{f^r(x)} \subseteq H_{j+1}(x)\).

*(3)* Suppose for contradiction that for some \(z \in V\) and some \(0 \le s < s + t \le q - 1\) (\(1 \le t \le q - 1\)), \(O_{f^s(z)} \cap O_{f^{s+t}(z)} \ne \varnothing\). Putting \(x_0 = f^s(z)\) gives \(O_{x_0} \cap O_{f^t(x_0)} \ne \varnothing\). Let \(t \in \{1, \dots, q - 1\}\) be the **smallest** positive integer across **all** vertices \(x \in V\) for which there exists \(x \in V\) with \(O_x \cap O_{f^t(x)} \ne \varnothing\). By part (1), \(O_x \cap O_{f(x)} = \varnothing\) for every \(x \in V\), so \(2 \le t \le q - 1\).

Fix \(x \in V\) with \(W := O_x \cap O_{f^t(x)} \ne \varnothing\). Since \(W \subseteq O_x\) is nonempty and \(D[O_x]\) is acyclic, the induced subgraph \(D[W]\) is acyclic and therefore possesses a sink \(y \in W\), meaning
\[
  O_y \cap O_x \cap O_{f^t(x)} = \varnothing. \tag{3.1}
\]
Since \(y \in O_x\), part (1) at \(x\) gives \(O_y \subseteq O_x \sqcup O_{f(x)}\). Since \(y \in O_{f^t(x)}\), part (1) at \(f^t(x)\) gives \(O_y \subseteq O_{f^t(x)} \sqcup O_{f^{t+1}(x)}\). Intersecting these two inclusions and expanding gives
\[
  O_y \subseteq (O_x \cap O_{f^t(x)}) \cup (O_x \cap O_{f^{t+1}(x)}) \cup (O_{f(x)} \cap O_{f^t(x)}) \cup (O_{f(x)} \cap O_{f^{t+1}(x)}).
\]
Now inspect the first and third terms on the right:
- \(O_y \cap (O_x \cap O_{f^t(x)}) = \varnothing\) by (3.1);
- \(O_{f(x)} \cap O_{f^t(x)} = O_{x'} \cap O_{f^{t-1}(x')} = \varnothing\) for \(x' = f(x)\), by **global minimality of \(t\)** (since \(1 \le t - 1 < t\))!

Consequently, \(O_y \subseteq (O_x \cap O_{f^{t+1}(x)}) \cup (O_{f(x)} \cap O_{f^{t+1}(x)}) \subseteq O_{f^{t+1}(x)}\). Since \(|O_y| = d = |O_{f^{t+1}(x)}|\), we obtain **\(O_y = O_{f^{t+1}(x)}\)**, and therefore
\[
  O_{f^{t+1}(x)} = O_y \subseteq O_x \sqcup O_{f(x)} \subseteq H_{t+1}(x).
\]
By part (2), \(H_{t+1}(x) = \bigcup_{r=0}^t O_{f^r(x)}\) now satisfies
\[
  O\big(H_{t+1}(x)\big) = \bigcup_{r=0}^t O\big(O_{f^r(x)}\big) \subseteq \bigcup_{r=0}^t \big(O_{f^r(x)} \cup O_{f^{r+1}(x)}\big) = H_{t+1}(x) \cup O_{f^{t+1}(x)} = H_{t+1}(x).
\]
Thus \(H_{t+1}(x)\) is a nonempty out-closed subset of \(V\). Because \(D\) is strongly connected, \(H_{t+1}(x) = V\). In particular \(x \in H_{t+1}(x)\), giving a positive closed walk from \(x\) to \(x\) of length \(\le t + 1 \le (q - 1) + 1 = q\), contradicting `QFree(q)`! Hence \(O_x, O_{f(x)}, \dots, O_{f^{q-1}(x)}\) are pairwise disjoint, \(|H_j(x)| = jd\) for \(1 \le j \le q\), and since \(x \notin H_q(x)\), \(n \ge 1 + |H_q(x)| = qd + 1\).

*(4)* Write \(E(z) = H_2(z) \setminus (O_z \cup O_{f(z)})\) (\(|E(z)| \le t\)), so \(O(O_z) \subseteq O_z \cup O_{f(z)} \cup E(z)\) for every \(z \in V\). We prove by induction on \(j \ge 2\) that for every \(x \in V\),
\[
  H_j(x) \subseteq O_x \cup H_{j-1}\big(f(x)\big) \cup \bigcup_{r=0}^{j-2} O^r\big(E(x)\big), \tag{3.2}
\]
where \(O^0(U) = U\) and \(O^{r+1}(U) = O(O^r(U))\). At \(j = 2\), \(H_2(x) \subseteq O_x \cup O_{f(x)} \cup E(x) = O_x \cup H_1(f(x)) \cup O^0(E(x))\). Assuming (3.2) holds at \(j \ge 2\), applying the exact identity \(H_{j+1}(x) = O_x \cup O(H_j(x))\) gives
\[
  H_{j+1}(x) \subseteq O_x \cup O(O_x) \cup O\big(H_{j-1}(f(x))\big) \cup \bigcup_{r=1}^{j-1} O^r\big(E(x)\big).
\]
Substituting \(O(O_x) \subseteq O_x \cup O_{f(x)} \cup O^0(E(x))\) and \(O_{f(x)} \cup O(H_{j-1}(f(x))) = H_j(f(x))\) yields
\[
  H_{j+1}(x) \subseteq O_x \cup H_j\big(f(x)\big) \cup \bigcup_{r=0}^{j-1} O^r\big(E(x)\big),
\]
completing the induction. Putting \(M_j := \max_{x \in V} |H_j(x)|\) (with \(M_1 = d\)) and taking cardinalities in (3.2) yields \(M_j \le d + M_{j-1} + t \sum_{r=0}^{j-2} d^r\) for all \(j \ge 2\). Summing from \(2\) to \(j\) gives
\[
  |H_j(x)| \le M_j \le j d + t \sum_{r=0}^{j-2} (j - 1 - r)\, d^r \qquad (\forall j \ge 2,\ \forall x \in V),
\]
which reduces to \(|H_j(x)| \le jd\) at \(t = 0\). \(\square\)

---

### 3.2. Constructive Sink-Chain Fiber-SOS Certificate (`Certificate GF`), Equality Rigidity, and Strict All-\(q\) Separation

We now turn the group-free sink-chain decomposition into a **constructive, coordinate-free weighted all-\(q\) CH certificate** valid even when no circular order exists, \(|H_2(x)| > 2d\), and no selector \(f(x) \in O_x\) is a permutation.

Fix any `QFree(q)` digraph \(D = (V, A)\) (\(q \ge 2\)) with no sink (if \(D\) has a sink \(s\), \(p = e_s\) certifies \(v_q(D) \le 1\) immediately), and choose any successor map \(f : V \to V\) satisfying \(f(x) \in O_x\) for all \(x \in V\). Let \(P_f\) be the \(n \times n\) row-stochastic matrix \((P_f)_{xy} = \mathbf{1}[y = f(x)]\), and put
\[
  S_f := I + \sum_{t=0}^{q-2} P_f^t = 2I + \sum_{t=1}^{q-2} P_f^t, \qquad
  m_f(x, y) := \sum_{t=0}^{q-2} \mathbf{1}\big[y \in O_{f^t(x)}\big] = \sum_{t=0}^{q-2} (P_f^t A)_{xy},
\]
\[
  R_{xy}^{(f)} := \mathbf{1}\big[y \notin \{x\} \sqcup I_x\big] \cdot \big(1 - m_f(x, y)\big) \qquad (x, y \in V).
\]
Write \(\operatorname{Sym}(X) = \frac{1}{2}(X + X^\top)\).

### Theorem 3.2 (Group-Free Sink-Chain Matrix Identity and Fiber-SOS Certificate `Certificate GF`)
*Let \(q \ge 2\), let \(D = (V, A)\) be any sinkless `QFree(q)` digraph, and let \(f : V \to V\) satisfy \(f(x) \in O_x\) for all \(x \in V\).*
1. *(Exact quadratic identity)* Define the symmetric rational matrix
   \[
     \mathcal{K}_f := \sum_{t=1}^{q-2} \operatorname{Sym}(I - P_f^t) + q\,\operatorname{Sym}\big(R^{(f)}\big).
   \]
   *Then for every vector \(w \in \mathbb{R}^V\),*
   \[
     q\,(\mathbf{1}^\top w)^2 - w^\top S_f M_D w = w^\top \mathcal{K}_f w. \tag{GF-2}
   \]
   *In particular, whenever \(\mathcal{K}_f\) is copositive on \(\mathbb{R}_{\ge 0}^V\) — and a fortiori whenever \(\mathcal{K}_f = P + N\) admits a doubly-nonnegative decomposition with \(P \succeq 0\) and entrywise \(N \ge 0\) — one has \(v_q(D) \le 1\).*
2. *(Exact Fiber Sum-of-Squares Decomposition)* For every \(t \in \{1, \dots, q - 2\}\) and every \(w \in \mathbb{R}^V\), partitioning \(V\) into preimage fibers \(F_t(v) := \{y \in V : f^t(y) = v\}\) gives the exact algebraic identity
   \[
     w^\top \operatorname{Sym}(I - P_f^t) w + \sum_{v \in V} \ \sum_{\{y_1, y_2\} \in \binom{F_t(v)}{2}} 2 w_{y_1} w_{y_2}
     \equiv \frac{1}{2} \sum_{v \in V} \left(w_v - \sum_{y \in F_t(v)} w_y\right)^2 \ge 0. \tag{GF-SOS}
   \]
   *Consequently, put \(c_f(y_1, y_2) := \big|\{t \in \{1, \dots, q - 2\} : f^t(y_1) = f^t(y_2)\}\big|\) for \(y_1 \ne y_2\). Whenever*
   \[
     q\,\big(R_{y_1, y_2}^{(f)} + R_{y_2, y_1}^{(f)}\big) \ge 2\,c_f(y_1, y_2) \qquad (\forall y_1 \ne y_2 \in V), \tag{GF-Crit}
   \]
   *\(\mathcal{K}_f = P_f^{\mathrm{SOS}} + N_f^{\mathrm{rem}}\) decomposes explicitly into the rank-1 sum of squares \(P_f^{\mathrm{SOS}} = \frac{1}{2}\sum_{t=1}^{q-2}\sum_{v \in V} (e_v - \sum_{y \in F_t(v)} e_y)(e_v - \sum_{y \in F_t(v)} e_y)^\top \succeq 0\) plus the entrywise nonnegative hollow symmetric matrix \((N_f^{\mathrm{rem}})_{y_1, y_2} = \frac{q}{2}(R_{y_1, y_2}^{(f)} + R_{y_2, y_1}^{(f)}) - c_f(y_1, y_2) \ge 0\), certifying **\(v_q(D) \le 1\)**.*

**Proof.**
*(1)* For any \(x \in V\) and \(t \in \{0, \dots, q - 2\}\), every \(y \in O_{f^t(x)}\) is reached from \(x\) by the walk \(x \to f(x) \to \dots \to f^t(x) \to y\) of length \(t + 1 \le q - 1\). Since \(D\) is `QFree(q)`, \(O_{f^t(x)} \cap (\{x\} \sqcup I_x) = \varnothing\). Hence \(m_f(x, y) = 0\) whenever \(y = x\) or \(y \in I_x\) (\(A^\top_{xy} = 1\)). It follows that for all \(x, y \in V\),
\[
  R_{xy}^{(f)} = \mathbf{1}[y \ne x]\big(1 - A^\top_{xy} - m_f(x, y)\big) = (J - I)_{xy} - A^\top_{xy} - \sum_{t=0}^{q-2} (P_f^t A)_{xy},
\]
since at \(y \in I_x\), \(1 - 1 - 0 = 0 = R_{xy}^{(f)}\), and at \(y \notin \{x\} \sqcup I_x\), \(1 - 0 - m_f(x, y) = R_{xy}^{(f)}\). Expanding \(S_f M_D = \big(2I + \sum_{t=1}^{q-2} P_f^t\big)(I + qA)\) gives
\[
  qJ - S_f M_D = qI + q(J - I) - 2I - \sum_{t=1}^{q-2} P_f^t - qA - q\sum_{t=0}^{q-2} P_f^t A
               = \sum_{t=1}^{q-2} (I - P_f^t) + q\big((J - I) - A^\top - \sum_{t=0}^{q-2} P_f^t A\big) + q(A^\top - A).
\]
Since \(A^\top - A\) is skew-symmetric, \(\operatorname{Sym}(qJ - S_f M_D) = \mathcal{K}_f\), proving `(GF-2)`. If \(\mathcal{K}_f\) is copositive and \(w \in \Delta(V)\), every row of \(S_f\) is nonnegative with row sum \(2 + (q - 2) = q\), so
\[
  q \ge w^\top S_f M_D w \ge \big(w^\top S_f \mathbf{1}\big) \min_{z \in V} (M_D w)_z = q \min_{z \in V} (M_D w)_z \implies \min_{z \in V} (M_D w)_z \le 1.
\]

*(2)* Fix \(t \in \{1, \dots, q - 2\}\). Since \(V = \bigsqcup_{v \in V} F_t(v)\), we have \(w^\top w = \sum_{v \in V} w_v^2 = \sum_{v \in V} \sum_{y \in F_t(v)} w_y^2\) and \(w^\top P_f^t w = \sum_{y \in V} w_y w_{f^t(y)} = \sum_{v \in V} w_v \sum_{y \in F_t(v)} w_y\). Therefore
\[
  \frac{1}{2}\sum_{v \in V}\left(w_v - \sum_{y \in F_t(v)} w_y\right)^2
  = \frac{1}{2}\sum_{v \in V} w_v^2 - \sum_{v \in V} w_v \sum_{y \in F_t(v)} w_y + \frac{1}{2}\sum_{v \in V}\sum_{y \in F_t(v)} w_y^2 + \sum_{v \in V} \sum_{\{y_1, y_2\} \in \binom{F_t(v)}{2}} 2 w_{y_1} w_{y_2}
  = w^\top \operatorname{Sym}(I - P_f^t) w + \sum_{v \in V} \sum_{\{y_1, y_2\} \in \binom{F_t(v)}{2}} 2 w_{y_1} w_{y_2},
\]
which is `(GF-SOS)`. Summing `(GF-SOS)` over \(t = 1, \dots, q - 2\) shows that \(P_f^{\mathrm{SOS}} - \sum_{t=1}^{q-2}\operatorname{Sym}(I - P_f^t)\) has zero diagonal (since \(f^t(y) \ne y\) for \(1 \le t \le q - 2\) by `QFree(q)`) and \((y_1, y_2)\)-entry equal to \(c_f(y_1, y_2)\). Thus \(\mathcal{K}_f - P_f^{\mathrm{SOS}} = N_f^{\mathrm{rem}}\) has zero diagonal and off-diagonal entries \(\frac{q}{2}(R_{y_1, y_2}^{(f)} + R_{y_2, y_1}^{(f)}) - c_f(y_1, y_2) \ge 0\) under `(GF-Crit)`. \(\square\)

### Theorem 3.3 (Positive-Equality Rigidity of `Certificate GF`)
*Let \(q \ge 2\), let \(D\) be a sinkless `QFree(q)` digraph passing `Certificate GF` via \(\mathcal{K}_f = P + N\) (\(P \succeq 0, N \ge 0\)), and suppose \(D\) admits a positive primal equalizer \(M_D w = \mathbf{1}\) with \(w > 0\), \(w \in \Delta(V)\).*
1. *Necessarily \(N = 0\) identically, \(P w = 0\), and \(p := \frac{1}{q} S_f^\top w > 0\) is the unique positive dual equalizer (\(M_D^\top p = \mathbf{1}\)).*
2. *If \(q \ge 3\) and `Certificate GF` passes via the Fiber-SOS criterion `(GF-Crit)`, then **\(f\) must be a permutation of \(V\)**, \(w_{f(x)} = w_x\) is constant on each cycle of \(f\), and \(R_{xy}^{(f)} + R_{yx}^{(f)} = 0\) for all \(x \ne y\) (if in addition \(R^{(f)} \ge 0\) entrywise, then \(V \setminus \{x\} = I_x \sqcup \bigsqcup_{t=0}^{q-2} O_{f^t(x)}\) for every \(x \in V\)).*

**Proof.**
*(1)* Substituting \(M_D w = \mathbf{1}\) and \(\mathbf{1}^\top w = 1\) into `(GF-2)` gives \(0 = q - w^\top S_f \mathbf{1} = w^\top P w + w^\top N w\). Since \(P \succeq 0\), \(N \ge 0\), and \(w_i w_j > 0\) for all \(i, j\), we obtain \(N = 0\) and \(w^\top P w = 0 \implies P w = 0\) (by PSD factorization \(P = B^\top B \implies \|B w\|_2^2 = 0 \implies B w = 0\)). Moreover, \(\mathcal{K}_f w = (P + N)w = 0\), while \(2\mathcal{K}_f = (qJ - S_f M_D) + (qJ - M_D^\top S_f^\top)\); applying this to \(w\) using \((qJ - S_f M_D)w = q\mathbf{1} - S_f \mathbf{1} = 0\) gives \((qJ - M_D^\top S_f^\top)w = 0 \implies M_D^\top (\frac{1}{q} S_f^\top w) = \mathbf{1}\). Notice \(p = \frac{1}{q} S_f^\top w \ge \frac{2}{q} w > 0\) and \(\mathbf{1}^\top p = \frac{1}{q} w^\top S_f \mathbf{1} = 1\).

*(2)* Suppose \(q \ge 3\) (so \(t = 1\) occurs in \(P_f^{\mathrm{SOS}}\)). From \(P_f^{\mathrm{SOS}} w = 0\), every square in `(GF-SOS)` at \(t = 1\) vanishes: \(w_v = \sum_{y \in F_1(v)} w_y\) for every \(v \in V\). Since \(w_v > 0\) for all \(v \in V\), **no fiber \(F_1(v)\) can be empty** (\(|F_1(v)| \ge 1\) for all \(v \in V\)). Since \(\sum_{v \in V} |F_1(v)| = |V|\), we must have \(|F_1(v)| = 1\) for every \(v \in V\), so \(f\) is a **permutation** of \(V\)! Consequently \(c_f(y_1, y_2) = 0\) for all \(y_1 \ne y_2\), \(w_{f(x)} = w_x\) for all \(x\), and \(0 = N_f^{\mathrm{rem}} = q \operatorname{Sym}(R^{(f)})\). If \(R^{(f)} \ge 0\) entrywise, \(R^{(f)} = 0\), which means \(m_f(x, y) = 1\) for every \(y \notin \{x\} \sqcup I_x\), giving the exact partition \(V \setminus \{x\} = I_x \sqcup \bigsqcup_{t=0}^{q-2} O_{f^t(x)}\). \(\square\)

### Theorem 3.4 (Strict All-\(q\) Separation on Strong Prime Irregular Nonnormal `QFree(q)` Digraphs)
*For every integer \(q \ge 2\), set \(L = q + 1\), \(k = q + 3\), \(m = 2q + 6\), and form the digraph \(F_{\mathrm{GF}}(q)\) of order \(n = L + k + m = 4q + 10\) on vertex set \(\{x_0, \dots, x_{L-1}\} \sqcup \{u_0, \dots, u_{k-1}\} \sqcup \{a_0, \dots, a_{m-1}\}\) with arcs:*
- *Spine: \(x_0 \to x_1 \to \dots \to x_{L-1}\), and \(x_{L-1} \to u_r\) for all \(0 \le r < k\);*
- *Fan exits: \(a_i \to x_0\) for all \(0 \le i < m\) (so \(O_{a_i} = \{x_0\}\));*
- *Pre-fan subset distinguishers: choose \(m\) distinct nonempty subsets \(U_0, \dots, U_{m-1} \subseteq \{0, \dots, k - 1\}\) with \(U_r = \{r\}\) for \(0 \le r < k\) and \(|U_i| \ge 2\) for \(k \le i < m\) (valid since \(2^k - 1 = 2^{q+3} - 1 > 2q + 6 = m\) for all \(q \ge 2\) by induction from \(31 > 10\) at \(q = 2\)), and put \(u_r \to a_i \iff r \in U_i\).*

*Then for **every** integer \(q \ge 2\):*
1. *\(F_{\mathrm{GF}}(q)\) is **strongly connected, prime, two-sided irregular, nonnormal**, and has directed girth \(q + 3\) (hence is **`QFree(q + 2)`** and **`QFree(q)`**).*
2. *The **uniform dual fails strictly** at column \(x_0\): \(1 + q\,d^-(x_0) - n = 2q^2 + 2q - 9 \ge 3 > 0\).*
3. *`DATG #98 Theorem 3` (**`Certificate A`**, circular permutation transport) **fails strictly**: \(m \ge 10\) vertices share the singleton row \(O_{a_i} = \{x_0\}\), so \(\operatorname{per}(A) = 0\) and **no** selector \(f(x) \in O_x\) is a permutation.*
4. *For all \(q \ge 3\), `DATG #98 Theorem 6` (**`Certificate B`**, \(V_{q+2}\) backward-pin compensation) **fails strictly** for every row probability \(\nu \in \Delta(V)\): since girth is \(q + 3 > q + 2\), \(V_{q+2} = A^\top\), so every column with positive incoming \(\nu\)-mass has negative payoff \((2 - q)\nu(I_y) < 0\).*
5. ***`Certificate GF` (Theorem 3.2) passes constructively** under the selector \(f(x_j) = x_{j+1}\) (\(0 \le j \le L - 2\)), \(f(x_{L-1}) = u_0\), \(f(u_r) = a_r\) (\(0 \le r < k\)), \(f(a_i) = x_0\) (\(0 \le i < m\)), with **zero chain collisions** (\(R^{(f)} \ge 0\) entrywise) and exact Fiber-SOS remainder \(N_f^{\mathrm{rem}} \ge 0\) entrywise.*

**Proof.**
*(1)* Every cycle traverses \(x_0 \to x_1 \to \dots \to x_q \to u_r \to a_i \to x_0\) of length \((q + 1) + 2 = q + 3 > q + 2\). Every vertex lies on such a cycle, proving strong connectivity. At \(x_0\), \(d^+(x_0) = 1 < m = d^-(x_0)\), while \(d^+(x_q) = k > 1 = d^-(x_q)\), proving two-sided irregularity and \((AA^\top)_{x_0,x_0} = 1 \ne m = (A^\top A)_{x_0,x_0}\) (nonnormality).

For primality, let \(M \subseteq V\) be a module with \(|M| \ge 2\).
- No two distinct \(a_i \ne a_j\) have the same incoming set \(U_i \ne U_j\) in \(\{u_0, \dots, u_{k-1}\}\); no two distinct \(u_r \ne u_s\) have the same outgoing set in \(\{a_0, \dots, a_{m-1}\}\) (since \(a_r\) receives *only* from \(u_r\), while \(a_s\) receives *only* from \(u_s\)!). Thus \(M\) cannot lie wholly inside \(\{a_0, \dots, a_{m-1}\}\) (distinguished by some \(u_r \notin M\)) nor wholly inside \(\{u_0, \dots, u_{k-1}\}\) (distinguished by some \(a_r \notin M\)), nor inside \(\{u_0, \dots, u_{k-1}\} \cup \{a_0, \dots, a_{m-1}\}\) (any \(a_i \in M\) sends to \(x_0 \notin M\) while any \(u_r \in M\) misses \(x_0 \notin M\)).
- Hence \(M\) meets the spine \(\{x_0, \dots, x_q\}\). If \(x_0 \notin M\), let \(j \ge 1\) be minimal with \(x_j \in M\); then \(x_{j-1} \notin M\) has \(O_{x_{j-1}} = \{x_j\}\), forcing \(M \subseteq \{x_j\}\), contradicting \(|M| \ge 2\). Thus **\(x_0 \in M\)**.
- For \(j = 1, \dots, q\), \(I_{x_j} = \{x_{j-1}\}\); once \(x_{j-1} \in M\) and \(|M| \ge 2\), \(x_j\) cannot stay outside \(M\) (else \(M \subseteq I_{x_j} = \{x_{j-1}\}\)). By induction, \(\{x_0, \dots, x_q\} \subseteq M\).
- Next, for each \(r \in \{0, \dots, k - 1\}\), if \(u_r \notin M\), then \(u_r\) receives from \(x_q \in M\) and not from \(x_0 \in M\), contradiction! Hence \(\{u_0, \dots, u_{k-1}\} \subseteq M\).
- Finally, if \(a_i \notin M\), then \(a_i\) sends to \(x_0 \in M\) and misses \(x_1 \in M\), contradiction! Thus \(M = V\), proving primality.

*(2)–(4)* At \(x_0\), \(d^-(x_0) = m = 2q + 6\), so \(1 + qm - n = 1 + q(2q + 6) - (4q + 10) = 2q^2 + 2q - 9 \ge 2(4) + 4 - 9 = 3 > 0\). Since \(O_{a_0} = \dots = O_{a_{m-1}} = \{x_0\}\) with \(m \ge 10 > 1\), no injective selector \(f(x) \in O_x\) exists. Since \(F_{\mathrm{GF}}(q)\) has no closed walk of length \(\le q + 2\), no distinct pair \((x, y)\) has \(\operatorname{dist}(x, y) + \operatorname{dist}(y, x) \le q + 2\), so `DATG #98` (24) gives \(V_{q+2} = A^\top\); for \(q \ge 3\), every \(\nu \in \Delta(V)\) has \(\sum_{y \in V} [V_{q+2}^*\nu(y) - (q - 1)S^*\nu(y)] = (2 - q)\sum_{x \in V} \nu_x d_x^+ \le 2 - q < 0\), so some column is strictly negative.

*(5)* By choice of \(U_r = \{r\}\), \(u_r \to a_r\), so \(f(x) \in O_x\) holds for all \(x \in V\). Let us check the \((q - 1)\) shells \(O_{f^t(x)}\) (\(0 \le t \le q - 2\)) from every root \(x \in V\):
- From \(x = x_j\) (\(0 \le j \le q\)): the \(f\)-orbit visits consecutive spine vertices (with singleton disjoint exits \(\{x_{j+1}\}, \dots, \{x_q\}\)), at most \(x_q\) (exits \(\{u_0, \dots, u_{k-1}\}\)), at most **one** pre-fan vertex \(u_0\) (exit \(\{a_0\} \cup \{a_i : i \ge k, 0 \in U_i\} \subseteq \{a_0, \dots, a_{m-1}\}\)), and at most **one** fan vertex \(a_0\) (exit \(\{x_0\}\), only if \(j \ge 3\), in which case \(x_0\) was not among the earlier spine exits \(\{x_{j+1}, \dots, x_q\}\)). All \(q - 1\) shells are pairwise disjoint!
- From \(x = u_r\): \(t = 0\) hits \(O_{u_r} \subseteq \{a_0, \dots, a_{m-1}\}\), \(t = 1\) hits \(O_{a_r} = \{x_0\}\), and \(2 \le t \le q - 2\) hit \(\{x_1\}, \dots, \{x_{q-3}\}\) — pairwise disjoint!
- From \(x = a_i\): \(0 \le t \le q - 2\) hit \(\{x_0\}, \{x_1\}, \dots, \{x_{q-2}\}\) — pairwise disjoint!

Thus \(m_f(x, y) \in \{0, 1\}\) for **every** \((x, y) \in V^2\), so \(R^{(f)} \ge 0\) entrywise! Next inspect colliding pairs \(y_1 \ne y_2\) with \(c_f(y_1, y_2) > 0\) (for \(q = 2\), \(q - 2 = 0 \implies c_f \equiv 0\) trivially; assume \(q \ge 3\)). Notice \(f\) is injective on \(\{x_0, \dots, x_q\} \cup \{u_0, \dots, u_{k-1}\}\) (mapping them bijectively onto \(\{x_1, \dots, x_q, u_0, a_0, \dots, a_{k-1}\}\)), and collapses \(\{a_0, \dots, a_{m-1}\} \mapsto x_0\), while \(\{a_k, \dots, a_{m-1}\}\) have **empty** \(f\)-preimages! Therefore:
- At \(t = 1\): the only multi-element fiber is \(F_1(x_0) = \{a_0, \dots, a_{m-1}\}\).
- At \(2 \le t \le q - 2\): \(f^{-1}(\{a_0, \dots, a_{m-1}\}) = \{u_0, \dots, u_{k-1}\}\), and \(f^{-1}(\{u_0, \dots, u_{k-1}\}) = \{x_q\}\) (a singleton!). Hence for each \(2 \le t \le q - 2\), there are **at most two** multi-element fibers, namely \(F_t(x_{t-1}) = \{a_0, \dots, a_{m-1}\}\) and \(F_t(x_{t-2}) = \{u_0, \dots, u_{k-1}\}\).

Consequently, \(c_f(y_1, y_2) > 0\) **only** when either:
- \(\{y_1, y_2\} \subseteq \{a_0, \dots, a_{m-1}\}\), with \(c_f(a_i, a_j) = q - 2\). Since \(\{a_0, \dots, a_{m-1}\}\) is an independent set and \(O_{f^t(a_i)} \subseteq \{x_0, \dots, x_{q-2}\}\) never meets \(\{a_0, \dots, a_{m-1}\}\), we have \(R_{a_i, a_j}^{(f)} = R_{a_j, a_i}^{(f)} = 1\), so \(q(R_{a_i, a_j}^{(f)} + R_{a_j, a_i}^{(f)}) = 2q > 2(q - 2) = 2 c_f(a_i, a_j)\)!
- \(\{y_1, y_2\} \subseteq \{u_0, \dots, u_{k-1}\}\), with \(c_f(u_r, u_s) = \max(0, q - 3)\). Since \(\{u_0, \dots, u_{k-1}\}\) is an independent set and \(O_{f^t(u_r)} \subseteq \{a_0, \dots, a_{m-1}, x_0, \dots, x_{q-3}\}\) never meets \(\{u_0, \dots, u_{k-1}\}\), we have \(R_{u_r, u_s}^{(f)} = R_{u_s, u_r}^{(f)} = 1\), so \(q(R_{u_r, u_s}^{(f)} + R_{u_s, u_r}^{(f)}) = 2q > 2(q - 3) \ge 2 c_f(u_r, u_s)\)!

Thus `(GF-Crit)` holds with strict surplus \(\ge 4\) on every colliding pair and \(\ge 0\) everywhere, so `Certificate GF` passes constructively for every \(q \ge 2\). \(\square\)

| Test / Certificate on \(F_{\mathrm{GF}}(q)\) | \(q = 2\) (\(n = 18\)) | All \(q \ge 3\) (\(n = 4q + 10\)) | Mechanism |
|---|---|---|---|
| **Uniform dual** \(\frac{1 + q\Delta^-}{n} \le 1\) | **Fails** (excess \(+3\)) | **Fails** (excess \(2q^2 + 2q - 9 \ge 15\)) | Column \(x_0\) has \(d^-(x_0) = 2q + 6\) |
| **`DATG #98` Cert A** (permutation transport) | **Fails** (\(\operatorname{per}(A) = 0\)) | **Fails** (\(\operatorname{per}(A) = 0\)) | \(2q + 6\) vertices share \(O_{a_i} = \{x_0\}\) |
| **`DATG #98` Cert B** (\(V_{q+2}\) compensation) | Passes (skew \(A^\top - A\)) | **Fails** (\(V_{q+2} = A^\top\)) | Girth \(q + 3 > q + 2\) leaves zero return positions |
| **`Certificate GF` (Theorem 3.2, Fiber-SOS)** | **Passes** (\(N_f^{\mathrm{rem}} \ge 0\)) | **Passes** (\(\mathcal{K}_f = P_f^{\mathrm{SOS}} + N_f^{\mathrm{rem}}\)) | `(GF-SOS)` absorbs fan & pre-fan fibers with surplus \(\ge 4\) |

---

## 4. Reproducible Exact Verification and Closure Scorecard

Run the standalone standard-library exact rational verifier from the repository root:

```bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/carbon7_vc2_erasure_stopping_and_directed_freiman_expansion_allq/verify_carbon7.py
```

**Recorded verification metrics.** Exit code **`0`**, **`0` warnings** (`-W error`), **`6.24 s`** wall-clock runtime (`6.17 s` user, `0.00 s` sys), **`21,296 KiB`** peak resident memory, **`0` `__pycache__`** or `.pyc` files (`-B`), and **`23,176` exact rational assertion checks** passed. Suite `[0]` parses `verify_carbon7.py` via Python's `ast` module and enforces zero floating-point/complex literals or calls, zero true-division (`/`) operators, and zero non-stdlib imports.

| Verifier Suite | Verified Scope & Exact Counts | Checks |
|---|---|---:|
| `[0]` AST Policy Audit | Asserts `__debug__`, zero `float`/`complex`, zero `ast.Div` (`/`), stdlib-only imports | `1` |
| `[1]` VC-Dim \(\le 2\) Weighted CH & `Prop II.1` | Exhaustive `101`-free `QFree(q)` enumeration & equality check (\(q=2, n \le 5\); \(q=3, n \le 5\)), VC-dim-2 `101`-free certificates (\(2 \le q \le 7\)), 6-to-1 colliding non-permutation circular-interval reduction & dual certificates (\(2 \le q \le 7\)), `Prop II.1` cubic endpoints & automatic `000` law (\(3 \le q \le 6\)) | `5,729` |
| `[2]` `DATG #104` Conjecture `B2` & Boundaries | Exhaustive proper pair-covering trace families (\(|K| \in \{3, 4\}\)), `I(qd+1, d)` (`2 <= q <= 6, 2 <= d <= 4`), `QR_7`, irregular `n = 9` non-circular prime tight tournament (`14` private pairs), exhaustive prime tight VC-\(\le 2\) tournaments (\(n \in \{5, 6\}\)), exhaustive tight `QFree(q)` circulants, boundary counterexample families \(G_{q,4}\) (\(2 \le q \le 5\)) and \(H_{q,2}\) (\(2 \le q \le 4\)) | `442` |
| `[3]` `DATG #104` Conjecture `A2` & Barrier | Unconditional \(q = 2\) tournament modularity, exhaustive \(q = 3, n = 6\) (`88` `QFree(3)` graphs, unique positive witness \(B = 21/17\)), exhaustive \(q = 3, n = 7\) (`12,801` `QFree(3)` graphs, `7` positive witnesses, \(\min B = 104/83\)), counting-boundary exclusion & \(T_2\) modularity, soft-diagonal supercritical barrier \(M^{(d_2)}\) (\(3 \le q \le 8\)) | `16,503` |
| `[4]` Group-Free Freiman & `Certificate GF` | Zero-excess propagation \(|H_j(x)| = jd\) on \(I(n, d)\) (\(n \ge qd + 1\)) and \(C_{q+2}[E_3]\) (\(2 \le q \le 6\)), exact matrix identity `(GF-2)` & `(GF-SOS)` on nonuniform rational weights, strict all-\(q\) separation on \(F_{\mathrm{GF}}(q)\) (\(2 \le q \le 7\)) | `501` |
| **Total** | **All suites exact over `int` and `fractions.Fraction`** | **`23,176`** |

### Honest Closure Scorecard

| Target / Problem | Status for All \(q \ge 2\) | What Closes Here vs. What Remains Open |
|---|---|---|
| **Weighted CH at VC-dim \(\le 2\): `101`-free (linear-interval)** | **CLOSED (All \(q \ge 2\))** | Theorem 1.1 proves \(v_q(D) \le 1\) and positive equality \(\iff K_1\) or \(C_{q+1}\) (uniform). |
| **Weighted CH at VC-dim \(\le 2\): contiguous forward circular intervals** | **CLOSED (All \(q \ge 2\))** | Theorem 1.2 removes both winding and permutation hypotheses of `DATG #98 Thm 3`; positive equality at \(q \ge 3 \iff I(qd+1, d)\) (uniform). |
| **Weighted CH at arbitrary VC-dim \(\le 2\)** | **OPEN (\(q \ge 3\))** | Closed at \(q = 2\) and on the two hereditary interval classes above; arbitrary unstructured VC-dim-2 `QFree(q)` digraphs remain open for \(q \ge 3\). |
| **`DATG #104` Conjecture `B2`** | **PARTIALLY PROVED + BOUNDARY-SHARP; GENERAL CASE OPEN** | Proved across all out-twin-free / induced-CH-safe `{111,110,101,011}`-free `QFree(q)` digraphs (Theorems 1.3–1.4); \(G_{q,k}\) and \(H_{q,2}\) prove `positive tight` and `prime` are individually indispensable (Theorem 1.5); general `{111,110,101,011}`-present prime positive-tight case remains open. |
| **`DATG #104` Conjecture `A2`** | **CLOSED AT \(q = 2\), LAYERED-CH & \(d \le q+2\) REGULAR; GENERAL \(q \ge 3\) OPEN** | Unconditionally true at \(q = 2\) (Theorem 2.1), on \((q+1)\)-layer CH-safe cyclic graphs (Theorem 2.3), and on \(|H_2^\pm| = 2d\) tight regular graphs for \(d \le q + 2\) (Theorem 2.4); Theorem 2.5 proves any \(q \ge 3\) proof must control exterior CH values \(\le 1\). |
| **Group-Free Directed Freiman (`|H_2| <= 2d`) & `Certificate GF`** | **CLOSED (All \(q \ge 2\))** | Theorem 3.1 proves exact \(|H_j(x)| = jd\) (\(1 \le j \le q\)) and \(n \ge qd + 1\) without \(n = qd + 1\) or \(d \le q\); Theorems 3.2–3.4 give the constructive Fiber-SOS `Certificate GF`, equality rigidity, and strict all-\(q\) separation. |
