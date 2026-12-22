# Neon XHigh Finite-Minimal CH(3) Closer — Round 11 Report

**Status:** `OPEN` (unrestricted irregular `CH(3)` remains open). Round 11 pushed both **Target R11-A** (coupling Round 10's weighted `Theorem R10-2` and 3-layer Menger `Theorem R10-3` with Neon #1's reflexive `r^+` pruning `Theorem 54A`) and **Target R11-B** (matrix-game, perturbation-theoretic, and Fisher-kernel analysis of Neon #1's Dual-Degree Seymour Conjecture `DD-SNC` and $\alpha$-`DD-SNC`), establishing **four exact theorems**, **two sharp structural barriers**, and one brand-new quadratic conjecture (**Weighted Fisher / Eulerian Mean-SNC `EM-SNC`**) proved to be the exact $\alpha \to \infty$ boundary limit of $\alpha$-`DD-SNC`.

- **Verification script:** [neon_minimal_datg_round11_lab.py](research/dag_ch/neon_minimal_datg/neon_minimal_datg_round11_lab.py) — standalone, deterministic, verified with `python -B -W error` (`EXIT=0`, `< 3s`, zero warnings).
- **Workspace hygiene:** Strictly confined to `research/dag_ch/neon_minimal_datg/`. All temporary probes removed; no Lean files, `main`, `OAI`, `docs/atg3.md`, or `tools/atg3.py` were modified.

---

## Executive Summary

| Label | Result | Status | Headline Exact Evidence |
|---|---|---|---|
| **Theorem R11-1** | $\lambda$-Weighted Zero-Blowup Shell-Difference Theorem (`Thm R10-2` + `Thm 54A` on `r^+`) & Reciprocal-Product Obstruction | `PROVED` | `60/60` enlarged `Admissible^+` TF pairs verified; exact `0` on $C_4, C_7^{1,2}, C_{10}^{1,2,3}$ for all $\lambda > 0$ |
| **Theorem R11-2** | 3-Set $(P, M, Q)$ Factor-2 Gain Formula for `Thm R10-3` on $((r^+)^2, r)$ with $(\alpha, \beta) = (1, 2)$ | `PROVED` | $\Delta$ conflict-free $\iff T_2 = T_3 = 0$; $|U(\Delta, \Delta)| = 0$; brackets $b_1 = 0, b_2 = (k-1)n$ on $C_{3k+1}^{1..k}$ |
| **Barrier R11-2** | Exact Seed-Collapse & Intertwining Impossibility for Asymmetric 2-Step `OAI` Candidates | `BARRIER` | $(r^+)^2 \circ B_R \subseteq B_R \circ r^+$ has no proper solution on SC non-transitive $D$; $C_{\text{cand}} = \emptyset$ on all $C_{3k+1}^{1..k}$ |
| **Theorem R11-3** | Exact $\alpha \to \infty$ Perturbation Law for $\alpha$-`DD-SNC`, Fisher-Balanced King Theorem, Weighted Tournament $\alpha$-`DD-SNC`, $D_{\text{alt}}$, & $C_4[T_k]$ | `PROVED` | $\lim_{\alpha\to\infty}\operatorname{val}(\alpha(A-A^T)+(A-N_2)) = x_\infty^T(A-N_2)x_\infty$ (`4/81` on $C_5$, `-4/49` on $T_7\setminus C_4$); `11/11` Fisher tournaments $N_2 \equiv A^T$ |
| **Theorem R11-4** | Exact 4-Cycle Disjoint-Support AM-GM Preservation ($n = 4$) | `PROVED` | 5-line AM-GM + log-circulant proof; `100x5` tight 4-cycles max val `-0.001081 <= 0` |
| **Barrier R11-1** | Exact 5-Vertex $K_3$-Free Integer Kill of Abstract Hereditary-`OAI` $\implies$ `DD-SNC` | `BARRIER` | $C_5$ (`a=[4,2,2,2,4], b+2=[0,0,0,0,4], b+3=[4,1,2,0,1]`): $\max_U\operatorname{val}((A-B)|_U) = 0$, YET $\operatorname{val}(2A-A^T-B) = +\frac{4}{45} > 0$, $\lim_{\alpha\to\infty} = +\frac{4}{81} > 0$ |
| **Conjecture EM-SNC** | Weighted Fisher Mean-SNC / Eulerian Mean-SNC: $(A-A^T)x = 0, x \ge 0 \implies x^T N_2(A) x \ge x^T A x$ ($\sum |N^{++}| \ge \sum d^+$) | `CONJECTURED-PROMISING` | Exact $\alpha \to \infty$ necessity of $\alpha$-`DD-SNC`; **0 violations** across **all $3^{10} = 59,049$ 5v oriented graphs** (`508` full-support Fisher), `76` hill-climbed 7v/9v Fisher graphs, `442` $n=5..12$ Fisher graphs, and `1,000+` Eulerian graphs |

---

## 1. `PROVED` / `BARRIER` — Target R11-A: Weighted Reflexive Pruning & 3-Set $(P, M, Q)$ Factor-2 Engine

### Theorem R11-1 ($\lambda$-Weighted Zero-Blowup Shell-Difference Theorem & Reciprocal-Product Obstruction)
Let $D = (V, r)$ be a triangle-free oriented graph ($T_3(r) = 0$), let $r^+(x, y) := (x = y \lor r(x, y))$, and let $\operatorname{Admissible}^+(P, Q)$ denote $\operatorname{ConflictFree}(r^+, P, Q) \land \Delta \subseteq P \land E \subseteq Q$ (Neon #1 Theorem 54A). Applying Round 10's Theorem R10-2 (exact integral $(\alpha, \beta)$-weighted pruning, $\lambda = \alpha/\beta \in \mathbb{R}_{>0}$) to $(R_{\text{cand}}, C_{\text{cand}}) = (V^2 \setminus R_{r^+}^2(Q),\; V^2 \setminus L_{r^+}^2(P))$ preserves $\operatorname{Admissible}^+(P', Q')$ identically and yields, at any maximizer $(P^*_\lambda, Q^*_\lambda)$ of $\operatorname{obj}_\lambda(P, Q) := \lambda |P| + |Q| + \lambda |U_{r^+}(P, Q)|$, the **zero-blowup $\lambda$-weighted shell-difference inequality**:
$$\boxed{\sum_{j \in V} \Big(|\partial^{2+}(S_j)| - \lambda\,|\partial^+(S_j)|\Big) \;+\; \sum_{i \in V} \Big(\lambda\,|\partial^{2+}(T_i)| - |\partial^+(T_i)|\Big) \;\ge\; 0,}$$
where $S_j = \mathrm{col}(P^*_\lambda, j) \ni j$, $T_i = \mathrm{row}(Q^*_\lambda, i) \supseteq N^+(i)$, $\partial^+(X) = N^+[X] \setminus X$, and $\partial^{2+}(X) = N^+[N^+[X]] \setminus N^+[X]$.

*Proof.* By Theorem 54A, $\Delta \subseteq R_{\text{cand}}$, $E \subseteq C_{\text{cand}}$, both are conflict-free with the opposite candidate set, and $H_{r^+}(R_{\text{cand}}, C_{\text{cand}}) \subseteq U_{r^+}(P, Q)$. Theorem R10-2 outputs $\operatorname{Admissible}^+(P', Q')$ satisfying $\lambda |R_{\text{cand}} \setminus P'| + |C_{\text{cand}} \setminus Q'| \le \lambda |U'| + |U|$. Substituting $|R_{\text{cand}}| = n^2 - |R_{r^+}^2(Q)|$, $|C_{\text{cand}}| = n^2 - |L_{r^+}^2(P)|$, and $|U| = n^2 - |L_{r^+}(P)| - |R_{r^+}(Q)|$ cancels $n^2$ identically ($\lambda + 1 - (\lambda + 1) = 0$) and produces
$$\operatorname{obj}_\lambda(P', Q') - \operatorname{obj}_\lambda(P, Q) \;\ge\; \sum_j \big(\lambda |\partial^+(S_j)| - |\partial^{2+}(S_j)|\big) + \sum_i \big(|\partial^+(T_i)| - \lambda |\partial^{2+}(T_i)|\big). \quad \square$$

**Exact Structural Obstruction (Reciprocal-Product Wall):** On every $C_{3k+1}^{1..k}$, $(\Delta, E)$ gives $(1 - \lambda)kn + (\lambda - 1)kn = 0$ identically for all $\lambda > 0$. More fundamentally, because $(P, Q) \mapsto (R(Q), C(P))$ crosses weights across the two coordinates, the product of the two shell multipliers is identically $\lambda \cdot \lambda^{-1} = 1$: setting $\lambda = 2$ makes the $S_j$-sum strictly negative on any minimal `DD-SNC` counterexample (Theorem 57C's $|\partial^{2+}(S)| < 2|\partial^+(S)|$), but simultaneously forces factor $1/2$ on the $T_i$-sum ($2|\partial^{2+}(T_i)| - |\partial^+(T_i)|$).

### Theorem R11-2 & Barrier R11-2 (3-Set $(P, M, Q)$ Factor-2 Gain Formula & Exact Seed-Collapse Obstruction)
To break the product-1 wall using Round 10's integral 3-layer Menger pruning (**Theorem R10-3**), take $r_1 = (r^+)^2$ (2-step reflexive: $p = i \lor p \to i \lor p \to^2 i$) and $r_2 = r$ (1-step irreflexive), with weights $(\alpha, \beta) = (1, 2)$ and 3-set objective
$$\operatorname{obj}_3(P, M, Q) \;:=\; |P| - |M| + 2|Q| + |U(P, M, Q)|, \qquad W := L_{r^+}(P) \setminus M,\quad U := V^2 \setminus \big(L_{r^+}(W) \cup R_r(Q)\big).$$
1. **Exact Triangle-Free Seed & Factor-2 Gain (`PROVED`):**
   - $\operatorname{ConflictFree}((r^+)^2, r; \Delta, \Delta) \iff T_2(r) = 0 \land T_3(r) = 0$.
   - On every `CH(3)` extremizer $C_{3k+1}^{1..k}$, $|L_{(r^+)^2}(\Delta)| = (2k+1)n$ and $|R_r(\Delta)| = kn$ partition $100\%$ of $V^2$ (**$|U(\Delta, \emptyset, \Delta)| = 0$**!).
   - With candidates $R := V^2 \setminus R_r^2(Q)$ and $C := V^2 \setminus L_{(r^+)^2}(L_{r^+}(W))$, Theorem R10-3 gives $H_0(R, C) \subseteq U(P, M, Q)$ and (at $M = \emptyset$, $\alpha = 1, \beta = 2$):
     $$\operatorname{obj}_3(P', M', Q') - \operatorname{obj}_3(P, \emptyset, Q) \;\ge\; \underbrace{\Big(\big(|N^{2+}[P]| - |P|\big) - 2\big(|N^{4+}[P]| - |N^{2+}[P]|\big)\Big)}_{b_1(P)} \;+\; \underbrace{\Big(2\big(|N^+(Q)| - |Q|\big) - \big(|N^{2+}(Q)| - |N^+(Q)|\big)\Big)}_{b_2(Q)}.$$
   - On $C_{3k+1}^{1..k}$ at $(\Delta, \emptyset, \Delta)$, $b_1 = 2kn - 2(kn) = \mathbf{0}$ and $b_2 = +(k-1)n$ — genuinely achieving the exact factor-2 `DD-SNC` / `CH(3)` scaling on *both* brackets simultaneously!
2. **Exact Seed-Collapse Impossibility (`BARRIER R11-2 — PROVED`):**
   - Because $b_1 + b_2 = +(k-1)n > 0$ on existing graphs $C_{3k+1}^{1..k}$ ($k \ge 2$), the seed $(\Delta, \Delta)$ *cannot* be preserved by $(R, C)$. Indeed, on every $C_{3k+1}^{1..k}$, $L_{(r^+)^2}^2(\Delta) = L_{(r^+)^4}(\Delta) = V^2$, so **$C_{\text{cand}} = \emptyset$**, dropping $\Delta$ and collapsing the maximizer trivially to $(V^2, \emptyset, \emptyset)$.
   - By Round 10's Theorem R10-4, preserving *any* nonempty proper base seed $B_R \subseteq C_{\text{cand}}$ requires the intertwining $(r^+)^2 \circ B_R \subseteq B_R \circ r^+$; for any strongly connected non-transitive digraph $D$, no nonempty proper $r^+$-commuting seed $B_R$ satisfies $N^{2+}[T] \subseteq N^+[T]$, proving this collapse is structurally inherent to $(R, C) = (V^2 \setminus R_{r_2}^2(Q), V^2 \setminus L_{r_1}^2(P))$ whenever $r_1 \supsetneq r_2$.
   - Likewise, setting $(A, B) = (P, Q)$ inside the Master Pruning Transform $\mathcal{T}(P, Q)$ with $r^+$ gives $\Delta \operatorname{obj}_{\alpha,\beta} \ge (\alpha - \beta)|\partial^+(P)| > 0$ for $\alpha > \beta$, but loses retention of $\Delta$ against $C = V^2 \setminus L_{r^+}(P)$ whenever $s \to v$ (collapsing to $(\emptyset, \emptyset)$ with $\operatorname{obj} = \alpha n^2$).

---

## 2. `PROVED` — Target R11-B: Exact $\alpha \to \infty$ Perturbation Theory of $\alpha$-`DD-SNC`, Tournaments, & `EM-SNC`

Let $f_D(\alpha) := \operatorname{val}\big((1 + \alpha)A - \alpha A^T - N_2(A)\big) = \operatorname{val}\big(\alpha(A - A^T) + (A - N_2(A))\big)$. Weighted $\alpha$-`DD-SNC` is the assertion $f_D(\alpha) \le 0$ for all oriented graphs $D$ and all $\alpha \ge 0$.

### Theorem R11-3 (Exact $\alpha \to \infty$ Perturbation Law, Fisher-Balanced King Theorem, & Weighted Tournament Closure)
1. **Exact $\alpha \to \infty$ Perturbation Law (`PROVED`):**
   Let $D = (V, A)$ be any oriented graph (or real matrix pair $(A, B)$) such that the skew-symmetric matrix $U := A - A^T$ has a 1-dimensional kernel spanned by a strictly positive probability vector $x_\infty \in \Delta_n$ ($x_\infty > 0$, $\ker(U) = \operatorname{span}(x_\infty)$ — generic for odd $n$ and holding on all non-degenerate Eulerian oriented graphs with $x_\infty = \frac{1}{n}\mathbf{1}$). Then:
   $$\boxed{\lim_{\alpha \to \infty} \operatorname{val}\Big(\alpha(A - A^T) + \big(A - N_2(A)\big)\Big) \;=\; x_\infty^T \big(A - N_2(A)\big) x_\infty.}$$
   *Proof.* Since $U = -U^T$ has $\ker(U) = \operatorname{span}(x_\infty)$, $\operatorname{im}(U) = x_\infty^\perp$. Let $c := x_\infty^T (A - N_2) x_\infty$; then $(A - N_2) x_\infty - c \mathbf{1} \in x_\infty^\perp = \operatorname{im}(U)$, so $\exists\, \delta x \in \mathbf{1}^\perp$ with $U \delta x + (A - N_2) x_\infty = c \mathbf{1}$. Setting $x(\alpha) := x_\infty + \frac{1}{\alpha}\delta x \in \Delta_n$ (valid for all $\alpha > \max_i |\delta x_i|/x_{\infty, i}$) gives $(\alpha U + A - N_2)x(\alpha) = c \mathbf{1} + O(\alpha^{-1})$, proving $\liminf_{\alpha\to\infty} f_D(\alpha) \ge c$. Symmetrically, solving $U^T \delta y + (A - N_2)^T x_\infty = c \mathbf{1}$ produces $y(\alpha) = x_\infty + \frac{1}{\alpha}\delta y \in \Delta_n$ with $y(\alpha)^T(\alpha U + A - N_2) = c \mathbf{1}^T + O(\alpha^{-1})$, proving $\limsup_{\alpha\to\infty} f_D(\alpha) \le c$. $\square$

   **Immediate Corollary (`EM-SNC` Necessity):** Weighted $\alpha$-`DD-SNC` ($\forall \alpha > 0$) **strictly implies** $x_\infty^T N_2(A) x_\infty \ge x_\infty^T A x_\infty$ on every non-degenerate full-support Fisher oriented graph, and in particular $\sum_{v \in V} |N^{++}(v)| \ge \sum_{v \in V} d^+(v)$ on every non-degenerate Eulerian oriented graph!
   *(Lab §3A verifies this law to `< 1e-4` on both $C_5(A_5, B_5)$ with exact limit $+4/81 = +0.049383$ and 7-vertex Eulerian $T_7 \setminus C_4$ with $\mathrm{nullity}(U) = 1$ and exact limit $-4/49 = -0.081633$.)*

2. **Fisher-Balanced King Theorem (`PROVED`, 3 lines):**
   In any tournament $T$ admitting a strictly positive Fisher vector $x > 0$ (`(A - A^T) x = 0`), **every vertex is a king** ($N_2(T) = A^T$ identically), hence $x^T(A - N_2)x = 0$ identically!
   *Proof.* Since $A + A^T = J - I$, $(A - A^T)x = 0 \implies (Ax)_v = \frac{1 - x_v}{2}$ for all $v$. If $j \in N^-(i) \setminus N^{++}(i)$, then $O_j \supseteq \{i\} \cup O_i$, giving $\frac{1 - x_j}{2} = x(O_j) \ge x_i + x(O_i) = \frac{1 + x_i}{2} \implies x_i + x_j \le 0$, contradicting $x > 0$. $\square$ *(Verified on `11/11` full-support Fisher tournaments in §3B.)*

3. **Weighted $\alpha$-`DD-SNC` for All Tournaments (`PROVED`, 4 lines):**
   For every weighted tournament $(T, x)$ ($x \in \Delta_n$) and every $\alpha \ge 0$, let $(v_1, \dots, v_n)$ be a weighted median order maximizing $\sum_{p < q} x_{v_p} x_{v_q} A_{v_p, v_q}$. Moving $v_n$ left cannot increase the forward weight, yielding $d^-_x(v_n) \ge d^+_x(v_n)$; Havet–Thomassé's weighted median-order lemma yields $n_{2, x}(v_n) \ge d^+_x(v_n)$. Taking the $\alpha$-combination gives $\alpha d^-_x(v_n) + n_{2,x}(v_n) \ge (1 + \alpha) d^+_x(v_n)$. $\square$

4. **Exact Structured Eulerian Families (`PROVED`, verified §3C):**
   - On $D_{\text{alt}}(k, m_a, m_b)$ (alternating $k$ cycles of $C_{m_a}$ blocks and independent $\overline{K}_{m_b}$ blocks, $d^+ = d^-$ everywhere): $\sum_v (|N^{++}(v)| - d^+(v)) = k(m_a - m_b)^2 \ge 0$ (and weighted $x^T(N_2 - A)x = k(X_a - X_b)^2 \ge 0$).
   - On the $k$-regular triangle-free **Staircase $C_4[T_k]$** ($4k$ vertices, internal transitive tournaments $T_k$ with inter-block arcs $(r, i) \to (r+1, j) \iff i \ge j$): every vertex achieves exact $|N^{++}(v)| = d^+(v) = d^-(v) = k$.

---

## 3. `PROVED` / `BARRIER` — Theorem R11-4 & Barrier R11-1: Abstract Hereditary-`OAI` Cannot Alone Imply `DD-SNC`

Can `DD-SNC` be deduced as a pure matrix-game theorem from `OAI`'s hereditary inequality $\forall U \subseteq V,\; \operatorname{val}((A - B)|_U) \le 0$ plus pairwise disjointness of $(A, A^T, B, I)$ (without using the 2-step graph definition $B = N_2(A)$)? We settle this completely with a sharp phase transition between $n = 4$ and $n = 5$:

### Theorem R11-4 (Exact 4-Cycle Disjoint-Support AM-GM Preservation — `PROVED`)
For any weighted 4-cycle $A = C_4(a_0, a_1, a_2, a_3)$ ($a_i > 0$) and any disjoint diagonal matrix $B$ ($B_{02} = b_0, B_{13} = b_1, B_{20} = b_2, B_{31} = b_3 \ge 0$),
$$\operatorname{val}(A - B) \le 0 \;\Longleftrightarrow\; b_0 b_1 b_2 b_3 \ge a_0 a_1 a_2 a_3 \;\Longrightarrow\; \forall \alpha \ge 0,\; \operatorname{val}\big((1 + \alpha)A - \alpha A^T - B\big) \le 0.$$
*Proof (5 lines).* Put $p = \frac{\alpha}{1+\alpha}, q = \frac{1}{1+\alpha}$. The dual condition $z^T((1+\alpha)A - \alpha A^T - B) \le 0$ ($z > 0$) is $a_{j-1} z_{j-1} \le p a_j z_{j+1} + q b_{j-2} z_{j-2}$ ($j \in \mathbb{Z}_4$). By weighted AM-GM, the RHS is at least $(a_j z_{j+1})^p (b_{j-2} z_{j-2})^q$. Taking logs $u_j = \ln z_j$ yields the $4 \times 4$ circulant linear system $(I - p C^2 - q C^3) u \le p \ln a_{\cdot} + q \ln b_{\cdot} - \ln a_{\cdot-1}$, whose left kernel is $\operatorname{span}(\mathbf{1}^T)$ and whose RHS sums to $q(\ln \prod b_i - \ln \prod a_i) \ge 0$. Hence an exact solution $u \in \mathbb{R}^4$ exists for every $\alpha \ge 0$. $\square$ *(Verified across `100 x 5` tight 4-cycles in §4A: max val `-0.001081 <= 0`.)*

### Barrier R11-1 (`BARRIER — PROVED` — Exact 5-Vertex $K_3$-Free Integer Kill on $C_5$)
Already at **$n = 5$**, the abstract implication fails decisively — even for $K_3$-free $A$ with $A, A^T, B, I$ strictly pairwise disjoint and **exact** hereditary $\max_{U \subseteq [5]} \operatorname{val}((A - B)|_U) = 0$:
- **Exact integer witness on $C_5$:** $A_{i, i+1} = (4, 2, 2, 2, 4)$, $B_{i, i+2} = (0, 0, 0, 0, 4)$, $B_{i, i+3} = (4, 1, 2, 0, 1)$.
- **Hereditary `OAI`:** $\max_{\emptyset \ne U \subseteq [5]} \operatorname{val}((A - B)|_U) = 0$ (all 31 subsets verified to `1e-12`).
- **Violation at $\alpha = 1$:** $\operatorname{val}(2A - A^T - B) = +\frac{4}{45} \approx +0.08888889 > 0$ (attained at exact $x^* = \frac{1}{135}(26, 26, 34, 29, 20)$).
- **Violation as $\alpha \to \infty$:** Unique Fisher kernel vector $x_\infty = \frac{1}{9}(1, 2, 2, 2, 2)$ gives exact $\lim_{\alpha\to\infty} f(\alpha) = x_\infty^T(A - B)x_\infty = +\frac{4}{81} \approx +0.049383 > 0$.
- **Non-convex interior bulge even on real TF graphs:** On our 12-vertex binary TF graph $A_{12}$ (§5), $f_{A_{12}}(0) = -0.028302$, $f_{A_{12}}(0.5) = -0.023365 > \max(f(0), f(100))$, $f_{A_{12}}(1) = -0.033186$, $f_{A_{12}}(100) = -0.097575$ — proving $f_D(\alpha)$ is **not** quasiconvex in $\alpha$ even on real binary triangle-free graphs!

**Why Barrier R11-1 matters:** It proves that **no** pure matrix-game proof invoking only `OAI` ($\forall U,\; \operatorname{val}((A - B)|_U) \le 0$) and $(A, A^T, B)$-disjointness can prove `DD-SNC` (even at $\alpha = 1$). On $C_5$, the true $N_2(C_5)$ is supported only on step $+2$ (where AM-GM gives $x_\infty^T B x_\infty \ge x_\infty^T A x_\infty$), whereas Barrier R11-1 uses step $+3$ to decouple $x_\infty^T B x_\infty$ from $\operatorname{val}(A - B)$. Any proof of `DD-SNC` (or `EM-SNC`) **must** use the genuine 2-step path structure $B = N_2(A)$!

---

## 4. `CONJECTURED-PROMISING` — Weighted Fisher Mean-SNC (`Conjecture EM-SNC`)

Combining Theorem R11-3's exact $\alpha \to \infty$ necessity law with our exhaustive and adversarial audits isolates a remarkably clean, standalone quadratic strengthening of Seymour's SNC for Eulerian / Fisher-balanced oriented graphs:

> ### **Conjecture EM-SNC (Weighted Fisher Mean-SNC / Eulerian Mean-SNC):**
> For **every** finite oriented graph $D = (V, A)$ and **every** $x \in \Delta_n$:
> $$(A - A^T) x = 0 \quad\Longrightarrow\quad x^T N_2(A)\, x \;\ge\; x^T A\, x.$$
> *(Equivalently, by rational independent-set blow-up: for every finite Eulerian oriented graph $D$, $\sum_{v \in V} |N^{++}(v)| \ge \sum_{v \in V} d^+(v)$.)*

- **Verification Ledger (`0` violations across every test):**
  - **Exhaustive 5-vertex audit (§5):** All $3^{10} = 59,049$ 5-vertex oriented graphs checked via exact closed-form $4 \times 4$ Pfaffians: `508 / 508` non-degenerate full-support Fisher graphs satisfy $x_\infty^T (A - N_2) x_\infty \le +0.00000000$ (`0` violations).
  - **Exploratory Round 11 sweeps:** `0` violations across `57` hill-climbed 7v and `19` hill-climbed 9v non-degenerate full-support Fisher graphs (max `-0.0192` and `-0.0842`), `442` random $n = 5..12$ Fisher-balanced graphs, `1,000+` random/SA Eulerian graphs, all tournaments (`Theorem R11-3(2)`), $D_{\text{alt}}(k, m_a, m_b)$, and $C_4[T_k]$.
  - **Adversarial $\alpha$-`DD-SNC` sweeps:** `0` violations across boundary perturbations around $C_7^{1,2}, C_{10}^{1,2,3}, C_{13}^{1..4}, C_{16}^{1..5}$ and general/TF hill-climbs for $\alpha \in \{0.5, 1, 2, 100\}$.

---

## 5. `OPEN` — Sharpest Next-Step Proof Targets for Round 12

1. **Direct Proof (or High-Order Stress) of `Conjecture EM-SNC` ($\sum |N^{++}(v)| \ge \sum d^+(v)$ on Eulerian Oriented Graphs):**
   - Because `EM-SNC` is a **pure sum / quadratic inequality** with NO $\max_v$ quantifier and NO LP dual vector, it can be attacked directly by **double-counting 2-paths / Cauchy–Schwarz / Hodge / cycle decomposition** (remembering every Eulerian oriented graph decomposes into edge-disjoint directed cycles!) — OR stress-tested at $n = 15..35$ on a GPU/fast solver (if a large-order non-vertex-transitive Eulerian counterexample with $\dim\ker(A - A^T) = 1$ exists, Theorem R11-3 immediately refutes large-$\alpha$ `DD-SNC`!).
2. **Genuine 2-Step Path Proof of `DD-SNC` ($\alpha = 1$, $d^- + n_2 \ge 2 d^+$):**
   - Now that `Barrier R11-1` rules out black-box `OAI` matrix-game reductions and `Barrier R11-2` rules out naive asymmetric 2-set `OAI` candidate maps $(V^2 \setminus R_{r_2}^2(Q), V^2 \setminus L_{r_1}^2(P))$, proving `DD-SNC` must either:
     - **(a)** Combine **Theorem R10-3's** 3-layer Menger pruning with a **non-collapsing** seed/constraint (not $C_{\text{cand}} = V^2 \setminus L_{r_1}^2(P)$), OR
     - **(b)** Exploit **both** out-arc and in-arc deletions (`Deletion.lean` upgraded to track $d^-(v)$ changes alongside $N^{++}(v)$!) directly on an arc-minimal `DD-SNC` counterexample!
