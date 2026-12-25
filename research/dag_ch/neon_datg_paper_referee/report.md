# Adversarial Referee Report: *Directed Arithmetic Tensor Geometry* (`paper/datg/`)

**Manuscript Audited:** *Directed arithmetic tensor geometry* ([datg.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/datg.tex), compiled [datg.pdf](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/datg.pdf), 98 pages, Sections 1–14 + Appendices A–B + References).  
**Reference Benchmarks:**
1. *Arithmetic tensor geometry* ([OpenAI-ATG-20261211.pdf](file:///c:/Users/briel/OneDrive/Documents/lean-ch/output/pdf/ch3-atg/OpenAI-ATG-20261211.pdf), 104 pages).
2. Verified Lean 4.35 formalization ([CATALOG.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/CATALOG.md), [Capstone.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean), and all 32 modules under `LeanCH/DATG/`).
3. Unformalized Part IV research reports `V47` ([astra_full_ch_sovereign/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_full_ch_sovereign/report.md)) and `V48` ([astra_full_ch_sovereign_v2/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_full_ch_sovereign_v2/report.md)).

---

## 1. Executive Referee Verdict

- **Recommendation:** **Major Revision** (conditional accept upon fixing the 7 critical and 12 major issues below; **all core mathematical discoveries are genuine and salvageable**, and no open conjecture is falsely claimed to be resolved).
- **Mathematical Soundness Score:** **7.4 / 10** *(post-revision ceiling: **9.6 / 10**)*
- **ATG-Style Fidelity Score:** **8.5 / 10** *(post-revision ceiling: **9.5 / 10**)*
- **Exact Issue Counts by Severity:**
  - **CRITICAL:** **7** (1 unproved headline theorem claim, 3 false displayed statements/inequalities with explicit counterexamples or factor-of-2 errors, 1 factor-of-2 exact coefficient error, and 2 invalid proof arguments).
  - **MAJOR:** **12** (1 four-error figure/caption, 1 broken sub-proof + false rigidity clause in Theorem 12.1(3), 1 wrong cycle-length proof step in Prop 7.1(2), 1 systematic Table 1 Lean-vs.-Paper over-labeling audit, 1 cluster of missing hypotheses in Headline Theorems 1.1/1.2/1.7 & Lemma 11.1, 1 wrong semantic table cross-reference, 1 garbled/unused theorem hypothesis, 1 cluster of strict-vs.-weak & $0/0$ edge cases, 1 bibliography audit with 7 uncited entries & 1 unverified arXiv ID, 1 cross-section/macro notation-collision inventory, 2 verbatim proof duplications, and 1 dual-certificate arithmetic error).
  - **MINOR:** **14**
  - **COSMETIC / Typesetting & TikZ:** **7**

### High-Level Assessment

This monograph presents an ambitious, genuinely original, and remarkably rich body of mathematics spanning asymmetric cone geometry, minimal-support signed orthant-cone covers, complementary-ball pencils, power-ball expansion, endpoint-conditioned walk covariance, directed flag-complex Hodge theory, girth-partition cohomology, analytic resolvent cubics, and recursive maximal-biclique hosts. Crucially, on **epistemic honesty toward open conjectures**, the manuscript passes with flying colors: there are **zero overclaims** toward `LiteralCH3`, weighted-Eulerian $\CH(4)$, or all-$q$ $\CH(q)$, and the five open problems in Appendix B accurately capture the exact remaining mathematical barriers. Furthermore, every single one of the **32 Lean module filenames**, **every Lean declaration name in Table 1**, and **all 16 `Capstone.lean` open goals in Table 2 + Remark B.6** exist verbatim in `LeanCH/DATG/` (totaling 98,598 LoC + 430 LoC capstone). Similarly, every Bernstein polynomial certificate and Möbius cubic identity in §10 and every algebraic identity in §§2, 3, 4, 8.1, 8.2(1)–(2), 8.3, 9.2, 9.3, 13, 14 passed independent symbolic/numerical verification in SymPy and NumPy to exact rationality or machine precision.

However, an adversarial line-by-line audit uncovered **7 critical errors** and **12 major defects**—mostly introduced during monograph synthesis, compression of multiple tracks into unified prose, and statement transcription between introduction, body, figures, and Appendix A. None of these undermines the overarching mathematical architecture, and every single one admits a clean, exact fix provided below.

---

## 2. CRITICAL Issues

### CRIT-1. Unproved Headline Theorem Claim in Theorem 1.2(2)
- **Location:** [sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L99) vs. [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L183-L209).
- **What fails:** Headline Theorem 1.2(2) asserts:
  > *"For $h > 0$, the exact envelope deficit $\Delta = \max\{0, \max_{|\phi|\le 2} D_\phi\}$ equals the minimum $\ell_1$-norm of a horizontal repair vector in a finite simultaneous signed transport over the breakpoint knots."*
  
  Yet the manuscript pledges at [sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L87) that *"Every statement below is proved in full in the referenced section."* In reality:
  1. Neither $D_\phi$ (first defined much later in Theorem 8.3(3), [sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex#L272)), nor $\Delta$, nor "horizontal repair vector", nor "breakpoint knots" appears **anywhere** in §6.
  2. Theorem 6.5 (`thm:signed-transport`, [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L183-L209)) proves **only sufficiency** of a finite simultaneous signed transport for $\PE$ on $[-2,2]$ ($\Delta = 0$), with **no necessity proof** and **no $\ell_1$-repair duality theorem** for $\Delta > 0$.
- **Exact fix:** Either:
  - **(Preferred)** Add the complete LP-duality / necessity proof to Theorem 6.5 in §6 (defining $D_\phi = (1 + \phi^2/4)h - \sum_i |a_i + \phi b_i|$, the breakpoint knots $\{-2, 2\} \cup \{-a_i/b_i \in (-2,2)\}$, and proving $\Delta = \min \{\|r\|_1 : \text{feasible repaired transport}\}$), **or**
  - Rewrite the final sentence of Headline Theorem 1.2(2) to match Theorem 6.5 verbatim: *"Moreover, for any $a, b \in \R^V$ with $\sum_i a_i = 0$ and $h = \sum_i b_i > 0$, the existence of a finite simultaneous signed transport onto a knot partition of $[-2,2]$ certifies $\PE(\theta)$ across all $\theta \in [-2,2]$ (Theorem~\ref{thm:signed-transport})."*

---

### CRIT-2. False Half-Girth $\CH(2m)$ Claim in Both Headline Theorem 1.2 and Theorem 6.1(4)
- **Location:** [sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L96) and [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L31).
- **What fails:** Both lines state that at $q = 2m$, $\PE^{(2m, m)}\bigl(\frac{2(2m-2)}{2m}\bigr)$ on $\QFree(m)$ *"implies both $\CH(m)$ and $\CH(2m)$ on $\QFree(m)$."*
- **Why it is false:** $\CH(2m)$ is **false** on $\QFree(m)$! For every $m \ge 2$, the directed cycle $\vec{C}_{m+1}$ lies in $\QFree(m)$ with $d^+ \equiv 1$, yet $2m \cdot d^+ = 2m \ge m + 1$. The proof ([sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L45)) actually proves $\CH(m)$ on $\QFree(m)$ and $\CH(2m)$ on the **proper subclass** $\QFree(2m) \subseteq \QFree(m)$.
- **Exact fix:**
  - In [sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L96): replace `(and both $\CH(m)$ and $\CH(2m)$ on $\QFree(m)$ when $q = 2m$)` with `(and, when $q = 2m$, the same inequality on $\QFree(m)$ implies both $\CH(m)$ on $\QFree(m)$ and $\CH(2m)$ on $\QFree(2m)$)`.
  - In [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L31): replace `for $q = 2m$, the same inequality on $\QFree(m)$ implies both $\CH(m)$ and $\CH(2m)$ on $\QFree(m)$` with `for $q = 2m$, the same inequality on $\QFree(m)$ implies both $\CH(m)$ on $\QFree(m)$ and $\CH(2m)$ on $\QFree(2m)$`.

---

### CRIT-3. Wrong Definition of $E$ and False Entrywise Inequality in §5
- **Location:** [sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L7-L13) and downstream reference [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L12).
- **What fails:** Equation (5.1) ([sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L7)) defines
  \[
    E := I + A + A^\top - H_2 - H_2^\top, \qquad E_\lambda := E + \lambda(A - A^\top).
  \]
  This definition has both a spurious $+I$ and a missing factor $\frac{1}{2}$ on $(H_2 + H_2^\top)$, causing **three immediate contradictions**:
  1. **False inequality in (5.2) (line 11):** Claims $2E_{1/2} = 2I + 3A + A^\top - 2H_2 - 2H_2^\top \ge I + 3A + A^\top - J$ on $\QFree(4)$. On every strict two-step pair $(i, j) \in N_2 \cup N_2^\top$, the left entry is **$-2$** while the right entry is **$-1$** ($-2 < -1$, **false**).
  2. **Self-contradiction on line 13:** Claims $2E_1 = 4A - H_2 - H_2^\top$, whereas line 7 gives $2E_1 = 2I + 4A - 2H_2 - 2H_2^\top$.
  3. **Cross-section mismatch ([sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L12)):** §6 asserts $\overline{G}_4 = 2E_1$, $\underline{G}_4 = 2E_{1/2}$, and $\underline{G}_3^{(1)} = E_{1/2}$, all of which require $E = A + A^\top - \frac{1}{2}(H_2 + H_2^\top)$ (matching `symCoreMat` in [SkewPencilAndDeletion.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/SkewPencilAndDeletion.lean#L48-L55)).
- **Exact fix:** In [sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L7-L11), replace:
  - Line 7: `E := A + A^\top - \frac{1}{2}(H_2 + H_2^\top), \qquad U := A - A^\top, \qquad E_\lambda := E + \lambda U \quad (\lambda \in \R).`
  - Line 11: `2 E_{1/2} = 3A + A^\top - H_2 - H_2^\top \ge I + 3A + A^\top - J,`
  Then line 13 ($2E_1 = 4A - H_2 - H_2^\top$) and [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L12) hold identically.

---

### CRIT-4. Factor-of-2 Error in the Definition of $\BMHall$ (Refuting Theorem 5.3(2) as Stated)
- **Location:** [sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L94), [L103](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L103), [L124](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L124).
- **What fails:** Line 94 defines $\BMHall$ as
  \[
    |F_P(W)| + |F_Q(W)| \le |W| + \frac{1}{2}\sum_{v \in V} \bigl|d_D^+(v) - d_D^-(v)\bigr| \qquad (\forall W \subseteq H_2(D)),
  \]
  and Theorem 5.3(2) (line 103) claims every finite $\mathrm{TT}$-free oriented digraph satisfies $\BMHall$.
- **Explicit $\mathrm{TT}$-free counterexample:** Take the 3-layer complete bipartite DAG $A \to B \to C$ with $|A| = 1$, $|B| = 100$, $|C| = 1$, having all arcs $A \to B$ and $B \to C$ and no arcs $A \to C$ (hence $\mathrm{TT}$-free). Then $|A(D)| = 200$, $|N_2(D)| = 1$, $|H_2(D)| = 201$, and $\sum_{v \in V}|d_D^+(v) - d_D^-(v)| = 100 + 0 + 100 = 200$. At $W = H_2(D)$, $F_P(H_2) = F_Q(H_2) = A(D)$, so
  \[
    |F_P(H_2)| + |F_Q(H_2)| = 400 \;>\; 301 = 201 + \frac{1}{2}(200) = |H_2| + \frac{1}{2}\sum_{v \in V}|d_D^+(v) - d_D^-(v)|.
  \]
- **Root cause:** Line 122 proves $\sum_{(i,j)\in F_P(W)} a_i + \sum_{(i,j)\in F_Q(W)} b_j \le |W|$. Because $\sum_{(i,j)\in A}(1 - a_i) = \sum_v (d_v^+ - d_v^-)_+ = \frac{1}{2}\sum_v |d_v^+ - d_v^-|$ **and** $\sum_{(i,j)\in A}(1 - b_j) = \sum_v (d_v^- - d_v^+)_+ = \frac{1}{2}\sum_v |d_v^+ - d_v^-|$, summing both defects removes the factor $\frac{1}{2}$, yielding coefficient **$1$**:
  \[
    |F_P(W)| + |F_Q(W)| \le |W| + \sum_{v \in V} \bigl|d_D^+(v) - d_D^-(v)\bigr|.
  \]
  (Note that Lean's `BMHallHolds` in `BHallAndDetuning.lean` uses the sharper per-vertex truncated form $\sum_u (|F_P(W)_u| - (d_u^+ - d_u^-)_+)_+ + \sum_w (|F_Q(W)_w| - (d_w^- - d_w^+)_+)_+ \le |W|$, whose relaxed sum over $V$ likewise has coefficient $1$, not $1/2$.)
- **Exact fix:** Remove `\frac{1}{2}` from line 94 (and optionally state the sharper per-vertex truncated form from `BHallAndDetuning.lean` explicitly), and note at line 124 that $\sum_{F_P}(1 - a_i) + \sum_{F_Q}(1 - b_j) \le \sum_v (d_v^+ - d_v^-)_+ + \sum_v (d_v^- - d_v^+)_+ = \sum_v |d_v^+ - d_v^-|$.

---

### CRIT-5. Factor-of-2 Algebra Error in Theorem 6.2(1) Statement and Proof
- **Location:** [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L54) and [L72](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L72).
- **What fails:** Theorem 6.2(1) states that for $A_0 = \lambda + \frac{q-2}{2}$, $B_0 = \lambda - \frac{q-2}{2}$, $C_0 = (\lambda + q/2)k + 1$, $D_0 = (\lambda - q/2)k - 1$, the leading coefficient of $k$ in $A_0^2 D_0 - B_0^2 C_0$ equals $\frac{1}{2}\bigl[(q-4)(2\lambda)^2 - q(q-2)^2\bigr]$.
- **Exact symbolic calculation:**
  \[
    [k^1](A_0^2 D_0 - B_0^2 C_0)
    = A_0^2\Bigl(\lambda - \frac{q}{2}\Bigr) - B_0^2\Bigl(\lambda + \frac{q}{2}\Bigr)
    = \frac{1}{2}\Bigl[A_0^2(2\lambda - q) - B_0^2(2\lambda + q)\Bigr]
    = \frac{1}{4}\Bigl[(q-4)(2\lambda)^2 - q(q-2)^2\Bigr].
  \]
  Proof line 72 expanded $A_0^2(2\lambda - q) - B_0^2(2\lambda + q) = \frac{1}{2}[(q-4)(2\lambda)^2 - q(q-2)^2]$ and forgot to divide back by $2$. (The threshold $\lambda_{\max}(q)$ is unaffected, but the displayed exact coefficient is wrong by a factor of $2$.)
- **Exact fix:** Change `\frac{1}{2}[(q-4)(2\lambda)^2 - q(q-2)^2]` to `\frac{1}{4}[(q-4)(2\lambda)^2 - q(q-2)^2]` in line 54, and divide by $2$ explicitly in line 72.

---

### CRIT-6. Invalid Blowup Step for Weighted $\PB(k)$ on Eulerian $\Delta^+ \le 2$ Digraphs in Theorem 7.3(1) (Plus Overclaim in Appendix B)
- **Location:** [sec07_power_ball.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L94), [L132](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L132), and [appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L199), [L230](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L230).
- **What fails:**
  1. Theorem 7.3(1) (line 94) asserts **weighted** $\PB(k)$ for *"every $D \in \QFree(k)$ satisfying $\Delta^+(D) \le 2$ and $\delta^-(D) \ge 2$ (or $\Delta^-(D) \le 2$ and $\delta^+(D) \ge 2$, or Eulerian with $\Delta^+(D) \le 2$)."*
  2. Proof line 132 deduces **unweighted** $\PB(k)$ via vertex-minimality ($\delta^+ \ge 2$) and then concludes: *"By Proposition 7.1(1), weighted $\PB(k)$ follows."*
  3. **Why this step is completely invalid:** Proposition 7.1(1) proves blowup equivalence for the **unrestricted** class $\QFree(k)$, which is closed under independent-set blowups $H_0[\overline{K}_{m_u}]$. Independent-set blowups multiply degrees by $m_v$ and **destroy** both $\Delta^+(D) \le 2$ and Eulerianity!
  4. For the first two classes ($\Delta^+ \le 2 \land \delta^- \ge 2$ and $\Delta^- \le 2 \land \delta^+ \ge 2$), $\sum_v d^+ = \sum_v d^-$ immediately forces $D$ itself to be $2$-regular on every vertex, so $p_0 = \frac{1}{n}\one$ certifies weighted $\PB(k)$ directly without Prop 7.1(1). For **Eulerian with $\Delta^+(D) \le 2$**, however, mixed degrees $d^+(v) = d^-(v) \in \{1, 2\}$ occur—and the uniform vector $p_0 = \frac{1}{n}\one$ **fails**! (Explicit example: the 8-vertex Eulerian $\QFree(4)$ digraph with arcs $0 \to \{1,2\}$, $\{1,2\} \to 3$, $3 \to \{4,5\}$, $4 \to 6 \to 0$, $5 \to 7 \to 0$ has $d^+(0) = d^-(0) = 2$ and $|B_3^+(0)| = 5 < 6$, giving $(P_3^\top \one)_0 = +1 > 0$.) Tellingly, Lean's [AllQPowerBall.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/AllQPowerBall.lean#L1625-L1628) proves **only unweighted** $\PB(k)$ for this class (`eulerian_maxDeg2_unweighted_pbK_allK`).
  5. Furthermore, Open Problem B.5 ([appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L199)) and Table 2 ([appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L230)) claim unweighted $\PB(k)$ was proved for *"all $\Delta^+ \le 2$ digraphs"* (dropping Eulerianity / $\delta^- \ge 2$ altogether). Nowhere in the monograph is unweighted $\PB(k)$ proved for arbitrary $\Delta^+ \le 2$ digraphs—Proposition 7.4 proves $\overline{G}_q$, not $\PB(k)$, for $\Delta^+ \le 2$.
- **Exact fix:**
  - In [sec07_power_ball.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L94): state that weighted $\PB(k)$ holds whenever $\Delta^+(D) \le 2$ and $\delta^-(D) \ge 2$ (or $\Delta^-(D) \le 2$ and $\delta^+(D) \ge 2$), since $\sum d^+ = \sum d^-$ forces $2$-regularity; and state **unweighted** $\PB(k)$ for Eulerian $D \in \QFree(k)$ with $\Delta^+(D) \le 2$ (removing the invalid citation of Prop 7.1(1) at line 132).
  - In [appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L199) and [L230](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L230): change `all $\Delta^+ \le 2$ digraphs` to `all Eulerian $\Delta^+ \le 2$ digraphs` (optionally adding that Proposition 7.4 closes unweighted $\overline{G}_q$ on all $\Delta^+ \le 2$ digraphs).

---

### CRIT-7. Broken Proof of $I(\mathrm{ordered\ endpoints}) > 0$ in Theorem 8.2(3)
- **Location:** [sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex#L238) (final two sentences of the proof of Theorem 8.2(3)).
- **What fails:** To prove $I(\mathrm{ordered\ endpoints}) > 0$ for every irreducible nonreversible chain ($0 < u < 1$), line 238 finds a simple directed cycle of length $\ell$ **based at vertex $i$** with distinct forward/backward transition products $v \ne v'$, and concludes:
  > *"Since the diagonal contributes zero to $I(\mathrm{ordered})$, the two directions of this cycle alone contribute at least $\pi_i a u^{\ell-1}(v - v')^2/(v + v') > 0$."*
- **Why this argument is mathematically impossible:** A cycle starting and ending at $i$ has ordered endpoints $(i, i)$, which **lies on the diagonal**! On the diagonal, $p(X_0 = i, X_N = i) = \pi_i Q_{ii} = \pi_i Q^*_{ii} = p'(X_0 = i, X_N = i)$, so the two directions of a cycle based at $i$ contribute **identically zero** to $I(\mathrm{ordered\ endpoints})$! (That lower bound $\pi_i a u^{\ell-1}(v-v')^2/(v+v')$ applies to $I(\mathrm{path})$—and hence to $\mathcal{C}_m(\xi \mid \mathrm{ordered}) = I(\mathrm{path}) - I(\mathrm{ordered})$—not to $I(\mathrm{ordered\ endpoints})$.)
- **Exact fix (2 lines, directly using \eqref{eq:As-identity} proved four lines earlier):** Replace the last two sentences of [sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex#L238) with:
  > *"Finally, for $E = (X_0, X_N)$ we have $p(i, j) = \pi_i Q_{ij}$ and $p'(i, j) = \pi_j Q_{ji} = \pi_i Q^*_{ij}$, so $p(i, j) - p'(i, j) = \pi_i (A_s)_{ij}$. If $P$ is irreducible and nonreversible, then $P - P^* \ne 0$; by \eqref{eq:As-identity} with $a > 0$ and invertible $R, R^*$, we have $A_s = a R(P - P^*)R^* \ne 0$. Hence there exists an off-diagonal pair $(i, j)$ with $p(i, j) \ne p'(i, j)$, giving $I(\mathrm{ordered\ endpoints}) = \frac{1}{2}\sum_{i,j} \frac{\pi_i^2 (A_s)_{ij}^2}{\pi_i(Q_{ij} + Q^*_{ij})} > 0$."*

---

## 3. MAJOR Issues

### MAJ-1. Four Mathematical Errors in Figure 2(a) and Its Caption
- **Location:** [part1_cones_cocycles.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L273-L277) and caption [L302](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L302) (p. 18 of `datg.pdf`).
- **What fails:**
  1. The figure draws $B_{:1} = (2.9, 1.05)$ below $B_{:2} = (1.05, 2.9)$, which has $\det B = 2.9^2 - 1.05^2 > 0$, contradicting both the caption ("$\det B < 0$") and Theorem 4.1's sign $(-1)^{2+1}\det B > 0 \iff \det B < 0$.
  2. With $B_{:1}, B_{:2}$ swapped, the two cones $M_{\{1\}}\R_{\ge 0}^2 = \operatorname{cone}(B_{:1}, e_2)$ and $M_{\{2\}}\R_{\ge 0}^2 = \operatorname{cone}(e_1, B_{:2})$ actually **cover** $\one$ (the rose region) rather than forming the disjoint outer teal wedges!
  3. The caption states that the teal cones carry sign **$+1$** *"since $B_{21} > 0, B_{12} > 0$."* Both facts are wrong: $\det M_{\{1\}} = B_{11} > 0$ and $\det M_{\{2\}} = B_{22} > 0$ (diagonal entries, not off-diagonal!), and because of $(-1)^{|S|} = -1$, both teal cones carry sign **$-1$** (canceling $\R_{\ge 0}^2$'s $+1$ so that $f = 0$ on the teal regions).
- **Drop-in fix:** Swap the ray labels (`B_{:1}` at `(1.05, 2.9)`, `B_{:2}` at `(2.9, 1.05)`), place `$S=\{1\}$` in the upper teal wedge and `$S=\{2\}$` in the lower teal wedge, and rewrite caption (a) as: *"For $h=2$ with $B = K + cJ > 0$ and $\det B < 0$, the cones $M_{\{1\}}\R_{\ge 0}^2$ and $M_{\{2\}}\R_{\ge 0}^2$ (teal) carry sign $-1$ (since $\det M_{\{1\}} = B_{11} > 0$, $\det M_{\{2\}} = B_{22} > 0$, and $(-1)^{|S|} = -1$), canceling $\R_{\ge 0}^2$ ($+1$) outside the rose cone; at $\one$ only $\R_{\ge 0}^2$ ($+1$) and $B\R_{\ge 0}^2$ ($(-1)^2\sgn\det B = -1$) survive, forcing $1 + (-1)^h\sgn\det B = 0$."*

---

### MAJ-2. Broken Restriction Step and Unsupported Equality Rigidity in Theorem 12.1(3)
- **Location:** [sec11_12_hosts.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec11_12_hosts.tex#L101), [L164](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec11_12_hosts.tex#L164), [L199](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec11_12_hosts.tex#L199) (vs. `V48` §3.1, [report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_full_ch_sovereign_v2/report.md#L143-L151)).
- **What fails:**
  1. **Restriction breaks hypothesis (b):** At line 164, the proof restricts to a terminal strong component of $\supp(w)$ in both cases (i) and (ii). For case (ii) (Part (3)), deleting vertices outside a terminal SCC can delete incoming arcs needed for hypothesis (b) (*"every component of $M_w$ is hit by some incoming arc $v \to w$"*). Fortunately, Steps 1–2 never use $w$ or minimality in case (ii): they run directly on all of $F$ using hypotheses (a)–(c) and $M_u \not\subseteq C$, producing a homomorphism $F \to D_{p-1}$, after which Proposition 11.3 gives $\beta(F) \le 2/p$.
  2. **Unsupported equality rigidity in Part (3):** Line 101 claims *"with equality on a smallest support forcing $F \cong C_{2q+1}^{1,2}$ with uniform weights"*—a clause **not present in `V48` §3.1**. First, it says $F \cong C_{2q+1}^{1,2}$ (the entire host $F$) rather than the support. Second, Step 3 (line 199) proves injectivity of $F \to G_0$ by asserting that the antichain-reduced image *"maps back to $G_0$ (hence to $G_k$ by Theorem 11.2(2)), [so] minimality forbids identifying or deleting even a single vertex."* That step relies on $G_0$ embedding into $G_k$ (Part (2)), which does **not** hold for an arbitrary fixed digraph $F$ satisfying (a)–(c).
- **Drop-in fix:** (i) In the proof of Theorem 12.1 (line 164), state explicitly that in case (ii) Steps 1–2 apply directly to $F$ without restricting to $\supp(w)$, yielding $F \to D_{p-1}$ and hence $\beta(F) \le \beta(D_{p-1}) = 2/p$. (ii) Remove the equality-rigidity clause from Part (3) line 101 (keeping it strictly in Part (2) for $G_k$, matching `V48` §3.1), or weaken Part (3)'s equality clause to state only that the antichain-reduced projection of any attaining support maps onto $C_{2q+1}^{1,2}$ with uniform pushforward weights.

---

### MAJ-3. Wrong Cycle-Length Reasoning in Proposition 7.1(2)
- **Location:** [sec07_power_ball.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L29).
- **What fails:** For a shortest walk $w = w_0 \to w_1 \to \dots \to w_\ell = u$ with $w = v$ and $\ell = k$, line 29 writes: *"if $\ell = k$ then $w_{k-1} \in I_D(u) \subseteq I_D(v) = I_D(w)$ yields a directed $2$-cycle (or self-loop), also impossible in an oriented digraph."*
- **Why it is wrong:** For $k \ge 3$, $w_{k-1} \to v = w_0$ closes a directed walk $w_0 \to w_1 \to \dots \to w_{k-1} \to w_0$ of length **$k$** (violating $\QFree(k)$), **not** a $2$-cycle or self-loop (there is no arc $w_0 \to w_{k-1}$ when $k \ge 3$). Only when $k = 2$ is it a $2$-cycle (and when $k = 1$, $v = w_0 \to u$ forms a $2$-cycle with $u \to v$).
- **Drop-in fix:** Replace *"if $\ell = k$ then $w_{k-1} \in I_D(u) \subseteq I_D(v) = I_D(w)$ yields a directed $2$-cycle (or self-loop), also impossible in an oriented digraph"* with *"if $\ell = k \ge 2$ then $w_{k-1} \in I_D(u) \subseteq I_D(v) = I_D(w_0)$ closes a directed walk $w_0 \to \dots \to w_{k-1} \to w_0$ of length $k$, violating $\QFree(k)$ (and if $k = \ell = 1$, $v = w_0 \to u$ together with $u \to v$ forms a directed $2$-cycle)."*

---

### MAJ-4. Over-Broad `Lean 4.35` Labels and Module-Column Mismatches in Appendix A Table 1
- **Location:** [appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L25-L166).
- **What fails:** Line 25 promises that Table 1 explicitly separates machine-checked theorems from paper-only results. While **every** cited filename and declaration name exists verbatim in `LeanCH/DATG/`, an exhaustive check against all `theorem` declarations in `LeanCH/DATG/*.lean` shows that **six Table 1 rows marked `Lean 4.35` cover entire Headline/body theorems whose major sub-parts are actually paper-only (unformalized)**:

| Table 1 Row (`appendices.tex`) | Marked | Formalized in Lean 4.35 | **NOT Formalized (Paper-Only)** |
|---|---|---|---|
| *Missing rows* (§§2–3) | *(omitted)* | `allQ_scalar_transfer`, `coupling_cone_congruence_allQ` | Prop 2.1 (centered Frobenius / Eisenstein), Prop 2.3 (Hermitian $\Lambda_{\pi/3}$ & Paley $D_{2p}$ collapse), Prop 3.3 (mixed Perron), Prop 3.4(3) (same-graph Hoffman circulation) |
| Complementary-ball pencil (Thm 1.2), [L92–95](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L92-L95) | `Lean 4.35` | Thm 6.1, Thm 6.2(2), Thm 6.3(1,2,4), Thm 6.5 | Thm 6.2(1) ($D_{21}$ orbit), Thm 6.2(3) (PKER failure), Thm 6.2(4) ($\mathrm{Band}_d$), Thm 6.3(3) (cyclic-block transfer) |
| Walk covariance (Thm 1.3), [L107–114](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L107-L114) | `Lean 4.35` | Thm 8.1(1,3), Thm 8.2(2) lower $1/16$, Thm 8.2(3) $A_s$ identity, Thm 8.3(1) packing, Thm 8.3(2) lower bound & gap-to-survival, Thm 8.3(3) | Thm 8.1(2) ($\Theta(t^k)$ filtration), Thm 8.1(4) (geom. amplification), Thm 8.2(1) (long-time $\epsilon$-expansion), Thm 8.2(2) (4-state sharpness & $\rho^4$ upper bound), Thm 8.2(3) ($I(\mathrm{ordered}) > 0$), Thm 8.3(1) (geodesic clique), Thm 8.3(2) ($2^d$ upper bound) |
| Tournament DTM & $2/\sqrt{3}$ (Thm 1.4), [L115–118](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L115-L118) | `Lean 4.35` | Thm 9.1(1), Thm 9.2(1,2), discrete circ-span | Thm 9.1(2) (Sion minimax duals & $T_{2m+1}^{\mathrm{rot}}$), Thm 9.2(3) (skew-spectral trace & Paley $n \ge 19, 67$), Thm 9.2(4) (randomized quicksort & $\tau_3^* \le (n^2-1)/32$) |
| Girth-partition cohomology, [L123–126](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L123-L126) | `Lean 4.35` | Thm 10.1(1), Thm 10.1(2) $\mathcal{C}_{21}^\bullet/\mathcal{M}_4^\bullet/\mathcal{C}_{12}^\bullet$, Thm 10.1(4), gap-connectivity | Thm 10.1(2) (4-term $H^1$ filtration), Thm 10.1(3) ($F_t$ direct-sum functor), Thm 10.1(5) ($\kappa_{\mathrm{vert}} \ge K_0 - c$ & diagonal-commutator kernel) |
| Fredholm Taylor & resolvents, [L127–130](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L127-L130) | `Lean 4.35` | Thm 10.2(1) $b_j^{[q]}$ & tail sign, Thm 10.2(2a) LHP Mobius, Thm 10.2(3) Riccati & congruence, Prop 10.3(2–4) | Thm 10.2(1) ($R_*^{(3)}, R_*^{(4)}$ roots), Thm 10.2(2b) (symmetric Goodman), Thm 10.2(2c) (full RHP closure), Prop 10.3(1) (equalized $\|G_P\|_F^2, \|K_P\|_F^2$) |
| Host tower & window bound, [L134–137](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L134-L137) | `Lean 4.35` | Thm 11.2(1–3) | Thm 11.2(4) (probabilistic $M$-vertex subsample bound) |

- **Unused modules listed in column 2 of Table 1:**
  - [appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L85): lists `BHallAndDetuning.lean`, but none of the row's 3 declarations live there.
  - [appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L89): lists `SixRegularCH4AndBHall.lean`, but none of the row's 4 declarations live there.
  - [appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L97): lists `IrregularPKERAndStrongPE.lean`, but none of the row's 5 declarations live there.
- **Drop-in fix:** Label partially formalized multi-part rows honestly as `Lean 4.35 + Paper` (or split into explicit `Lean 4.35` and `Paper` sub-rows specifying exact theorem part numbers, e.g. `Thm. 9.2(1)–(2)` vs. `Thm. 9.2(3)–(4)`), add `Paper` rows for Props 2.1, 2.3, 3.3, 3.4(3), and remove the three unused module entries from column 2 (or add representative declarations from those modules to column 3).

---

### MAJ-5. Missing Hypotheses in Headline Theorems 1.1, 1.2, 1.7, Lemma 11.1, and Proof of Theorem 6.3(2)
- **Locations:**
  - [sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L90-L92) and [sec11_12_hosts.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec11_12_hosts.tex#L13): omit **$h \ge 1$** (Theorem 4.1 rightly includes $h \ge 1$; for $h = 0$, $(-1)^{0+1}\det K = -1 < 0$). Also [sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L92) omits **"vertex-minimal $q$-free"** for the zero-diagonal $K = A - bJ$ cycle-length $\ge q + 1$ conclusion.
  - [sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L96), [L99](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L99): preamble allows $q \ge 3, 1 \le r \le \lfloor q/2 \rfloor$, and item (2) asserts height-3 DAGs and $H_r$-saturated DAGs on $|\phi| \in [\phi_{\min}(q), 2]$ without restricting to **$q \ge 4$ and $2 \le r \le \lfloor q/2 \rfloor$** (as required in Theorem 6.3: $\phi_{\min}(3)$ is imaginary, and at $r = 1$ height-3 DAGs satisfy $N_1 = 0 \ne N_{q-1}$).
  - [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L160): proof of Theorem 6.3(2) (stated for $q \ge 4$) invokes Theorem 6.2(2) (stated for $q \ge 5$, with $q = 4$ only inside a parenthetical note) and omits the continuity limit $\phi \downarrow 0$ at $q = 4$ (where $\phi_{\min}(4) = 0$ corresponds to $\lambda \to \infty$).
  - [sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L132) and [sec13_14_winding.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec13_14_winding.tex#L417): omit **$q \ge 3$** in Theorem 1.7 and Theorem 14.2 (proof line 475 uses $N = 2q + 1 \ge 7$ and cites Theorem 12.1 which requires $q \ge 3$).
- **Drop-in fix:** Insert `$h \ge 1$` in Thm 1.1 & Lemma 11.1(2); add `for a vertex-minimal $q$-free support` in Thm 1.1; add `For $q \ge 4$ and $2 \le r \le \lfloor q/2 \rfloor$,` at the start of Thm 1.2(2); explicitly state Theorem 6.2(2) for $q \ge 4$ (with $\phi_{\min}(4) = 0$) and add `and by continuity at $\phi = 0$ when $q = 4$` at [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L160); and add `Fix an integer $q \ge 3$` to Thm 1.7 & Thm 14.2.

---

### MAJ-6. Wrong Semantic Table Cross-Reference in Appendix A
- **Location:** [appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L9).
- **What fails:** Reads `(listed in Section~\ref{app:open} and Table~\ref{tab:lean-index})`. `Table~\ref{tab:lean-index}` is **Table 1** (the Lean theorem index), whereas the 16 `Capstone.lean` open goals are listed in **Table 2** (`Table~\ref{tab:open-summary}`)! Also uses `Section~\ref{app:open}` instead of `Appendix~\ref{app:open}`.
- **Drop-in fix:** Change to `(listed in Appendix~\ref{app:open} and Table~\ref{tab:open-summary})`.

---

### MAJ-7. Garbled / Unused Hypothesis in Theorem 8.1(3) (Prefix Congestion)
- **Location:** [sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex#L38-L41) and [L111](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex#L111).
- **What fails:** Line 38 hypothesizes: *"Suppose every vertex is reachable within distance $k - 1$ from at least one root in a support of a probability vector $a = (a_o)_{o \in V}$."* Yet $a$ never appears in \eqref{eq:prefix-congestion}, the proof (line 111) discards it and defines $a_o = \pi_o \beta_o / \sum_{o'} \pi_{o'} \beta_{o'}$, and the stated reachability condition does not even ensure $\sum_o \pi_o \beta_o > 0$ (which holds iff at least one *single* root reaches all vertices within distance $k - 1$).
- **Drop-in fix:** Replace lines 38–41 with: *"Writing $Z_{oi} = \sum_{0 \le \ell < k} t^\ell P^\ell_{oi}$ and $\beta_o = \min_{i \in V} Z_{oi}/\pi_i$, we have \eqref{eq:prefix-congestion} unconditionally (with strictly positive right-hand side whenever $k - 1 \ge \mathrm{rad}^+$)."*

---

### MAJ-8. Unqualified "Strictly" in Theorem 8.1(1) and $0/0$ Edge Cases in Theorem 9.3(2)
- **Locations:** [sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex#L26) and [sec09_hodge.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec09_hodge.tex#L321-L328).
- **What fails:**
  1. [sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex#L26) asserts that refining the endpoint observation **strictly** increases $J^\top \diag(z)^{-1} J$ in PSD order. If refined conditional means coincide inside coarse fibers, the increment is $0$, so the monotonicity is **weak** ($\succeq$, matching proof line 69).
  2. [sec09_hodge.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec09_hodge.tex#L323-L326) writes $\frac{t_3(W,x)}{6\bar a \lambda_{\max}^{\mathrm{up}}} + \frac{\|\delta_0^* u\|_x^2}{\bar a \lambda_{\max}^{\mathrm{down}}}$ without requiring $\bar a > 0$ (at least one edge) or handling $\lambda_{\max}^{\mathrm{up}} = 0$ (triangle-free graphs—including $k = 1$ in Theorem 9.3(3), where $W = C_n^{\pm 1}$ has $t_3 = \lambda_{\max}^{\mathrm{up}} = 0$, producing $0/0$!).
- **Drop-in fix:** Replace `strictly increases` with `weakly increases` (or `increases in positive semidefinite order, strictly unless the refined conditional means are constant on every coarse fiber`) in §8; add `Assume $\bar a > 0$ (at least one edge), with the convention $0/0 = 0$ whenever $\lambda_{\max}^{\mathrm{up}} = 0$ or $\lambda_{\max}^{\mathrm{down}} = 0$` in Theorem 9.3(2).

---

### MAJ-9. Bibliography Audit: 7 Uncited Entries, Unverified arXiv ID, and Missing Metadata
- **Location:** [references.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/references.tex#L1-L118).
- **What fails:**
  1. **7 of 23 bibliography entries are never cited anywhere in the monograph:** `CSS2008`, `HHK2007`, `HKN2017`, `Hoffman1960`, `Razborov2013`, `Shen2000`, `Shen2002`. In particular, Hoffman's circulation theorem is explicitly invoked at [part1_cones_cocycles.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L181) **without** `\cite{Hoffman1960}`!
  2. **Unverified / potentially fabricated arXiv ID (`Zhou2026`, [references.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/references.tex#L116)):** Cites `arXiv:2611.38525v3 [cs.CC], December 7, 2026`. By contrast, [OpenAI-ATG-20261211.pdf](file:///c:/Users/briel/OneDrive/Documents/lean-ch/output/pdf/ch3-atg/OpenAI-ATG-20261211.pdf) (ref. `[45]`, p. 104) cites H. Zhou simply as `preprint, 2026`, and `2611.38525` appears nowhere else in the entire workspace (moreover, 38,525 submissions in a single arXiv month is implausibly high). Also check the date of `ATG` ([references.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/references.tex#L81): `December 9, 2026` vs. filename `20261211`).
  3. **Incomplete bibliographic metadata:** 21 of 23 entries omit volume and page numbers (only `KBS1940` includes them).
- **Drop-in fix:** Add `\cite{Hoffman1960}` at [part1_cones_cocycles.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L181); cite `CSS2008, HHK2007, HKN2017, Razborov2013, Shen2000, Shen2002` in a brief historical context paragraph in §1 (or remove uncited entries); verify `arXiv:2611.38525v3` and revert `Zhou2026` to `preprint, 2026` (matching ATG `[45]`) if unconfirmed; supply complete volume/page metadata for all published entries.

---

### MAJ-10. Cross-Section and Macro-Level Symbol Collisions
- **Locations:** [datg.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/datg.tex#L117-L119) and across §§1–14.
- **Genuine collisions that create mathematical ambiguity:**
  1. **Macro collision `\lex` = `\circ`:** [datg.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/datg.tex#L118) defines `\lex` as `\circ` (lexicographic product $G \circ H$, $C_4^{\circ 3}$), directly colliding with `\circ` as entrywise Hadamard product ($A \circ A^\top = 0$, $P \circ r$, $H_2 \circ H_2^\top = 0$).
  2. **Macro collision `\op` = `\rev` = `\mathrm{op}`:** [datg.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/datg.tex#L117-L119) renders operator norm $\|\cdot\|_{\mathrm{op}}$, reversed digraph $D^{\mathrm{op}}$, and reflected interval $I_v^{\mathrm{op}}$ identically.
  3. **$H_r$:** Cumulative $r$-step out-ball indicator throughout §§1–10 vs. Fejér polynomial $\sum_{j=2}^{r-1}(1 - j/r)z^j$ in Lemma 13.3 & Theorem 13.4 (and $H_v$ = ordered interval hull in §12).
  4. **$G_2$ / $G_k$:** $G_2$ is the symmetric $2$-hole graph in §§3, 10 vs. the depth-$2$ recursive host in §§11–14 (while $G_{a,b} = qA - H_a - H_b^\top$ in §§6–7).
  5. **$L$:** $L_D = I + (q-1)A + A^\top - J$ (§3.1), scalar $\one^\top K_D^{-1}\one$ (§§3.2, 4, 11.1), routing load (§8.1), stationary projection $\one\pi^\top$ (§8.2), directed line-graph functor $L(F)$ (§§11–14), and row loss $L_i$ (§14.1).
  6. **$\Psi$:** $\MEQC2$ deficit $\Psi(D)$ (§5) vs. Huber-tilt functional $\Psi(T, X, w)$ (§§8.3, 9.1) vs. unit embedding $\Psi_{(i,x)}$ (§2).
  7. **$p$ and circumference $2q+1$:** Density $(d+1)/n$ (§2), dual vector $A^{-\top}\one$ (§§3, 4, 11, 13, 14), prime $p \equiv 3 \pmod 4$ (§§2, 9), **and** circumference $p = 2q+1$ in §12—while §11 calls the same circumference $p_0 = 2q+1$ and §14 calls it $N = 2q+1$!
  8. **$B$:** $I + A$ (§2), $K + cJ$ (§4), $P \circ r$ (§8.2), $v^\perp$-compression (§10.2), middle subwalk mask (§12.2), and marked winding-jump edge set (§14.2).
- **Drop-in fix:** Change `\rev` to `\mathrm{rev}`, replace `\lex` by `\mathbin{\wr}` or `\diamond` (or use `G[H]` consistently), rename the Fejér polynomial $H_r(z)$ in §13 to $Q_r(z)$ or $\Phi_r(z)$, unify the circumference as $N = 2q+1$ across all of §§11–14, and add brief local-notation conventions at the start of Parts III and IV.

---

### MAJ-11. Verbatim Redundant Proof Duplications Across Sections
- **Locations:**
  1. [sec11_12_hosts.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec11_12_hosts.tex#L13-L28) (Lemma 11.1(2)–(3)) re-states and re-proves Theorem 4.1 ([part1_cones_cocycles.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L199-L229)) and Corollary 4.2(2) ([part1_cones_cocycles.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L235-L242)) from scratch in a compressed 10-line repeat (while accidentally dropping $h \ge 1$).
  2. [sec07_power_ball.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L278-L284), [L303-L321](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L303-L321) (Theorem 7.6(2)) repeats almost word-for-word the entire Hamidoune submodular-atom proof of Theorem 5.3(3) ([sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L104), [L126-L136](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L126-L136)).
- **Drop-in fix:** In §11.1, keep only part (1) (strictification) in Lemma 11.1 and cite Theorem 4.1 + Corollary 4.2(2) directly. In §7 Theorem 7.6(2), cite Theorem 5.3(3) directly and retain only the 4-line Cayley specialization $|ST \setminus S| \ge |T|, |TS \setminus S| \ge |T|$.

---

### MAJ-12. Arithmetic Error and $m = 1$ Edge Case in the $T_{2m+1}^{\mathrm{rot}}$ Dual Certificate
- **Location:** [sec09_hodge.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec09_hodge.tex#L128).
- **What fails:** For the dual certificate on $T_{2m+1}^{\mathrm{rot}}$ ($m \ge 1$, $d = \lfloor m/2 \rfloor$), line 128 writes: *"assign $y_C = 2$ to the $2m + 1$ translates of each cycle $(k, m + 1 - k, m)$ ($1 \le k \le d$), and if $m = 2d + 1$ also $y_C = 1$ to the $2m + 1$ translates of $(d+1, d+1, m)$. Every step $1, \dots, m$ receives $(\partial_2^{\cyc} y)_e \ge 2$ (step $m$ receives $m + 1 \ge 2$, the others exactly $2$)."*
- **Two exact slips (verified symbolically):**
  1. For $k = 1$, the cycle $(1, m, m)$ uses step $m$ **twice** (contributing $4$, not $2$), so step $m$ actually receives **$m + 2$** (not $m + 1$) for every $m \ge 1$ ($3, 4, 5, 6, 7, 8$ for $m = 1, \dots, 6$).
  2. For $m = 1$ ($T_3^{\mathrm{rot}}$), the three cyclic translates of $(1, 1, 1)$ are the **same single 3-cycle** $\{0, 1, 2\}$ (not $3$ distinct cycles), so assigning $y_C = 3$ to that single cycle gives $(\partial_2^{\cyc} y)_e = 3$ (not $2$) and $\sum_C y_C = 3 = \binom{3}{2}$.
- **Drop-in fix:** Note `$m = 1$ trivially via $y_C = 3$ on the unique $3$-cycle`, and for $m \ge 2$ replace `step $m$ receives $m + 1 \ge 2$` with `step $m$ receives $m + 2 \ge 4$ (since the $k = 1$ cycle $(1, m, m)$ uses step $m$ twice)`.

---

## 4. MINOR Issues

1. **Abandoned draft construction left in proof ([sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L35-L39)):** Proof of Prop 5.1(1) builds $\widehat{D}$ on shifts $1 \dots k$ with $h = qk + 1$, computes its degrees, and then switches mid-paragraph (*"More cleanly, leave shift $s = 1$ complete ... with $h = q(k+1) + 1$"*). Delete the first construction and present only the $h = q(k+1) + 1$ version.
2. **Missing subscript ([sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L71)):** `$|U \cap R_j|$` should be `$|U_j \cap R_j|$`.
3. **Orientation note in Thm 5.3(1) proof ([sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L109)):** Clarify why $k \ne x$ for $k \in O_D(T_x) \setminus O_D(x)$ (since $T_x \subseteq O_D(x)$ and $D$ is oriented, $x \notin O_D(T_x)$).
4. **Inaccurate parenthetical justification in Thm 5.3(2) proof ([sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L113), [L122](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex#L122)):** Line 122 states *"while arcs in only one set contribute $\le 1$ to $|W \cap A|$ or $p_{ij}/q_{ij}$ to $|W \cap N_2|$"*—inaccurate because $a_i$ can exceed $p_{ij}$, whereas $a_i \le 1$ is already covered by the arc's $+1$ contribution to $|W \cap A|$. Also note at line 113 that $p_{ij}/d_j^+$ (resp. $q_{jk}/d_j^-$) is evaluated only when $j \to k$ (resp. $i \to j$), so $d_j^+ \ge 1$ (resp. $d_j^- \ge 1$).
5. **Zero-weight block division in Thm 6.3(3)(a) proof ([sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L166)):** Normalizing $\hat{y}^{(i)} = y^{(i)} / \one^\top y^{(i)}$ divides by $0$ if a block has $w_i = 0$. Add: `"(taking any $\hat{y}^{(i)} \in \Delta_{D_i}$ if $w_i = 0$)"`.
6. **Two one-line clarifications in Thm 7.3(2) proof ([sec07_power_ball.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L155)):** For $r \ge 2$, note explicitly that $S \cap B_{r-1} \supseteq S \cap O_D(u) \ne \emptyset$ (from $b(S) = 2 < 3$) and no arc from $S \cap B_{r-1}$ enters $u$ (by $\QFree(k)$, since $r \le j - 1 \le k - 1$).
7. **Missing singleton-SCC case in Prop 7.4 proof ([sec07_power_ball.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L224)):** After restricting to a terminal SCC $S$, handle the trivial case $|S| = 1$ ($d_D^+(u) = 0 \implies (\overline{G}_q \one)_u = 0$) before splitting into $d_D^+(u) = 1$ vs. $2$-out-regular.
8. **Domain remark at $q = 2$ in Thm 7.6(1) ([sec07_power_ball.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L271), [L277](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex#L277)):** Theorem 7.6 states $q \ge 2$ and cites $M_{\mathrm{comp}}^{(q,r)}$, whereas §6 defined $M_{\mathrm{comp}}^{(q,r)}$ for $q \ge 3$ (noting at $q = 2, r = 1$ that $M_{\mathrm{comp}}^{(2,1)} = A - A^\top$ still holds by the same formula).
9. **Index range in $\mathcal{E}_b(\gamma)$ ([sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex#L256)):** Restrict the sum explicitly to $1 \le |J| \le b$ to avoid $0/0$ when $|J| > b$ (where $(b)_{|J|} = 0$ and $p_J = 0$).
10. **Clarify $B_{p,p}$ hypothesis for $\mathcal{C}_{12}^\bullet(B, B)$ in Thm 10.1(3) ([sec10_resolvent.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L45), [L66](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L66)):** Since $\mathcal{C}_{12}^\bullet(B, B)$ takes a single matrix $B \in \F^A$ rather than a pair $(U_{\mathrm{mat}}, V_{\mathrm{mat}})$, clarify that the $\dim H^0(\mathcal{C}_{12}^\bullet)$ monotonicity requires $H^0(\mathcal{C}_{12}^\bullet(B_{p,p}, B_{p,p})) = 0$ for $p \ge 1$ (e.g., $B_{p,p} = A(J(b,a))$).
11. **Field-size requirement for "generic $V_{\mathrm{mat}} \in \F^A$" in Thm 10.1(4)–(5) ([sec10_resolvent.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L49), [L53](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L53), [L70](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L70), [L76](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L76)):** Over a small finite field such as $\F_2$, generic nonvanishing of $(V_{\mathrm{mat}}^2)_{ij}$ on $N_2$ (or Edmonds' generic rank) fails when a pair has an even number of $2$-paths; specify that $\F$ is infinite (or sufficiently large).
12. **Three edge-case polish items in Thm 10.2 ([sec10_resolvent.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L93), [L100](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L100), [L111](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L111), [L140](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex#L140)):** (a) Line 93 states $R_*^{(3)}(a)$ for $a \in (1/3, 1/2]$ while line 100 includes $a = 1/3$ (it holds on $[1/3, 1/2]$ since $b_4^{[3]}(1/3) = 1/27 > 0$); (b) line 111 should note $2/0 = +\infty$ when $g - g^2 - 2\sigma^2 = 0$ (e.g., regular half-diagonal tournaments); (c) line 140 should add `(since $M_R \ge 0$ entrywise)` to justify $0 \le 2\tr(M_R^3)$.
13. **Direction of spreading step in Thm 13.1 proof ([sec13_14_winding.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec13_14_winding.tex#L74)):** Write `for $0 < y_a \le y_b < 1$, replacing $(y_a, y_b)$ by $(y_a - \varepsilon, y_b + \varepsilon)$` (moving them apart, not arbitrarily regardless of order).
14. **Row-vs.-column transpose slip in Headline Theorem 1.3 ([sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex#L104)):** Writes `$\pi B = 0$` instead of `$\pi^\top B = 0$` (contrast Theorem 8.2(1), [sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex#L149)).

---

## 5. COSMETIC / Typesetting & TikZ Notes

1. **Figure 2(a) (p. 18, [part1_cones_cocycles.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L277)):** In addition to fixing the swapped rays/signs (MAJ-1), the label `$S=\{2\}$` at `(0.42, 2.45)` overlaps both the $y_2$-axis and the upper ray; place the two wedge labels cleanly inside the teal interiors.
2. **Figure 3(a) (p. 29, [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L100)):** The formula `$r < d \le q - r$` slightly overflows the left and right edges of the Middle shell rectangle (`1.8cm` wide); widen the middle box to `2.2cm` or set `\scriptsize`.
3. **Figure 3(b) (p. 29, [sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L118), [L124](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex#L124)):** The vertical dashed teal line at $x = 3.95$ ($\phi(\overline{G}_q)$) cuts directly through the text `margin 16/q^2` centered at `(3.8, 0.52)`. Shift the label right to `(4.45, 0.52)` or left to `(3.30, 0.52)` with a white/teal background fill.
4. **Figure 4(a) (p. 58, [sec09_hodge.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec09_hodge.tex#L156-L158)):** The sloped labels `$\partial_2^{\mathrm{tr}}$` and `$d_1^{\mathrm{cyc}}$` sit slightly cramped between `C^1(T)` and the right boxes; increase horizontal separation from `2.65` to `3.10`.
5. **Figure 5(b) (p. 90, [sec13_14_winding.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec13_14_winding.tex#L376-L382)):** The five tick marks at `0.4, 1.6, 2.8, 4.0, 5.2` do not align with the four axis labels placed at `0.4` ($a$), `2.05` ($d$), `3.35` ($a+2$), `5.15` ($d+2$). Align the tick positions to the labeled coordinates (or draw a uniform integer grid matching the labeled endpoints).
6. **Appendix A LoC figure & label phrasing ([appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L3), [L9](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L9)):** Actual LoC across the 32 library modules is **98,598** lines ("over 98,000 lines" is tighter than "over 90,000 lines"). Use `Appendix~\ref{app:open}` consistently rather than `Section~\ref{app:open}`.
7. **Part III narrative bridge:** Adding a short 1-paragraph roadmap at the opening of Part III explaining how walk-observation covariance (§8), directed flag Hodge theory (§9), and girth-partition cohomology / analytic resolvents (§10) interlock would smooth the transition across its three distinct technical domains.

---

## 6. Section-by-Section Sign-Off Table

| Section / File | Verdict | Key Findings |
|---|---|---|
| **§1. Introduction** ([sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex)) | **Revise (Critical)** | CRIT-1 (unproved Thm 1.2(2) repair equality), CRIT-2 (false $\CH(2m)$ on $\QFree(m)$), MAJ-5 (missing hypotheses in Thms 1.1, 1.2, 1.7), Minor-14 ($\pi B$ vs. $\pi^\top B$). Strong §1.1 miniature example & epistemic honesty. |
| **§2. Orientation barriers** ([part1_cones_cocycles.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L1-L82)) | **Pass (Minor)** | Props 2.1 & 2.3 (incl. $C_4^{\circ 3}$, Paley $D_{2p}$, $D_{10}$) verified exact in SymPy/NumPy. Fix `\lex` = `\circ` collision (MAJ-10) & add to Table 1 (MAJ-4). |
| **§3. Cocycles & equalizers** ([part1_cones_cocycles.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L84-L193)) | **Pass (Minor)** | Thm 3.1, Prop 3.3, Prop 3.4 all mathematically airtight. Add `\cite{Hoffman1960}` at L181 (MAJ-9) and Table 1 coverage (MAJ-4). |
| **§4. Minimal-support dets & Schur** ([part1_cones_cocycles.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/part1_cones_cocycles.tex#L195-L319)) | **Revise (Major)** | Thm 4.1, Cor 4.2, Thm 4.3 proofs are completely rigorous & faithful to `V47`/`V48`, **except** Figure 2(a) & caption have 4 mathematical errors (MAJ-1) + TikZ overlap (Cosmetic-1). |
| **§5. Half-radius & Sylvester** ([sec05_half_radius.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec05_half_radius.tex)) | **Revise (Critical)** | CRIT-3 (wrong $E$ def & false eq. (5.2)), CRIT-4 (factor-of-2 false $\BMHall$ formula with explicit counterexample), Minors 1–4. Thm 5.2 (Sylvester–König–Hall & Vandermonde nilpotent chain) and Prop 5.1(2)–(3) are airtight. |
| **§6. Complementary-ball pencils** ([sec06_complementary.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec06_complementary.tex)) | **Revise (Critical)** | CRIT-1 (Thm 6.5 lacks necessity / repair equality claimed in Thm 1.2(2)), CRIT-2 (false $\CH(2m)$ on $\QFree(m)$), CRIT-5 (factor-of-2 coeff error in Thm 6.2(1)), MAJ-5 ($q=4$ continuity in Thm 6.3(2)), Minor-5 ($w_i = 0$ in Thm 6.3(3)(a)), Cosmetics 2–3 (Fig 3). |
| **§7. Power-ball & Cayley** ([sec07_power_ball.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex)) | **Revise (Critical)** | CRIT-6 (invalid Prop 7.1(1) blowup step for weighted $\PB(k)$ on Eulerian $\Delta^+ \le 2$), MAJ-3 (wrong cycle-length step in Prop 7.1(2)), MAJ-11 (duplicate Hamidoune proof), Minors 6–8. Thm 7.3(2) ($3$-regular), Thm 7.3(3) ($k$-unambiguous KL), and Lemma 7.5 (Kneser) are rigorous and impressive. |
| **§8. Walk-observation covariance** ([sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex)) | **Revise (Critical)** | CRIT-7 (broken diagonal-cycle proof of $I(\mathrm{ordered}) > 0$ in Thm 8.2(3)), MAJ-7 (garbled $a$-hypothesis in Thm 8.1(3)), MAJ-8 ("strictly" in Thm 8.1(1)), Minor-9. All other formulas (incl. 4-state $1/16$ sharpness, parabolic sandwich, Huber-tilt 4-Lipschitz) verified exact. |
| **§9. Simplicial Hodge theory** ([sec09_hodge.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec09_hodge.tex)) | **Revise (Major)** | MAJ-8 ($0/0$ edge cases in Thm 9.3(2)), MAJ-12 ($m+1$ vs $m+2$ and $m=1$ in $T_{2m+1}^{\mathrm{rot}}$ dual), Cosmetic-4 (Fig 4(a)). Core Hodge split, $2/\sqrt{3}$ theorem, Paley separation, quicksort closure, and circulant SOS identity verified exact! |
| **§10. Girth cohomology & resolvents** ([sec10_resolvent.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex)) | **Pass (Minor)** | All Bernstein certificates, LHP/RHP Möbius cubics, $F_t$ excess shift $-20t$, Riccati Lyapunov law, and Prop 10.3 verified exact in Python! Fix Minors 10–12 (field size for genericity, $\mathcal{C}_{12}^\bullet$ block hypothesis, $a=1/3$ & $G_P=0$ edge notes). |
| **§11. Right adjoint & host tower** ([sec11_12_hosts.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec11_12_hosts.tex#L1-L83)) | **Revise (Major)** | MAJ-5 (missing $h \ge 1$ in Lemma 11.1(2)), MAJ-11 (verbatim duplicate of Thm 4.1 proof). Thm 11.2 & Prop 11.3 are completely faithful to `V47` and airtight. |
| **§12. Breaching depth $2q-1$** ([sec11_12_hosts.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec11_12_hosts.tex#L85-L204)) | **Revise (Major)** | MAJ-2 (broken terminal-SCC restriction & unsupported equality rigidity in Thm 12.1(3) vs `V48` §3.1), MAJ-10 ($p = 2q+1$ collision). Parts (1)–(2), $J_\ell$ lifting, subwalk factorization, and the opposite-order predecessor proof are crystal-clear and faithful to `V48`. |
| **§13. Word counting & nonreal modes** ([sec13_14_winding.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec13_14_winding.tex#L1-L280)) | **Pass (Minor)** | Thm 13.1, Prop 13.2, Lemma 13.3 (identities verified exact in SymPy), and Thm 13.4 (incl. Jordan-block Schur orthogonality) are rock solid and 100% faithful to `V47`/`V48`. Fix Minor-13 & rename $H_r(z)$ (MAJ-10). |
| **§14. Common-parent energy & winding** ([sec13_14_winding.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec13_14_winding.tex#L282-L496)) | **Revise (Major)** | Prop 14.1 & Thm 14.2 (incl. reflected interval $[-a_v, k - d_v]$) are brilliant and faithful to `V48`. Fix MAJ-5 (missing $q \ge 3$ in Thm 14.2) and Cosmetic-5 (Fig 5(b) tick alignment). |
| **Appendix A: Lean 4 formalization** ([appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L1-L167)) | **Revise (Major)** | All 32 modules & all cited declarations exist verbatim! Fix MAJ-4 (over-broad `Lean 4.35` labels & 3 unused modules) and MAJ-6 (`Table~\ref{tab:lean-index}` $\to$ `Table~\ref{tab:open-summary}`). |
| **Appendix B: Open problems** ([appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L169-L241)) | **Revise (Critical)** | All 16 `Capstone.lean` goals verified exact. Fix CRIT-6 overclaim (`all $\Delta^+ \le 2$ digraphs` $\to$ `all Eulerian $\Delta^+ \le 2$ digraphs` at L199, L230). |
| **References** ([references.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/references.tex)) | **Revise (Major)** | MAJ-9: 7 uncited entries, unverified `arXiv:2611.38525v3` on `Zhou2026`, missing volume/page numbers on 21 entries. |

---

## 7. Stylistic Comparison vs. `OpenAI-ATG-20261211.pdf`

### What Works Brilliantly (Already at ATG / *Annals* Standard)
1. **Architectural Parity & Opening Motif:** The 4-part, ~100-page `amsart` monograph structure (98 pp vs. ATG's 104 pp), clean numbering conventions, and §1.1 motivating miniature example (Figure 1 directly paralleling ATG §1.1's unit-wire vs. equilateral-triangle jump) immediately establish DATG as an authentic companion monograph to ATG.
2. **Self-Contained Elementary Proofs:** Like ATG, DATG refuses black boxes—proving Kneser's addition theorem from scratch (Lemma 7.5), establishing minimal-support determinant signs via a completely elementary signed orthant-cone Laplace transform without degree theory (Theorem 4.1), and giving explicit rational Bernstein certificates throughout §10.
3. **Epistemic Discipline:** DATG matches (and in Appendix B arguably surpasses) ATG's transparent separation of unconditionally proved theorems, sharp obstructions (e.g., Paley $D_{2p}$, $D_{21}$, $\mathrm{Band}_d$, the $1/16$ 4-state chain, and the depth-$2q$ gap boundary), and unresolved conjectures.
4. **Visual Pedagogy:** The 5 TikZ figures (especially Figures 1, 3, 4, 5) provide intuitive geometric anchors that ATG lacked—once the mathematical errors in Figure 2(a) and layout glitches in Figures 3 and 5(b) are fixed, they will be a genuine asset.

### Concrete Tightening Needed to Match ATG's Publication Polish
1. **Headline-to-Body Exactness:** In ATG, every clause of the Introduction's headline theorems matches its body theorem to the last quantifier. Fixing CRIT-1, CRIT-2, and MAJ-5 will bring DATG to the same uncompromising standard.
2. **Eliminate Duplicated Proofs:** ATG never re-proves an earlier theorem. Removing the verbatim repeats in §7 (Hamidoune atom) and §11.1 (signed orthant-cone Laplace transform) will save ~2.5 pages and immediately tighten the monograph's narrative arc.
3. **Global Notation Hygiene:** ATG maintains stable global notation across 104 pages. Resolving the macro collisions (`\lex` vs. Hadamard `\circ`, `\rev` vs. `\op`), renaming the §13 Fejér polynomial $H_r(z)$, unifying $N = 2q+1$ across §§11–14, and inserting brief local-notation signposts at the start of Parts III–IV will prevent reader confusion across parts.
4. **Bibliography Craft:** ATG's 46 references are 100% cited in text with full volume/page metadata and verified identifiers. Bringing `references.tex` up to that exact standard (citing `Hoffman1960` and the historical $\CH(q)$ literature in §1, supplying volume/page numbers, and verifying `Zhou2026`) is essential before arXiv/journal submission.
5. **Granular Formalization Accounting:** Distinguishing `Lean 4.35` vs. `Lean 4.35 + Paper` vs. `Paper` honestly at the theorem-part level in Appendix A Table 1 will turn an already extraordinary 98.6k-line machine-checked artifact into an unimpeachable formal-verification record.
