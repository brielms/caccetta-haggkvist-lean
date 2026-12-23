# DATG v5: Prime Twisted-Pair Disproof of Centroid Closure, Cohomological `0.342702` / $\delta < 1/38$ / $\Pi$-Cone Bounds, Universal $C_4$ Corner-Zero, & Complete Classification of $C_3$-Free Bilinear Complexes

## Executive Verdict

- **`[OPEN]` Unrestricted $\mathrm{CH}(3)$ closure (`Capstone.lean` Goal 2):** DATG v5 does **not** close unrestricted $\mathrm{CH}(3)$ unconditionally. It **decisively eliminates** the remaining prime centroid target ($k(p,x) \le \|p-x\|^2/6$) and **seals** the entire universe of bilinear 3-term $C_3$-free cochain complexes, while unlocking **six new all-$n$ theorems** and sharpening the sole surviving DATG closure target to the **Extremal Bilateral $n \times n$ $\Pi$-Cone Minimax** (now universally proved on all $C_4$ shortfalls and unrefuted across 100% of $\Pi > 0$ tests on $C_4, C_7, C_{10}, C_{13}, D_{15}$, and prime twisted pairs).
- **`[PROVED]` Six new all-$n$ algebraic, cohomological, and minimax theorems:**
  1. **Theorem v5-A1 (Disjoint 1-Arc `hGapExpand` Linear-Form Bound):** On any $C_3$-free digraph obeying 1-arc `hGapExpand` (every minimal weighted $\mathrm{CH}(3)$ CE), the four sets $\{i\}, \{j\}, G_j \cap I_i, G_i \cap O_j$ of every arc $(i,j) \in A$ are pairwise disjoint and cancel all $x/p$ variation identically into $\Delta := p - x$:
     $$s_{\mathrm{in}}(i,j) + s_{\mathrm{out}}(i,j) \;\le\; \frac{\Delta_i - \Delta_j}{3} + \Delta(G_j \cap I_i) - \Delta(G_i \cap O_j), \qquad k_{i,j} \;\le\; \frac{1}{4}\left(\frac{2}{9} + |G_j \cap I_i| + |G_i \cap O_j|\right)\|\Delta\|_2^2.$$
  2. **Theorem v5-B1 (10-Line Cohomological Proof of the Weighted `0.3427018939` Bound, Minimal-CE $\delta < 1/38$ Ceiling, & Pointwise $\Pi$-Cone Imbalance Bounds — Main Positive Discovery):** Applying the 4-Vector Gap Complex $\mathcal{C}^\bullet(u, \beta v, \beta u, v)$ (Theorem v4-B1) with one-sided Hall injectivity proves unconditionally (zero flag algebras, zero SDPs, zero saturation/primality needed):
     - **(Weighted All-$n$ Minimax Bound):** For **every** finite oriented $C_3$-free digraph $D$,
       $$v(A) \;<\; \alpha_*, \qquad v(I + 3A) \;<\; 3\alpha_* \;=\; 1 + \delta_* \;\approx\; 1.028105682, \qquad \min_{v \in V} d^+(v) \;<\; \alpha_* n - \frac{1}{3},$$
       where $\alpha_* \in (0.342701893, 0.342701894)$ is the unique real root of $2\alpha^3 - 7\alpha^2 + 8\alpha - 2 = 0$ (matching `DirectCH/DiagonalWorldRecord.lean`'s `0.342702` bound in 10 lines of linear algebra and lifting it to weighted $v(A), v(I+3A)$; $\beta = 1 - \alpha$ is proved to be the exact global optimum of one-sided Hall injectivity on $\mathcal{C}^\bullet$).
     - **(Minimal-CE $\delta$-Ceiling — $4.75\times$ Upgrade to `Capstone.lean` Goal 2):** On every minimal weighted $\mathrm{CH}(3)$ CE ($\lambda_0 = 1$, $\beta = 2/3$),
       $$\delta \;\le\; \frac{1 - \|x\|_2^2}{38} \;<\; \frac{1}{38} \;\approx\; 0.026316 \qquad \text{(and } \delta \le \frac{1 - \|p\|_2^2}{38}\text{)},$$
       cutting Goal 2's $\delta < 1/8$ (`8/9 < ∑ p`) ceiling by $4.75\times$ in 5 lines.
     - **(Pointwise $\Pi$-Cone & Imbalance-Ratio Bounds):** On every minimal weighted $\mathrm{CH}(3)$ CE, for **every** $k, \ell \in V$,
       $$19\,\delta\,\frac{\Pi_{\ell k} + \Pi_{k\ell}}{p_k p_\ell} - 9\,\frac{\Pi_{\ell k}(\delta - \Pi_{\ell\ell})_+ + \Pi_{k\ell}(\delta - \Pi_{kk})_+}{p_k p_\ell} \;\le\; 1 - \langle \mu^{(k)}, \mu^{(\ell)}\rangle, \qquad \max\left\{\max_k \frac{x_k}{p_k},\; \max_i \frac{p_i}{x_i}\right\} \;<\; \frac{1 - 19\delta}{10\delta}.$$
       *(Both bounds fail by $10\times$–$19\times$ on the non-$C_3$-free control $C_3$, confirming genuine $C_3$-free homological content.)*
  3. **Theorem v5-B2 (Universal $C_4$ Shortfall Corner-Zero Theorem):** On **every** legal 4-block $C_4$ substitution $B = \operatorname{diag}(d_0, d_1, d_2, d_3) + 3 A_{C_4}$ with arbitrary $d_r \in (0, 1]$ (not all $1$) and any local maximum $m$ ($d_m \ge d_{m\pm 1}$), the opposite $\Pi$-corner $u = \mu^{(m+2)}$ satisfies four exact 1-line positive polynomial factorizations (independent of $d_{m+2}$) forcing alternating signs $(+,-,+,-)$ and **$k_{C_4}(\mu^{(m+2)}, \mu^{(m+2)}) = 0$ identically**, completely resolving all 4-block traps (`4blk_sat24`, `(0, 1/5, 1/5, 0)`, etc.).
  4. **Theorem v5-C1 (Exact 4-Term Pure/Coupled Decomposition of $H^1(\mathcal{C}^\bullet)$ & Strictly Sharper Asymmetric Rank/Equalizer Bounds):** Proves exact dimensions for the pure-summand cohomology subspaces $H^1_L, H^1_R \subseteq H^1(\mathcal{C}^\bullet)$:
     $$\dim H^1_L = (b^T G c - l_2) - (\kappa_1 - r_1), \quad \dim H^1_R = (a^T G d - r_2) - (\kappa_1 - l_1), \quad \dim(H^1_L \cap H^1_R) = r_1 + l_1 - t_1 - \kappa_1, \quad \dim H^1_{\mathrm{coup}} = r_2 + l_2 - t_1 - \kappa_2.$$
     Under Poincaré duality, $\dim H^1 = \dim H^1_L + \dim H^1_R$ and $\dim(H^1_L \cap H^1_R) = \dim H^1_{\mathrm{coup}}$, yielding the strictly sharper asymmetric bounds $\kappa \le \min(r_1 + b^T G b - l_1,\, l_1 + a^T G a - r_1)$ (forcing exact $\dim H^0 \ge 7$ instead of $6$ on `prime_3`) and $k(p,x) \ge \delta + \frac{\|p-x\|^2}{6} + \frac{|h^1_L - h^1_R|}{2}$ (boosting the lower bound by $+37.3\%$, $+18.4\%$, $+53.9\%$ of $B$ on `prime_3, 5, 6`).
  5. **Theorem v5-C2 (Kodaira–Spencer Zero-Obstruction & All-Order Deformation-Image Theorem):** For every $(U, V)$, $(\pi_G(WB), 0) \in \ker(d_1)$ for all $B \in \ker(R_V^{(1)})$ and $W \in \operatorname{Mat}_{c,a}(A)$. At maximal-rank $(U, V)$, the Kodaira–Spencer obstruction $H^0 \to H^1$ vanishes to all orders, forcing $\mathcal{L}^{(r)}(H^0) \subseteq L_U^{(1)}(\ker R_V^{(1)})$ and $\dim H^0 + \dim\mathcal{L}(H^0) \le \dim\ker(R_V^{(1)})$ (attaining exact equality $16 + 16 = 32$ on `4blk_sat24`, while vanishing on `disc6` due to in-domination).
  6. **Theorem v5-C3 (Complete Algebraic Classification of Compressive $C_3$-Free 3-Term Complexes & The Extended Gap-Transitive Complex $\widetilde{\mathcal{C}}^\bullet$):** Exhaustive classification over all subsets of $\{\Delta, A, A^T, G\}$ proves that modulo $\Delta$, there are **exactly four** nontrivial compressive ($|R_0| + |R_2| \ge |R_1^L| + |R_1^R|$) bilinear 3-term cochain complexes supported by $C_3$-freeness: $\mathcal{C}^\bullet$, $(\mathcal{C}^\bullet)^T$, and the newly discovered **Extended Gap-Transitive Complex $\widetilde{\mathcal{C}}^\bullet$** (and $(\widetilde{\mathcal{C}}^\bullet)^T$), sitting in an exact short exact sequence $0 \to \mathcal{C}^\bullet \to \widetilde{\mathcal{C}}^\bullet \to \mathcal{Q}^\bullet \to 0$ whose dual $\tilde d_1^T(W) = (VW, WU)$ incorporates the full $\pi_A$-channel and achieves **$H^2(\widetilde{\mathcal{C}}^\bullet) = 0$ on 10/10 benchmarks** (killing every kernel of `disc6`, `prime_2`, `prime_3`, `4blk_sat24`).
- **`[BARRIER]` Three sharp, proved obstructions sealing the dead ends across Axes v5-1, v5-2, and v5-3:**
  - **(Barrier v5-A — Exact Disproof of Prime Saturated `SatD = 1` Centroid $k(p,x) \le \|p-x\|^2/6$ & Unbounded $\sup k/B = +\infty$):** Overturning DATG v4's unrefuted prime record (`0.504926` across 5.83M GPU evals), replacing separated adjacent pairs in $C_7^{1,2}$ or all 5 pairs in $C_{10}^{1,2,3}$ by $S_r$-symmetric prime $K_{r,r}(I_r)$ reversed-matching gadgets eliminates all modules **at zero intra-block equalizer variance**:
    - **`C7_2pair_sep(r=3)` ($n = 15$):** Strictly prime, saturated, SC, $C_4$-covered, inclusion-free, `SatD = 1`, self-dual, obeys **1-arc `hGapExpand` on all 58 arcs**, and has an **exact 1-arc matching DM core `[(13, 14)]`** with exact rational $k(p,x) = \frac{69139225}{15268803489} > \frac{13576216}{5089601163} = B_{\mathrm{vtx}}$, ratio **$\frac{69139225}{40728648} \approx 1.697558 > 1$**!
    - **`C7_1pair(r=30)` ($n = 65$):** Strictly prime, saturated, `SatD = 1`, **$\Pi_{\mathrm{blk}} > 0$**, exact 2-star core with $k/B_{\mathrm{vtx}} \approx \mathbf{1.063453} > 1$.
    - **`C10_5pair((1,2,2,1,1)*s)` ($n = 14s$):** Infinite prime saturated `SatD = 1` family with exact single block-join core $(B_3 \to B_4)$ achieving $k(p,x)/B_{\mathrm{vtx}} = \Theta(n) \to \infty$ (`1.1276` at $n = 56$, `25.8706` at $n = 1400$).
  - **(Barrier v5-B — Failure of Uniform $x_i p_k$-Weighted $\Pi$-Cone Averaging & Exact Optimality of `0.342702` for One-Sided Hall Injectivity):** On `C4_(0, 1/5, 1/5, 0)`, the exact $x_i p_k$-weighted average fails: $\sum x_i p_k k(\nu^{(i)}, \mu^{(k)}) = \frac{287510211811}{459647975041011} > \frac{720523341655}{1378943925123033} = \sum x_i p_k B(\nu^{(i)}, \mu^{(k)})$ (ratio **`1.197089`**), proving a canonical/extremal pair selector is mandatory. Meanwhile, one-sided Hall injectivity on $\mathcal{C}^\bullet$ attains its exact sharp global optimum at $\beta = 1 - \alpha$ (`0.342701894`).
  - **(Barrier v5-C — Broken Poincaré Duality in $\widetilde{\mathcal{C}}^\bullet$ & Shortfall Localization of $H^1$):** While $\widetilde{\mathcal{C}}^\bullet$ kills $H^2(\widetilde{\mathcal{C}}^\bullet) = 0$ on 10/10 benchmarks, enlarging $\widetilde{\mathcal{C}}^0$ to $\operatorname{Mat}(A \cup G \cup A^T)$ breaks Poincaré duality and forces $\dim H^0(\widetilde{\mathcal{C}}^\bullet) > 0$ even on tight regular graphs (`4` on $C_4$, `8` on $C_7$). Moreover, block localization on `4blk_sat24` proves all 32 classes of $H^1(\mathcal{C}^\bullet)$ live strictly inside the shortfall blocks $B_1, B_2$ ($C_8^{1,3}$), explaining why $H^1 \ge 2 H^0$ holds only via internal $\delta(B_i) < 0$ and fails on unweighted $m > g$ graphs (`prime_2`: $H^0=3, H^1=0$).

Every theorem, exact rational identity, polynomial factorization, witness, and dual-prime-field rank ($\mathbb{F}_{1000000007}$ and $\mathbb{F}_{1000000009}$) is verified deterministically in [verify_datg_v5.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_datg_v5_closure/verify_datg_v5.py) (`python -B -W error`, exit code `0`, zero warnings).

---

## 1. Axis v5-1: Prime Twisted-Pair Disproof of Centroid Closure & 1-Arc Disjoint Linear-Form Bound

### Theorem v5-A1 (Exact Disjoint 1-Arc `hGapExpand` Linear-Form Bound) `[PROVED]`

Let $D = (V, A)$ be any oriented $C_3$-free digraph with positive probability vectors $p, x \in \Delta_n$ satisfying 1-arc `hGapExpand` on every arc $(i, j) \in A$:
$$x(G_i \cap O_j) \;\ge\; \frac{2}{3} x_j + \frac{1}{3} x_i, \qquad p(G_j \cap I_i) \;\ge\; \frac{2}{3} p_i + \frac{1}{3} p_j.$$
Put $\Delta := p - x \in \mathbb{R}^V$, $s_{\mathrm{in}}(i,j) := p_i - x(G_j \cap I_i)$, and $s_{\mathrm{out}}(i,j) := x_j - p(G_i \cap O_j)$. Then for every arc $(i, j) \in A$:
1. The four vertex sets $\{i\}$, $\{j\}$, $G_j \cap I_i$, and $G_i \cap O_j$ are **pairwise disjoint**.
2. All $x$- and $p$-level variations cancel identically in $s_{\mathrm{in}} + s_{\mathrm{out}}$:
   $$s_{\mathrm{in}}(i, j) + s_{\mathrm{out}}(i, j) \;\le\; \frac{\Delta_i - \Delta_j}{3} + \sum_{u \in G_j \cap I_i} \Delta_u - \sum_{w \in G_i \cap O_j} \Delta_w. \tag{1}$$
3. Consequently, any single matching arc $(i, j) \in C^{(\infty)}(p, x)$ obeys
   $$k_{i, j} \;=\; s_{\mathrm{in}}(i,j)_+ \cdot s_{\mathrm{out}}(i,j)_+ \;\le\; \frac{1}{4}\left[\frac{\Delta_i - \Delta_j}{3} + \Delta(G_j \cap I_i) - \Delta(G_i \cap O_j)\right]_+^2 \;\le\; \frac{1}{4}\left(\frac{2}{9} + |G_j \cap I_i| + |G_i \cap O_j|\right)\|\Delta\|_2^2. \tag{2}$$

**Proof.**
1. Since $D$ is loopless and oriented, $i \ne j$, $i, j \notin (G_j \cap I_i) \cup (G_i \cap O_j)$, and any $w \in (G_j \cap I_i) \cap (G_i \cap O_j)$ satisfies both $w \to i$ and $(w, i) \in G$, impossible.
2. Rewriting $s_{\mathrm{out}}(i,j) = (x_j - x(G_i \cap O_j)) + (x - p)(G_i \cap O_j) \le \frac{1}{3}(x_j - x_i) - \Delta(G_i \cap O_j)$ and $s_{\mathrm{in}}(i,j) = (p_i - p(G_j \cap I_i)) + (p - x)(G_j \cap I_i) \le \frac{1}{3}(p_i - p_j) + \Delta(G_j \cap I_i)$ and adding yields $\frac{1}{3}((p_i - x_i) - (p_j - x_j)) = \frac{1}{3}(\Delta_i - \Delta_j)$, proving (1).
3. Apply AM–GM ($ab \le \frac{1}{4}(a+b)^2$) and Cauchy–Schwarz using pairwise disjointness from Part 1. $\square$

---

### Barrier v5-A (Complete Disproof of Prime Saturated `SatD = 1` Centroid $k(p,x) \le \|p-x\|^2/6$ & Unbounded $\sup k/B = +\infty$) `[BARRIER]`

**Construction (Prime Twisted $K_{r,r}(I_r)$ Pair Substitution):** Let $H$ be a saturated $C_3$-free outer digraph (e.g. $C_7^{1,2}$ or $C_{10}^{1,2,3}$) and let $\mathcal{P} = \{(u_1, v_1), \dots, (u_t, v_t)\}$ be pairwise vertex-disjoint arcs of $H$ (by $C_3$-freeness, $(O_H(u_\ell) \cap I_H(v_\ell)) \setminus \{u_\ell, v_\ell\} = \emptyset$ automatically). Replace each block $u_\ell, v_\ell$ by an independent set $I_{r_\ell}$ ($r_\ell \ge 2$), keeping all non-$\mathcal{P}$ outer joins complete and replacing the join $u_\ell \to v_\ell$ by the reversed-matching orientation of $K_{r_\ell, r_\ell}$: backward arcs $v_{\ell, a} \to u_{\ell, a}$ ($a \in [r_\ell]$) and forward arcs $u_{\ell, b} \to v_{\ell, a}$ ($b \ne a$).

- **Zero Modules, Zero Intra-Block Variance:** Every pair of vertices inside $u_\ell$ (resp. $v_\ell$) is distinguished by its unique backward neighbor in $v_\ell$ (resp. $u_\ell$), so the resulting digraph is **strictly prime**, **saturated** (internal gaps are covered by $u_{\ell,b} \to v_{\ell,a} \to u_{\ell,a}$ and $v_{\ell,a} \to u_{\ell,a} \to v_{\ell,b}$), **strongly connected**, **$C_4$-covered**, **inclusion-free**, and **gap-connected (`SatD = 1`)**. Yet because the distinguishing bijection is $S_{r_\ell}$-symmetric, **all $r_\ell$ vertices of each block retain identical equalizer weights** ($x_{u_{\ell,a}} = X_{u_\ell}/r_\ell$, $p_{u_{\ell,a}} = P_{u_\ell}/r_\ell$), completely bypassing prime equalizer-variance rigidity!

Three exact rational witnesses prove that prime saturated `SatD = 1` centroid $k(p,x) \le \|p-x\|^2/6$ fails sharply and unboundedly:

1. **Smallest Witness (`C7_2pair_sep(r=3)`, $n = 15, m = 58, g = 94$):** $H = C_7^{1,2}$, $\mathcal{P} = \{(0,1), (3,4)\}$, $r_1 = r_2 = 3$. Strictly prime, saturated, SC, $C_4$-covered, inclusion-free, `SatD = 1`, self-dual, and satisfies **1-arc `hGapExpand` on all 58 arcs**, with $\delta = -\frac{8605}{123567}$ and **exact 1-arc matching DM core** $C^{(\infty)}(p,x) = \{(13, 14)\}$ (block arc $5 \to 6$, where $|G_{14} \cap I_{13}| = |G_{13} \cap O_{14}| = 3$, saturating Theorem v5-A1's mechanism):
   $$k(p, x) \;=\; \frac{69139225}{15268803489} \;>\; \frac{13576216}{5089601163} \;=\; \frac{\|p - x\|^2}{6}, \qquad \frac{k(p, x)}{\|p - x\|^2 / 6} \;=\; \frac{69139225}{40728648} \;\approx\; \mathbf{1.697558} \;>\; 1.$$
2. **Prime $\Pi_{\mathrm{blk}} > 0$ Witness (`C7_1pair(r=30)`, $n = 65$):** $H = C_7^{1,2}$, $\mathcal{P} = \{(2,3)\}$, $r = 30$. Strictly prime, saturated, `SatD = 1`, self-dual, with **strictly positive quotient coupling matrix $\Pi_{\mathrm{blk}} > 0$** ($\min \Pi_{\mathrm{blk}} \approx +0.005923$) and exact 2-star DM core ($1 \to B_2$ and $B_3 \to 4$), giving exact $k(p,x) / B_{\mathrm{vtx}} \approx \mathbf{1.063453} > 1$ (and $\to \approx 1.55$ as $r \to \infty$).
3. **Unbounded Prime Family (`C10_5pair((1,2,2,1,1)*s)`, $n = 14s$):** $H = C_{10}^{1,2,3}$, $\mathcal{P} = \{(0,1),(2,3),(4,5),(6,7),(8,9)\}$, sizes $(s, 2s, 2s, s, s)$. Verified at full vertex level ($n = 28, 42, 56$) to satisfy all 7 hypotheses with exact single complete block-join DM core $C^{(\infty)}(p,x) = B_3 \to B_4$ ($4s^2$ arcs) whose shared complete left-/right-gap joins yield exact $k(p,x) = (P_3 - X_0)_+(X_4 - P_7)_+ = \Theta(s^{-2})$ while $B_{\mathrm{vtx}} = \sum_a \frac{(P_a - X_a)^2}{6 s_a} = \Theta(s^{-3})$. Hence:
   $$\sup_{\substack{D \text{ prime, saturated, SC, } C_4\text{-cov,} \\ \text{inclusion-free, SatD}=1,\; p,x > 0}} \frac{k(p, x)}{\|p - x\|^2 / 6} \;=\; +\infty \qquad \bigl(1.1276 \text{ at } n = 56,\;\; 25.8706 \text{ at } n = 1400\bigr).$$

*(Note: All three families have $\delta < 0$ and vertex-level $\min \Pi_{\mathrm{vtx}} < 0$; thus any valid upper bound on $k(p,x)$ must use $\delta \ge 0$ / full multi-vertex `hGapExpand` / vertex-level $\Pi \ge 0$.)*

---

## 2. Axis v5-2: Cohomological `0.342702` / $\delta < 1/38$ / $\Pi$-Cone Bounds & Bilateral $\Pi$-Cone Minimax

### Theorem v5-B1 (Cohomological Weighted `0.3427018939` Bound, Minimal-CE $\delta < 1/38$ Ceiling, & Pointwise $\Pi$-Cone Bounds) `[PROVED]`

Let $\alpha_* \in (0.342701893, 0.342701894)$ be the unique real root of $2\alpha^3 - 7\alpha^2 + 8\alpha - 2 = 0$, and put $\delta_* := 3\alpha_* - 1 \in (0.028105681, 0.028105682)$ (unique real root of $2\delta^3 - 15\delta^2 + 36\delta - 1 = 0$).

1. **(Unconditional All-$n$ Weighted Minimax & Literal Out-Degree Bound):** For **every** finite oriented $C_3$-free digraph $D = (V, A)$ (no saturation, primality, flag algebras, or SDP required):
   $$\boxed{\quad v(A) \;<\; \alpha_* \;\approx\; 0.342701894, \qquad v(I + 3A) \;<\; 3\alpha_* \;\approx\; 1.028105682, \qquad \min_{v \in V} d^+(v) \;<\; \alpha_* n - \frac{1}{3}. \quad} \tag{3}$$
   *(This yields a 10-line linear-algebraic proof of `DirectCH/DiagonalWorldRecord.lean`'s `0.342702` bound inside DATG and strengthens it to the weighted minimax values $v(A)$ and $v(I+3A)$.)*
2. **(Minimal-CE $\delta$-Ceiling — $4.75\times$ Upgrade to `Capstone.lean` Goal 2):** On every minimal weighted $\mathrm{CH}(3)$ CE $(D, x, p)$ with $Bx = B^T p = (1 + \delta)\mathbf{1}$ ($\delta > 0$, `hGapExpand`),
   $$\boxed{\quad \delta \;\le\; \frac{1 - \|x\|_2^2}{38} \;<\; \frac{1}{38} \;\approx\; 0.026316, \qquad \delta \;\le\; \frac{1 - \|p\|_2^2}{38} \;<\; \frac{1}{38}. \quad} \tag{4}$$
3. **(Exact Pointwise $\Pi$-Cone & Imbalance-Ratio Bounds):** On every minimal weighted $\mathrm{CH}(3)$ CE ($\Pi = \delta K^{-1} \ge 0$, $\mu^{(k)} = \Pi e_k / p_k$, $\nu^{(i)} = \Pi^T e_i / x_i$), for **every** $k, \ell \in V$:
   $$\begin{aligned}
   19\,\delta\,\frac{\Pi_{\ell k} + \Pi_{k\ell}}{p_k p_\ell} \;-\; 9\,\frac{\Pi_{\ell k}(\delta - \Pi_{\ell\ell})_+ + \Pi_{k\ell}(\delta - \Pi_{kk})_+}{p_k p_\ell} &\;\le\; 1 - \langle \mu^{(k)}, \mu^{(\ell)}\rangle, \\
   19\,\delta\left(1 + \frac{x_k}{p_k}\right) \;-\; 9\,\frac{x_k}{p_k}(\delta - \Pi_{kk})_+ &\;\le\; 1 - \langle \mu^{(k)}, x\rangle \;\Longrightarrow\; \max_{k \in V} \frac{x_k}{p_k} \;<\; \frac{1 - 19\delta}{10\delta},
   \end{aligned} \tag{5}$$
   and symmetrically $\max_{i \in V} \frac{p_i}{x_i} < \frac{1 - 19\delta}{10\delta}$ by reversing $D$. *(On the non-$C_3$-free control $C_3$, $\delta = 1/3$ violates (4) by $19\times$ and (5) by $>10\times$.)*

**Proof.**
1. Suppose for contradiction some finite oriented $C_3$-free digraph satisfies $v(A_D) \ge \alpha$ ($\alpha \in (1/3, 1/2)$). Since the class of finite oriented $C_3$-free digraphs is closed under induced subdigraphs and arc reversal $D \mapsto D^{\mathrm{rev}}$, choose $D'$ of **minimum** vertex count $n \ge 2$ with $v(A_{D'}) \ge \alpha$, and let $\lambda := v(A_{D'}) \ge \alpha$ with minimax strategies $x, p \in \Delta_{V(D')}$ ($Ax \ge \lambda\mathbf{1}$, $A^T p \le \lambda\mathbf{1}$, $p^T A x = \lambda$).
   - **Full support & bilateral equalization:** On $T = \operatorname{supp}(x)$, $(A_T x_T)_i = (Ax)_i \ge \lambda \ge \alpha \implies v(A_T) \ge \alpha \implies T = V(D')$ ($x > 0$). Complementary slackness gives $A^T p = \lambda\mathbf{1}$. On $S = \operatorname{supp}(p)$, $(A_S^T p_S)_j = \lambda \ge \alpha \implies v(A_{(D'[S])^{\mathrm{rev}}}) \ge \alpha \implies S = V(D')$ ($p > 0$), whence $A x = \lambda\mathbf{1}$.
   - **Generalized `hGapExpand`:** For every $\emptyset \ne S \subsetneq V(D')$, minimality gives $v(A_S) < \alpha$, so some $q_S \in \Delta(S)$ obeys $(A_S^T q_S)_j < \alpha$ on $S$. Averaging $(Ax)_i = \lambda$ with $q_S$ gives $\lambda < \alpha x(S) + x(O(S) \setminus S)$. For any $i \in V(D')$ and $\emptyset \ne S \subseteq O_i$, $C_3$-freeness gives $O(S) \setminus S \subseteq (O_i \setminus S) \cup (G_i \cap O(S))$; substituting $x(O_i) = \lambda$ cancels $\lambda$ and yields
     $$x\bigl(G_i \cap O(S)\bigr) \;>\; (1 - \alpha)\, x(S) \qquad (\forall\, i \in V(D'),\;\; \forall\, \emptyset \ne S \subseteq O_i).$$
   - **4-Vector Gap Complex:** Put $\beta := 1 - \alpha$. Choose rational $(\tilde x, \tilde\beta) \to (x, \beta)$ with $\tilde x(G_i \cap O(S)) \ge \tilde\beta \tilde x(S)$ on all finitely many $(i, S)$, clear denominators by $M \in \mathbb{Z}_{>0}$, and set $(a, b, c, d) = (M\tilde x, M\tilde\beta\tilde x, M\tilde\beta\tilde x, M\tilde x)$. By Hall's marriage theorem and Schwartz–Zippel over $\mathbb{Q}$, there exists $V = U \in \operatorname{Mat}_{b, d}(A)$ making both $R_V^{(1)}$ and $R_U^{(2)}$ injective simultaneously on all rows $i \in V(D')$, so $\ker(\mathcal{K}_1) = \ker(\mathcal{K}_2) = 0$. Theorem v4-B1 Eq. (6) gives $0 = \chi + \dim H^1 \ge \chi = M^2(2\tilde\beta \tilde x^T A \tilde x - (1+\tilde\beta^2)\tilde x^T G \tilde x)$. Passing to the limit yields $2\beta x^T A x \le (1 + \beta^2) x^T G x$. Since $x^T A x = \lambda \ge \alpha$ and $x^T G x = 1 - \|x\|^2 - 2\lambda < 1 - 2\alpha$, we get $2\alpha(1-\alpha) < (1 + (1-\alpha)^2)(1 - 2\alpha) \iff 2\alpha^3 - 7\alpha^2 + 8\alpha - 2 < 0$, contradicting $\alpha = \alpha_*$. Repeating the identical argument for $B = I + 3A$ with threshold $\lambda_0 = 1 + \delta_0$ gives $x(G_i \cap O(S)) > \frac{2-\delta_0}{3} x(S) + \frac{1}{3} x_i$ and $2(1+\beta+\beta^2)\delta \le (1-\beta)^2(1 - \|x\|^2)$, yielding $2\delta_0^3 - 15\delta_0^2 + 36\delta_0 - 1 < 0$, i.e. $v(I + 3A) < 1 + \delta_* = 3\alpha_*$ and $\min d^+(v) < \alpha_* n - 1/3$.
2. Setting $\lambda_0 = 1$ ($\delta_0 = 0, \beta = 2/3$) on a minimal weighted $\mathrm{CH}(3)$ CE immediately gives $2(1 + \frac{2}{3} + \frac{4}{9})\delta \le (1 - \frac{2}{3})^2(1 - \|x\|^2)$, i.e. $38\delta \le 1 - \|x\|^2$.
3. Apply Theorem v4-B1 Eq. (6) to $(a, b, c, d) = (u, \frac{2}{3}v, \frac{2}{3}u, v)$ with $u = \mu^{(k)}, v = \mu^{(\ell)}$. Exact algebra from $B\mu^{(r)} = \mathbf{1} + \frac{\delta}{p_r} e_r$ and $I + 3G = 3J - B - B^T$ gives
   $$\chi\bigl(\mu^{(k)}, \tfrac{2}{3}\mu^{(\ell)}, \tfrac{2}{3}\mu^{(k)}, \mu^{(\ell)}\bigr) \;=\; \frac{19\,\delta}{27}\,\frac{\Pi_{\ell k} + \Pi_{k\ell}}{p_k p_\ell} - \frac{1 - \langle \mu^{(k)}, \mu^{(\ell)}\rangle}{27}.$$
   By corner-level `hGapExpand` (Theorem v4-A2 Eq. (3)), $R_V^{(1)}$ is injective on every row $i \ne \ell$; on row $i = \ell$, strict cuts on $S \subseteq O_\ell$ ($\ell \notin S$) give $\mu^{(\ell)}(G_\ell \cap O(S)) \ge \frac{2}{3}\mu^{(\ell)}(S) + \frac{1}{3}\mu^{(\ell)}_\ell - \frac{\delta}{3 p_\ell}$, capping $k_1 \le u_\ell \frac{(\delta - \Pi_{\ell\ell})_+}{3 p_\ell} = \frac{9}{27} \frac{\Pi_{\ell k}(\delta - \Pi_{\ell\ell})_+}{p_k p_\ell}$ and symmetrically $k_2 \le \frac{9}{27}\frac{\Pi_{k\ell}(\delta - \Pi_{kk})_+}{p_k p_\ell}$. Combining $\chi \le k_1 + k_2$ gives the first inequality in (5); replacing $v = \mu^{(\ell)}$ by $v = x$ (where $k_1 = 0$ on all rows!) gives the second inequality in (5). $\square$

---

### Theorem v5-B2 (Universal $C_4$ Shortfall Corner-Zero Theorem) `[PROVED]`

Let $B = \operatorname{diag}(d_0, d_1, d_2, d_3) + 3 A_{C_4}$ with **arbitrary** legal shortfalls $d_0, d_1, d_2, d_3 \in (0, 1]$ (not all $1$, so $\delta < 0$) and $\Pi = \delta (B - J)^{-1}$. For any local maximum $m \in \mathbb{Z}_4$ ($d_m \ge d_{m\pm 1}$), let $k := m + 2 \pmod 4$ and $u := \mu^{(k)} = \Pi e_k / p_k$. Relabeling cyclically so $m = 0$ and setting $D_{\mathrm{den}} := 27 - 9 d_3 + 3 d_0 d_3 - d_0 d_1 d_3 > 0$, the four consecutive differences obey the **exact $d_2$-independent positive factorizations**:
$$\begin{aligned}
D_{\mathrm{den}}(u_0 - u_1) &\;=\; 3 d_0(1 - d_3) + (d_0 - d_1) d_3 \;\ge\; 0, \\
D_{\mathrm{den}}(u_2 - u_1) &\;=\; (d_0 - d_1)(3 - d_3) + d_0 d_1(1 - d_3) \;\ge\; 0, \\
D_{\mathrm{den}}(u_2 - u_3) &\;=\; (d_0 - d_1)\bigl(5 - d_0 + (1 - d_0)(1 - d_3)\bigr) + (1 - d_0)(3 - d_0)(3 - d_3) + d_0(3 - d_0 - 2 d_3) \;\ge\; 0, \\
D_{\mathrm{den}}(u_0 - u_3) &\;=\; 3(1 - d_0) + 3(1 - d_1) + 3(1 - d_3) + d_1(d_0 - d_3) \;\ge\; 0.
\end{aligned} \tag{6}$$
Hence $\Delta_0 = u_0 - u_3 \ge 0$, $\Delta_1 = u_1 - u_0 \le 0$, $\Delta_2 = u_2 - u_1 \ge 0$, $\Delta_3 = u_3 - u_2 \le 0$, forcing **$k_{C_4}(\mu^{(m+2)}, \mu^{(m+2)}) = \sum_{r=0}^3 (\Delta_r)_+(-\Delta_{r+2})_+ = 0$ identically** across all legal 4-block $C_4$ substitutions.

**Proof.** Solving $B u = \mathbf{1} - c e_2$ ($c = -\delta/p_2$) by 4-step cyclic elimination gives $(81 - d_0 d_1 d_2 d_3) u_r$ explicitly in $(d_0, d_1, d_2, d_3, c)$, with $c$ fixed by $\sum u_r = 1$ with denominator $D_{\mathrm{den}} = 27 - 9 d_3 + 3 d_0 d_3 - d_0 d_1 d_3 \ge 18 > 0$. In each pairwise difference $u_i - u_j$, the factor $81 - d_0 d_1 d_2 d_3 > 0$ cancels identically, yielding the four polynomial identities (6), each a sum of nonnegative terms on $0 < d_1, d_3 \le d_0 \le 1$. $\square$

---

### Barrier v5-B (Failure of Uniform $x_i p_k$-Weighted $\Pi$-Cone Averaging & Sharpness of One-Sided Hall Injectivity) `[BARRIER]`

1. **Uniform $x_i p_k$-Weighted Averaging Fails on `C4_(0, 1/5, 1/5, 0)`:** Although 4/16 bilateral pairs $(\nu^{(i)}, \mu^{(k)})$ have $k = 0$ and 9/16 satisfy $k < B$, averaging over $(i, k) \sim x_i p_k$ fails in exact rational arithmetic:
   $$\sum_{i,k} x_i p_k\, k\bigl(\nu^{(i)}, \mu^{(k)}\bigr) \;=\; \frac{287510211811}{459647975041011} \;>\; \frac{720523341655}{1378943925123033} \;=\; \sum_{i,k} x_i p_k\,\frac{\|\nu^{(i)} - \mu^{(k)}\|^2}{6} \qquad (\text{ratio } \mathbf{1.197089} > 1).$$
   Thus the variance bonus $\frac{1}{6}(\operatorname{Var}_x(\nu) + \operatorname{Var}_p(\mu))$ alone does not overcome large aligned pairs; proving the bilateral $\Pi$-cone target requires a canonical/extremal pair selector $(i^*, k^*)$.
2. **Exact Global Optimality of `0.342701894` Under One-Sided Hall Injectivity on $\mathcal{C}^\bullet$:** For any scalar 4-vector $(t_1 x, t_2 x, t_3 x, t_4 x)$ killing both $\mathcal{K}_1, \mathcal{K}_2$ via $R_V^{(1)}, R_U^{(2)}$ ($t_2 \le \beta t_4, t_3 \le \beta t_1$), $\chi = (t_1 t_4)(2\beta x^T A x - (1+\beta^2) x^T G x)$ factors out $t_1 t_4$; killing opposite sides ($R_1$ and $L_2$) requires incompatible $t_2 \le \beta t_4$ and $t_4 \le \beta t_2$; and increasing $\beta = (1-\alpha) + \varepsilon$ raises the single-sided upper bound $k_1 + k_2 \le 2\varepsilon x^T A x$ faster than $\chi'(\beta) = 2(x^T A x - \beta x^T G x)$. Thus beating `0.342701894` requires genuinely **two-sided** kernel control ($\ker L_U \cap \ker R_V$).

---

## 3. Axis v5-3: Pure/Coupled $H^1$ Decomposition, Kodaira–Spencer Deformations, & Complete Complex Classification

### Theorem v5-C1 (Exact 4-Term Pure/Coupled Decomposition of $H^1(\mathcal{C}^\bullet)$ & Asymmetric Rank Sharpening) `[PROVED]`

In any 4-vector Gap Complex $\mathcal{C}^\bullet(D; a, b, c, d; U, V)$ (Theorem v4-B1), define the pure-summand cohomology subspaces $H^1_L := ((\ker \widetilde{R}_1 \oplus 0) + \operatorname{im} d_0)/\operatorname{im} d_0$ and $H^1_R := ((0 \oplus \ker \widetilde{L}_1) + \operatorname{im} d_0)/\operatorname{im} d_0$, and the coupled quotient $H^1_{\mathrm{coup}} := H^1 / (H^1_L + H^1_R)$. Write $r_1 = \operatorname{rk}(R_V^{(1)}), l_1 = \operatorname{rk}(L_U^{(1)}), r_2 = \operatorname{rk}(R_U^{(2)}), l_2 = \operatorname{rk}(L_V^{(2)}), t_1 = \operatorname{rk}(\mathcal{S}_1), \kappa_j = \operatorname{rk}(\mathcal{K}_j)$. Then:
1. **(Exact 4-Term Filtration Identities):**
   $$\begin{aligned}
   \dim H^1_L &\;=\; \bigl(b^T G c - l_2\bigr) - \bigl(\kappa_1 - r_1\bigr) \;\ge\; 0, &
   \dim H^1_R &\;=\; \bigl(a^T G d - r_2\bigr) - \bigl(\kappa_1 - l_1\bigr) \;\ge\; 0, \\
   \dim\bigl(H^1_L \cap H^1_R\bigr) &\;=\; \bigl(r_1 + l_1 - t_1\bigr) - \kappa_1 \;\ge\; 0, &
   \dim H^1_{\mathrm{coup}} &\;=\; \bigl(r_2 + l_2 - t_1\bigr) - \kappa_2 \;\ge\; 0.
   \end{aligned} \tag{7}$$
2. **(Poincaré Self-Dual Cancellation & Strictly Sharper Asymmetric Bounds):** When $a = d, b = c, V = U$, $\dim(H^1_L \cap H^1_R) = \dim H^1_{\mathrm{coup}}$ cancels identically, giving $\dim H^1(\mathcal{C}^\bullet) = \dim H^1_L + \dim H^1_R$ and:
   $$\kappa \;\le\; \min\Bigl(r_1 + b^T G b - l_1,\;\; l_1 + a^T G a - r_1\Bigr), \qquad k(p, x) \;\ge\; \delta + \frac{\|p - x\|^2}{6} + \frac{|h^1_L(p,x) - h^1_R(p,x)|}{2}, \tag{8}$$
   where $\frac{h^1_L - h^1_R}{2} = \frac{x^T G x - p^T G p}{2} + (\rho_R(p,x) - \rho_L(p,x))$ is purely single-sided. On `prime_3` ($m=46, g=40, l_1=32, r_1=31$), (8) sharpens the unweighted kernel floor from $6$ to the exact value **$\dim H^0 = 7$**; under weighted equalizers, $\frac{|h^1_L - h^1_R|}{2}$ adds $+37.3\%$, $+18.4\%$, and $+53.9\%$ of $B$ on `prime_3`, `prime_5`, and `prime_6`.

**Proof.** Since $(\ker \widetilde{R}_1 \oplus 0) \cap \operatorname{im}(d_0) = L_1(\ker R_1) \oplus 0$ (dim $\kappa_1 - r_1$), $(0 \oplus \ker \widetilde{L}_1) \cap \operatorname{im}(d_0) = 0 \oplus R_1(\ker L_1)$ (dim $\kappa_1 - l_1$), and $(\ker \widetilde{R}_1 \oplus \ker \widetilde{L}_1) \cap \operatorname{im}(d_0) = d_0(\ker \mathcal{S}_1)$ (dim $\kappa_1 - t_1$, because $\widetilde{R}_1 L_1 = \widetilde{L}_1 R_1 = \mathcal{S}_1$), rank-nullity on $\widetilde{R}_1 \cong L_2^T$ and $\widetilde{L}_1 \cong R_2^T$ gives all four formulas in (7) immediately; (8) follows from $\dim H^1_L, \dim H^1_R \ge 0$. $\square$

---

### Theorem v5-C2 (Kodaira–Spencer Zero-Obstruction & All-Order Deformation-Image Bound) `[PROVED]`

1. **(Unconditional Bilinear Cocycles):** For **every** $(U, V)$ on any $C_3$-free digraph, every $B \in \ker(R_V^{(1)})$ obeys $B V \in \operatorname{Mat}_{a,d}(A)$, whence for every $W \in \operatorname{Mat}_{c,a}(A)$,
   $$d_1\bigl(\pi_G(W B),\, 0\bigr) \;=\; \pi_{A^T}\bigl(\pi_G(W B) V\bigr) \;=\; \pi_{A^T}\bigl(W (B V)\bigr) \;=\; 0,$$
   and symmetrically $d_1(0, \pi_G(B W')) = 0$ for all $B \in \ker(L_U^{(1)}), W' \in \operatorname{Mat}_{b,d}(A)$.
2. **(Vanishing Kodaira–Spencer Obstruction at Maximal Rank):** At any maximal-rank $(U, V)$, every $B_0 \in H^0(\mathcal{C}^\bullet)$ extends to a formal curve $B(\tau) = \sum_{r \ge 0} \tau^r B_r \in \ker d_0(U + \tau W, V + \tau W')$, so $d_0(B_1) = -\dot{d}_0(B_0) = (-\pi_G(W B_0), \pi_G(B_0 W'))$ and iteratively $d_0(B_{r+1}) = -\dot{d}_0(B_r)$. Setting $W' = 0$ (resp. $W = 0$) forces the iterated deformation-image subspaces $\mathcal{L}^{(r)}(H^0)$ (resp. $\mathcal{R}^{(r)}(H^0)$) inside $L_U^{(1)}(\ker R_V^{(1)})$ (resp. $R_V^{(1)}(\ker L_U^{(1)})$), yielding:
   $$\dim H^0 + \dim \mathcal{L}(H^0) \;\le\; \dim\ker(R_V^{(1)}), \qquad \dim H^0 + \dim \mathcal{R}(H^0) \;\le\; \dim\ker(L_U^{(1)}). \tag{9}$$
   Under `hNoInDom`/`hNoOutDom`, every arc $(i,j)$ has $I_i \cap G_j \ne \emptyset$ and $O_j \cap G_i \ne \emptyset$, forcing $\mathcal{L}(H^0) \ne 0$ and $\mathcal{R}(H^0) \ne 0$ whenever $H^0 \ne 0$ (attaining exact equality $16 + 16 = 32$ on `4blk_sat24`, while vanishing on `disc6`). $\square$

---

### Theorem v5-C3 & Barrier v5-C (Complete Classification of Compressive $C_3$-Free Complexes & The Extended Gap-Transitive Complex $\widetilde{\mathcal{C}}^\bullet$) `[PROVED]` / `[BARRIER]`

1. **(Exact Classification `[PROVED]`):** The universal $C_3$-free relation product table on $\{\Delta, A, A^T, G\}$ (attained jointly on $\{C_7, C_{10}, D_{15}, \texttt{prime\_0}\}$) admits **exactly four** nontrivial compressive ($|R_0| + |R_2| \ge |R_1^L| + |R_1^R|$ mod $\Delta$, dropping $\ge 1$ relation) bilinear 3-term cochain complexes $\operatorname{Mat}(R_0) \to \operatorname{Mat}(R_1^L) \oplus \operatorname{Mat}(R_1^R) \to \operatorname{Mat}(R_2)$ with multipliers $U, V \in \{A, A^T, G\}$:
   - The DATG v4 Gap Complex $\mathcal{C}^\bullet$ and its transpose $(\mathcal{C}^\bullet)^T$;
   - The **Extended Gap-Transitive Complex $\widetilde{\mathcal{C}}^\bullet$** ($U, V \in A$) and its transpose $(\widetilde{\mathcal{C}}^\bullet)^T$ ($U, V \in A^T$):
     $$0 \longrightarrow \operatorname{Mat}_{a,b}(A \cup G \cup A^T) \xrightarrow{\;\tilde d_0(X) = (\pi_{G \cup A^T}(UX),\,-\pi_{G \cup A^T}(XV))\;} \operatorname{Mat}_{c,b}(G \cup A^T) \oplus \operatorname{Mat}_{a,d}(G \cup A^T) \xrightarrow{\;\tilde d_1(Z_1, Z_2) = \pi_{A^T}(Z_1 V + U Z_2)\;} \operatorname{Mat}_{c,d}(A^T) \longrightarrow 0. \tag{10}$$
   Here $\tilde d_1 \circ \tilde d_0 = 0$ identically because $(A \cup \Delta) A \subseteq A \cup G$ misses $A^T$; $\mathcal{C}^\bullet \hookrightarrow \widetilde{\mathcal{C}}^\bullet$ yields the short exact sequence $0 \to \mathcal{C}^\bullet \to \widetilde{\mathcal{C}}^\bullet \to \mathcal{Q}^\bullet \to 0$ ($\mathcal{Q}^2 = 0$), with $\chi(\widetilde{\mathcal{C}}^\bullet) = m - g$ (unweighted) and $\delta + \frac{2\|p-x\|^2}{3}$ (at $a=d=p, b=c=x$). Crucially, its dual $\tilde d_1^T(W) = (VW, WU)$ incorporates the full transitive-triple $\pi_A$-channel and achieves **$H^2(\widetilde{\mathcal{C}}^\bullet) = 0$ on 10/10 benchmarks** (killing every kernel of `disc6`, `prime_2`, `prime_3`, `4blk_sat24`).
2. **(Barrier v5-C — Broken Poincaré Duality & Shortfall Localization `[BARRIER]`):** Because $\widetilde{\mathcal{C}}^0 = \operatorname{Mat}(A \cup G \cup A^T) \not\cong \operatorname{Mat}(A^T) = \widetilde{\mathcal{C}}^2$, $\widetilde{\mathcal{C}}^\bullet$ breaks Poincaré duality and forces $\dim H^0(\widetilde{\mathcal{C}}^\bullet) > 0$ even on tight regular digraphs (`4` on $C_4$, `8` on $C_7$, `32` on `4blk_sat24`), preventing kernel-vanishing closure. Meanwhile, explicit nullspace localization on `4blk_sat24` proves that all $32$ classes of $H^1(\mathcal{C}^\bullet)$ live strictly inside the internal shortfall blocks $B_1, B_2$ ($C_8^{1,3}$, 8 each in $H^1_L, H^1_R$, while $L_U(\ker R_U)$ kills all 16 classes on $(B_0, B_2)$), demonstrating why $H^1 \ge 2 H^0$ holds only via internal $\delta(B_i) < 0$ and fails whenever $m > g$ (`prime_2`: $H^0=3, H^1=0$).

---

## 4. Exact Remaining Frontier for `CH(3)` Closure `[OPEN]`

DATG v5 cleanly settles **two** of the three open fronts from DATG v4 — **disproving** prime saturated `SatD = 1` centroid $k(p,x) \le \|p-x\|^2/6$ (Barrier v5-A) and **completing** the algebraic classification of bilinear 3-term $C_3$-free complexes (Theorem v5-C3 / Barrier v5-C) — while establishing the 10-line weighted `0.342702` / $\delta < 1/38$ / $\Pi$-cone bounds (Theorem v5-B1) and proving universal $C_4$ corner-zero (Theorem v5-B2). The sole surviving unrefuted DATG closure target is:

> **Sole Unrefuted DATG Closure Target (`[OPEN]` — Extremal Bilateral $n \times n$ $\Pi$-Cone Minimax):** On a minimal prime saturated gap-connected weighted $\mathrm{CH}(3)$ CE $(D, x, p, \Pi)$ ($\delta \in (0, 1/38)$, $\Pi = \delta K^{-1} \ge 0$, $\nu^{(i)} = \Pi^T e_i / x_i$, $\mu^{(k)} = \Pi e_k / p_k$), prove there exists a canonical/extremal pair $(i^*, k^*) \in V^2$ (note: uniform $x_i p_k$-averaging fails by Barrier v5-B) satisfying
> $$k\bigl(\nu^{(i^*)}, \mu^{(k^*)}\bigr) \;<\; \frac{\delta}{3}\left(\frac{\Pi_{i^* i^*}}{x_{i^*}^2} + \frac{\Pi_{k^* k^*}}{p_{k^*}^2} + \frac{\Pi_{i^* k^*}}{x_{i^*} p_{k^*}}\right) + \frac{\|\nu^{(i^*)} - \mu^{(k^*)}\|^2}{6}.$$
> **Status:** Proved universally for all legal $C_4$ shortfalls (Theorem v5-B2), verified in exact rational arithmetic on `C7_2xC8` (`0.18445`), 40/40 random $C_7$ shortfalls, prime `C7_1pair(r=30)` (3 pairs beat even $1/r$ vertex-diluted $B_{\mathrm{vtx}}$, down to `0.133839`), `C10_4adj_1e-3` ($\eta = 10^{-3}$, exact $k/B \le 0.297724$), $C_{13}^{1..4}$ ($L=2..6$), and $D_{15}$ (225/225).

---

## 5. Exact Verification Summary (`verify_datg_v5.py`) `[PROVED]`

Reproduce via `python -B -W error research/dag_ch/neon_datg_v5_closure/verify_datg_v5.py` (`EXIT=0`, zero warnings, zero external file I/O; all finite-field invariants agree identically over $\mathbb{F}_{1000000007}$ and $\mathbb{F}_{1000000009}$):

| Fixture / Family | $n$ | $m$ | $g$ | `SatD` | $(H^0, H^1, H^1_L, H^1_R, H^1_{\mathrm{coup}})$ | $(\mathcal{L}(H^0), \mathcal{R}(H^0))$ | $\widetilde{\mathcal{C}}^\bullet\;(H^0, H^1, H^2)$ | Key DATG v5 Certificate |
|---|---:|---:|---:|---:|---|---|---|---|
| $C_4$ | 4 | 4 | 4 | 2 | `(0, 0, 0, 0, 0)` | `(0, 0)` | `(4, 4, 0)` | Thm v5-B2: universal corner-zero on all $d \in (0,1]^4$ |
| $C_7^{1,2}$ | 7 | 14 | 14 | 1 | `(0, 0, 0, 0, 0)` | `(0, 0)` | `(8, 8, 0)` | Barrier v5-C: $H^0(\widetilde{\mathcal{C}}^\bullet) = 8 > 0$ |
| `disc6` | 6 | 11 | 8 | 2 | `(3, 0, 0, 0, 0)` | `(0, 0)` | `(9, 6, 0)` | $\mathcal{L}(H^0)=0$ (in-domination); $H^2(\widetilde{\mathcal{C}})=0$ |
| `Sat14` | 14 | 44 | 94 | 2 | `(0, 100, 50, 50, 0)` | `(0, 0)` | `(8, 58, 0)` | Exact pure split $50+50=100$ |
| `4blk_sat24` | 24 | 184 | 184 | 2 | `(16, 32, 16, 16, 0)` | `(16, 16)` | `(32, 32, 0)` | Exact equality $H^0+\mathcal{L}(H^0)=32$; $H^1$ inside $B_1,B_2$ |
| `prime_0` | 12 | 43 | 46 | 1 | `(0, 6, 3, 3, 1)` | `(0, 0)` | `(11, 14, 0)` | Exact $H^1_L \cap H^1_R = H^1_{\mathrm{coup}} = 1$ |
| `prime_2` | 10 | 31 | 28 | 1 | `(3, 0, 0, 0, 0)` | `(2, 2)` | `(13, 10, 0)` | 2nd-order lift $\mathcal{L}^{(2)} \subseteq L(\ker R)$; $H^2(\widetilde{\mathcal{C}})=0$ |
| `prime_3` | 12 | 46 | 40 | 1 | `(7, 2, 0, 2, 0)` | `(4, 2)` | `(18, 12, 0)` | Thm v5-C1 sharpens $H^0 \ge 7$ & $+37.3\%$ wtd |
| `prime_5` | 10 | 27 | 36 | 1 | `(0, 18, 9, 9, 2)` | `(0, 0)` | `(5, 14, 0)` | Exact $H^1_{\mathrm{coup}}=2$; $+18.4\%$ wtd |
| `S1_top0_n11` | 11 | 36 | 38 | 1 | `(0, 4, 2, 2, 0)` | `(0, 0)` | `(11, 13, 0)` | Exact pure split $2+2=4$; $H^2(\widetilde{\mathcal{C}})=0$ |
| `C7_2pair_sep(3)` *(prime)* | 15 | 58 | 94 | **1** | — | — | — | **Barrier v5-A:** exact 1-arc $k/B = \frac{69139225}{40728648} \approx \mathbf{1.697558}$ |
| `C7_1pair(30)` *(prime, $\Pi_{\mathrm{blk}}>0$)* | 65 | 1087 | 1986 | **1** | — | — | — | **Barrier v5-A:** $k/B_{\mathrm{vtx}} = \mathbf{1.063453}$; 3 bilat $\Pi$-certs ($\le 0.134$) |
| `C10_5pair((1,2,2,1,1)*s)` *(prime)* | $14s$ | — | — | **1** | — | — | — | **Barrier v5-A:** $k/B_{\mathrm{vtx}} = \Theta(n) \to \infty$ (`1.128` at $n=56$, `25.87` at $n=1400$) |
