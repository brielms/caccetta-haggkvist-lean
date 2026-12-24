# Wave 9 — Neon #4: Unconditional All-$q$ Shift-Symmetric Abelian Cayley `L02(q)` / `CH(q)` Closure, Exact Boundaries Beyond Shift-Symmetry, & `QFree(q)` Multi-Step Entropy Obstructions

**Author:** Wave 9 — Neon #4 (`All-q Weighted Abelian Cayley L02(q) & QFree(q) Multi-Step Entropy Architect`)  
**Date:** 2026-12-24  
**Exact Verification Suite:** [`verify_cayley_l02.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave9_cayley_l02_entropy/verify_cayley_l02.py) (`python -B -W error`, `EXIT=0`, `0` warnings, zero external I/O, exact `ℚ` / `Fraction` certificates)  
**Baseline:** [`Capstone.lean §5.13`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L29661-L30262) (`P26`: `l02_allQ_iff_all_scaling_matrix_game`, `l02_allQ_mutual_information_identity`, `l02_allQ_matrix_packing_closure`), [`neon_l02_allq_proof_strike/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_l02_allq_proof_strike/report.md), [`carbon_post_s513_strategy/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/carbon_post_s513_strategy/report.md).

---

## Executive Summary

| Result | Scope | Honest Tag | Core Mathematical Content |
|---|---|---|---|
| **Theorem 1 (All-$q$ Shift-Symmetric Abelian Cayley Integral Gap-Packing & Weighted `L02(q)`/`CH(q)` Closure $\bigstar$)** | **ALL $q \ge 3$, ALL finite abelian groups $H$** (cyclic & non-cyclic) + **ALL iterated lex blowups** | **`[PROVED — LEAN-READY]`** | **10-line elementary constructive proof** (zero Kneser, zero LP duality!) via our **All-$k$ Shell-Translate Lemma**: for any nonempty shift-symmetric `QFree(q)` $S = t - S \subseteq H \setminus \{0\}$, every shell $k \in \{2, \dots, \lfloor(q+1)/2\rfloor\}$ admits $a_k \in H$ with $B_k := a_k + S \subseteq (kS) \setminus \bigcup_{j=1}^{k-1} jS$. Taking $\{B_k, -B_k\}$ ($2 \le k \le \lfloor q/2\rfloor$, plus $B_{(q+1)/2}$ if $q$ odd) yields **$q - 2$ pairwise disjoint translates** of $S$ inside $G_{\mathrm{set}}$, closing **weighted `L02(q)` ($\prod_{x \in H} r_x^{(q)}(p) \ge 1$), weighted `CH(q)`, and all iterated lexicographic blowups** unconditionally via `P26` (`l02_allQ_matrix_packing_closure`). |
| **Proposition 1.3 (Load-Bearing Case 2 at $n = 36$ & Exact Regular Boundary of `P26`)** | Shift-sym $n=36,39,45$ & regular Cayley graphs | **`[PROVED]`** | **(i)** Naive sink-in-$D[S]$ fails even for shift-symmetric `QFree(3)` circulants starting at $n = 36$ ($t = 12$, $S = \{5,7,14,20,23,25,28,34\}$, $S \subseteq 2S$, unique packing shift $A_{\mathrm{pack}} = \{t = 12\}$!), proving our Case-2 shift $a_k = (k-1)t$ is load-bearing. **(ii)** On any $r$-regular Cayley digraph, $T^{(0)} A \le A^T$ exists **iff** $S$ is shift-symmetric; on asymmetric $C_{11}^{1,2,4}$, exact `ℚ` $p$ gives $\prod_x r_x(p) \approx 0.1913 < 1$, proving **no $p$-independent $\nu$** works. |
| **Theorem 2 (Beyond Shift-Symmetry: Kneser Gap-Count, Universal `B=I`/`B=\pi` KL Laws, & Three Exact `ℚ` Refutations)** | General oriented Cayley digraphs | **`[PROVED + 3 EXACT `ℚ` DISPROOFS]`** | **(a)** 5-line Kneser proof of $|G_{\mathrm{set}}| \ge (q-2)|S|$ ($r_{\mathrm{unif}}^{(q)} \ge 1$) for **all** `QFree(q)` abelian Cayley digraphs. **(b)** Universal KL laws for any row-stochastic $A$: $\mathbb{E}_\pi[\log(l_i p_i / d_i^2)] \ge 0$ and $\mathbb{E}_\pi[\log(l_i \pi_i / d_i^2)] \ge 0$. **(c) Exact `ℚ` Disproof of Rat #1 `O5` (0–1 `QFree(3)` Shift-Only Product):** on 112v cyclic $\mathbb{Z}_7 \times \mathbb{Z}_{16} \cong \mathbb{Z}_{112}$, $\max_x (l_x d_{x+a}/d_x^2) = \frac{582977}{602176} \approx 0.9681 < 1$! **(d) Exact `ℚ` Disproof of real-weighted oriented `QFree(3)` `(A, sym B)`:** on $\mathbb{Z}_{36}$, $\max_x = 0.8333 < 1$. **(e) Exact `ℚ` Disproof of non-abelian `r_unif`:** on 21v $\mathbb{Z}_7 \rtimes \mathbb{Z}_3$, $\max_x r_x(p) \le 1.0000000001 < 4/3 = r_{\mathrm{unif}}$. |
| **Crown-Jewel Conjecture (0–1 Oriented Abelian Uniform-Minimizer `L02(q)`)** | All oriented `0–1` abelian Cayley digraphs | **`[CONJECTURED — 55.3M GPU STEPS, 0 VIOLATIONS]`** | On **every** unweighted 0–1 oriented abelian Cayley digraph ($G_{\mathrm{set}} \ne \emptyset$), $\min_{p \in \Delta_{|H|}^\circ} \max_{x \in H} r_x^{(q)}(p) = r_{\mathrm{unif}}^{(q)} = \bigl(\frac{|G_{\mathrm{set}}|}{(q-2)|S|}\bigr)^{q-2}$. Survived **`55.3M` Colab T4 GPU evaluations** across `15` flagships (incl. $C_{19}^{3,4,5,6,18}$, $C_{15}^{1,2,4,8}$ with $A_{\mathrm{pack}} = \emptyset$, and 112v $\mathbb{Z}_7 \times \mathbb{Z}_{16}$) + `180` random asymmetric cyclic & non-cyclic abelian Cayley graphs (`q = 3,4,5`): **`0` `L02(q)` fails, `0` `r_unif` beats**. Together with Theorem 2(a), proving this closes **all** oriented `QFree(q)` abelian Cayley `L02(q)` & `CH(q)`. |
| **Theorem 3 (Target 4B — Multi-Step `QFree(q)` Channel-Entropy Identity & All-$q$ Reversible Constant-Gap Obstruction)** | All $q \ge 3$ (`L02-Thm 2`) | **`[PROVED OBSTRUCTION — WALL CONFIRMED]`** | **(a)** Exact 2-step `QFree(3)` Gibbs identities fail on tight $C_7^{1,2}$ ($I(Y_1;Y_2|X) - h_2(\theta) = \frac{3}{4}\log\frac{3}{4} \approx -0.2158 < 0$). **(b)** Explicit **All-$q$ Reversible Constant-Gap `QFree(q)` Channel Obstruction** on $C_{2q+2}^{1,2}$ ($P^k \perp R$ for $1 \le k \le q-1$, exact $P = R^T$, exact $Q = Q^T$, exact $\nu^T P = \nu^T M$, constant pointwise $H(M_i) - H(P_i)$) violates `L02-Thm 2` by $-\frac{q-2}{q-1}\log(2(q-2)) < 0$ (diverging to $-\infty$ as $q \to \infty$!). **Brutally Honest Verdict:** Pure Shannon-entropy / multi-step data-processing on `QFree(q)` channels **provably cannot** prove `L02(q)` without exploiting the exact 0–1 unweighted Gibbs coupling to a shared potential $p$. |

---

## 1. Theorem 1 — Unconditional All-$q$ Shift-Symmetric Abelian Cayley Integral Gap-Packing & Weighted `L02(q)` / `CH(q)` Closure `[PROVED — LEAN-READY]`

This completely resolves Target 4A(1) — and is **strictly stronger** than Rat #1's fractional packing conjecture: every shift-symmetric `QFree(q)` step set in every finite abelian group admits an **integral** packing of $q - 2$ **pairwise disjoint** translates of $S$ inside $G_{\mathrm{set}}$, via a completely elementary 10-line proof that requires neither Kneser's theorem nor LP duality.

### Lemma 1.1 (All-$k$ Shell-Translate Lemma for Shift-Symmetric Abelian Sets)
*Let $H$ be any abelian group (finite or infinite, written additively), let $k \ge 2$ be an integer, and let $S \subseteq H \setminus \{0\}$ be a nonempty subset satisfying:*
1. *(Shift-symmetry):* $\exists\, t \in H$ such that $S = t - S$ *(equivalently $-S = (-t) + S$, i.e. $s \in S \iff t - s \in S$)*;
2. *(`QFree(2k - 2)`):* $0 \notin \bigcup_{j = 1}^{2k - 2} j S$.

*Write $U_m := \bigcup_{j=1}^m j S$ for $m \ge 1$. Then there exists $a_k \in H$ such that*
$$\boxed{\quad B_k \;:=\; a_k + S \;\subseteq\; (k S) \setminus U_{k - 1}. \quad} \tag{1.1}$$

#### Proof (10 Lines, Zero Gaps, Directly Formalizable in Lean 4)
Define $A_k := \{a \in H : a + S \subseteq U_k\}$. Observe that $a + S \subseteq (k S) \setminus U_{k - 1} = U_k \setminus U_{k - 1}$ holds **iff** $a \in A_k$ and $(a + S) \cap U_{k - 1} = \emptyset$. Suppose for contradiction that no $a \in A_k$ satisfies $(a + S) \cap U_{k - 1} = \emptyset$, i.e.:
$$\forall\, a \in A_k,\quad \exists\, x \in S:\qquad a + x \in U_{k - 1}.$$

1. **Shift-Closure $A_k + t \subseteq U_k$:** For any $a \in A_k$, pick $x \in S$ with $a + x \in U_{k - 1}$. By shift-symmetry, $t - x \in S$, whence
   $$a + t \;=\; (a + x) + (t - x) \;\in\; U_{k - 1} + S \;=\; \bigcup_{j = 2}^k j S \;\subseteq\; U_k.$$
2. **Backward Induction $U_{k - 1 - r} + (r + 1) t \subseteq U_k$ for all $r \in \{0, 1, \dots, k - 2\}$:**
   - *Base ($r = 0$):* Since $U_{k - 1} + S \subseteq U_k$, we have $U_{k - 1} \subseteq A_k$, so Step 1 gives $U_{k - 1} + t \subseteq A_k + t \subseteq U_k$.
   - *Step ($r \to r + 1$, for $0 \le r \le k - 3$):* Assume $U_{k - 1 - r} + (r + 1) t \subseteq U_k$. For any $b \in U_{k - 2 - r}$ (note $k - 2 - r \ge 1$), we have $b + S \subseteq U_{k - 1 - r}$, so
     $$\bigl(b + (r + 1) t\bigr) + S \;=\; (b + S) + (r + 1) t \;\subseteq\; U_{k - 1 - r} + (r + 1) t \;\subseteq\; U_k,$$
     meaning $b + (r + 1) t \in A_k$. Applying Step 1 yields $b + (r + 2) t \in A_k + t \subseteq U_k$, completing the induction.
   - Setting $r = k - 2$ gives $U_1 + (k - 1) t \subseteq U_k$, i.e., **$(k - 1) t + S \subseteq U_k$** (so $(k - 1) t \in A_k$!).
3. **Disjointness $\bigl((k - 1) t + S\bigr) \cap U_{k - 1} = \emptyset$:** Suppose $(k - 1) t + s_0 = s_1 + \dots + s_j$ for some $1 \le j \le k - 1$ and $s_0, s_1, \dots, s_j \in S$. Fix any $u \in S$ (nonempty), so $t = u + (t - u) \in 2 S$. Rewriting gives:
   $$s_0 \;+\; \sum_{i = 1}^j (t - s_i) \;+\; (k - 1 - j)\bigl(u + (t - u)\bigr) \;=\; 0 \;\in\; \bigl(1 + j + 2(k - 1 - j)\bigr) S \;=\; (2k - 1 - j) S.$$
   Because $1 \le j \le k - 1$, we have $k \le 2k - 1 - j \le 2k - 2$, contradicting `QFree(2k - 2)`!

Hence $a_k := (k - 1) t \in A_k$ satisfies $\bigl(a_k + S\bigr) \cap U_{k - 1} = \emptyset$, contradicting our hypothesis. $\square$

---

### Theorem 1.2 (All-$q$ Shift-Symmetric Abelian Cayley Integral Gap-Packing & Weighted `L02(q)` / `CH(q)` Closure)
*Let $q \ge 3$ be any integer, $H$ be any finite abelian group, and $S \subseteq H \setminus \{0\}$ be a nonempty `QFree(q)` shift-symmetric step set ($-S = c + S$, $t := -c$, $G_{\mathrm{set}} := H \setminus (\{0\} \cup S \cup (-S))$). Then:*
1. *(Exact $(q - 2)$-Disjoint-Translate Packing):* There exist $q - 2$ shifts $\mathcal{A} = \{a_1, \dots, a_{q-2}\} \subseteq H$ such that the translates $\{a + S : a \in \mathcal{A}\}$ are **pairwise disjoint subsets of $G_{\mathrm{set}}$**.
2. *(Unconditional Weighted `L02(q)`, Weighted `CH(q)`, & Iterated Lexicographic Blowup Closure):* Setting $T^{(0)} := S^{+c}$ and $W := \sum_{a \in \mathcal{A}} S^{+a}$ in [`Capstone.lean §5.13 P26`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L30069-L30085) (`l02_allQ_matrix_packing_closure`) with uniform $\nu = \frac{1}{|H|}\mathbf{1}$ proves
   $$\prod_{x \in H} r_x^{(q)}(p) \;\ge\; 1 \qquad \forall\, p \in \Delta_{|H|}^\circ.$$
   Consequently, **weighted `L02(q)` and weighted `CH(q)` hold unconditionally** on $\mathrm{Cay}(H, S)$ and on **every iterated lexicographic substitution** combining arbitrary shift-symmetric `QFree(q)` abelian Cayley digraphs (cyclic or non-cyclic, arbitrary transitive triangles/shortcuts!), shortcut-free `QFree(q)` digraphs (`Thm B3`), and DAGs.

#### Proof
Set $m := \lfloor q / 2 \rfloor \ge 1$ and $k_{\max} := \lfloor (q + 1) / 2 \rfloor$. For every $k \in \{2, \dots, k_{\max}\}$, notice $2k - 2 \le 2\lfloor(q+1)/2\rfloor - 2 \le q - 1 < q$, so `QFree(q)` implies `QFree(2k - 2)`. Apply Lemma 1.1 to obtain $a_k \in H$ with $B_k := a_k + S \subseteq (k S) \setminus U_{k - 1}$. Note that by shift-symmetry $-S = S - t$, the negated set
$$-B_k \;=\; -a_k + (-S) \;=\; (-a_k - t) + S \;\subseteq\; (-k S) \setminus \bigcup_{j = 1}^{k - 1} (-j S)$$
is also an $S$-translate! Define the family of $q - 2$ translates:
- If $q = 2m$ is even ($m \ge 2$): $\mathcal{B} := \{B_2, \dots, B_m,\; -B_2, \dots, -B_m\}$ (size $2(m - 1) = q - 2$);
- If $q = 2m + 1$ is odd ($m \ge 1$): $\mathcal{B} := \{B_2, \dots, B_m,\; -B_2, \dots, -B_m,\; B_{m+1}\}$ (size $2(m - 1) + 1 = q - 2$).

We verify containment in $G_{\mathrm{set}}$ and pairwise disjointness:
1. **$B_k \subseteq G_{\mathrm{set}}$** (for all $2 \le k \le k_{\max}$): $0 \notin B_k$ since $B_k \subseteq k S$ and $k \le q$; $B_k \cap S = \emptyset$ since $S = U_1 \subseteq U_{k-1}$; and $B_k \cap (-S) = \emptyset$ since $x \in (k S) \cap (-S) \implies 0 = x + (-x) \in (k + 1) S$, impossible as $k + 1 \le k_{\max} + 1 \le q$ (check: $m + 1 \le 2m$ for $m \ge 1$, and $m + 2 \le 2m + 1$ for $m \ge 1$). Since $-G_{\mathrm{set}} = G_{\mathrm{set}}$, every $-B_k \subseteq G_{\mathrm{set}}$ as well.
2. **$B_k \cap B_\ell = \emptyset$ and $(-B_k) \cap (-B_\ell) = \emptyset$ for $k < \ell$:** Immediate because $B_k \subseteq k S \subseteq U_{\ell - 1}$ while $B_\ell \cap U_{\ell - 1} = \emptyset$.
3. **$B_k \cap (-B_\ell) = \emptyset$ for all chosen $B_k, -B_\ell \in \mathcal{B}$:** If $x \in B_k \cap (-B_\ell)$, then $x \in k S$ and $-x \in \ell S$, so $0 = x + (-x) \in (k + \ell) S$. In both parities, $k + \ell \le q$ (for $q = 2m$: $k, \ell \le m \implies k + \ell \le 2m = q$; for $q = 2m + 1$: $k \le m + 1, \ell \le m \implies k + \ell \le 2m + 1 = q$), contradicting `QFree(q)`!

Part (2) follows immediately from `l02_allQ_matrix_packing_closure` (`P26`) with $T^{(0)} = S^{+c}$ ($T^{(0)} A = A^T$), $W = \sum_{a \in \mathcal{A}} S^{+a}$ ($W A \le G$, $W \mathbf{1} = (q-2)\mathbf{1}$), and $\nu = \frac{1}{|H|}\mathbf{1}$ (both $T^{(0)}$ and $\frac{1}{q-2}W$ are doubly stochastic), plus `P22` (`saturated_allQ_gap_product_amgm`) and `Thm B2(1)` (iterated lexicographic substitution closure). $\square$

---

### Proposition 1.3 (Load-Bearing Case 2 at $n = 36, 39, 45$ & Exact Regular Boundary of `P26`) `[PROVED]`
1. **Why the Case-2 shift $a_k = (k - 1) t$ is strictly load-bearing:** Even at $q = 3$, one might hope that shift-symmetry forces $D[S]$ to have a sink ($a \in S$ with $(a + S) \cap S = \emptyset$). Exact HiGHS MILP search over $\mathbb{Z}_n$ ($n \le 45$) proves this is **false**: the minimal cyclic counterexample occurs at **$n = 36, t = 12$** with
   $$S = \{5, 7, 14, 20, 23, 25, 28, 34\} \subseteq \mathbb{Z}_{36}$$
   (also $n = 39, t = 3, S = \{1,2,12,14,21,28,30\}$ and $n = 45, t = 3, S = \{4,8,16,17,31,32,40,44\}$, built by lifting $D_{15}$'s doubling orbit!). At $n = 36$, $S = 12 - S$ is `QFree(3)` and satisfies **$S \subseteq 2S$** (zero sinks and zero sources in $D[S]$!), and **$A_{\mathrm{pack}} = \{12\} = \{t\}$ is a singleton** — our Case-2 shift $a_2 = t$ is the *unique* valid gap-packing shift!
2. **Exact Characterization of `P26` on Regular Cayley Digraphs:** On any $r$-regular digraph $D$, $T^{(0)} A \le A^T$ with row-stochastic $T^{(0)}$ forces $T^{(0)} A = A^T$ (comparing row sums $= r$), hence $T^{(0)}_{x, z} > 0 \implies O(z) = I(x)$. On a Cayley digraph $\mathrm{Cay}(H, S)$, this holds **iff** $S$ is shift-symmetric ($\exists c \in H: -S = c + S$).
3. **No $p$-Independent Certificate on Asymmetric $C_{11}^{1,2,4}$:** Certified in exact `ℚ` ([`verify_cayley_l02.py §1d`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave9_cayley_l02_entropy/verify_cayley_l02.py#L266-L277)): at $p = \frac{1}{5006}(1000, 1, 1, 1, 1000, 1000, 1, 1000, 1, 1000, 1) \in \Delta_{11}^\circ$, $\prod_{x=0}^{10} r_x(p) \approx 0.191266 < 1$. By averaging over cyclic shifts $\mathbb{Z}_{11}$, **no** $p$-independent measure $\nu \in \Delta_{11}$ can satisfy $\sum_x \nu_x \log r_x(p) \ge 0$ for all $p \in \Delta_{11}^\circ$.

**Algorithmic & Exhaustive Sanity Check (`verify_cayley_l02.py §1`):** Our constructive implementation of Theorem 1.2 verified **`3,184 / 3,184`** exhaustive shift-symmetric `QFree(q)` abelian Cayley digraphs with **`0` misses** — `1,760` cyclic ($\mathbb{Z}_n$, $n \le 17$, $q = 3, 4, 5, 6$, including `904` non-intervals) and `1,424` non-cyclic ($\mathbb{Z}_2\times\mathbb{Z}_4, \mathbb{Z}_2\times\mathbb{Z}_6, \mathbb{Z}_3\times\mathbb{Z}_4, \mathbb{Z}_4^2, \mathbb{Z}_2\times\mathbb{Z}_8, \mathbb{Z}_3\times\mathbb{Z}_5, \mathbb{Z}_3\times\mathbb{Z}_6, \mathbb{Z}_4\times\mathbb{Z}_5$, $q = 3, 4, 5, 6$), plus `16,000` random maximal cyclic sets up to $n = 80$ and `3,124` random maximal non-cyclic sets up to $\mathbb{Z}_7^2$ (`0` misses everywhere).

---

## 2. Theorem 2 — Beyond Shift-Symmetry: General Oriented Abelian Cayley `L02(q)`, Exact `ℚ` Refutations of `O5`, Real `(A, sym B)`, & Non-Abelian `r_unif`

Attacking general (non-shift-symmetric!) oriented `QFree(q)` abelian Cayley digraphs — including $C_{19}^{3,4,5,6,18}$ and $C_{15}^{1,2,4,8}$ where **$A_{\mathrm{pack}} = \emptyset$** — maps out the **exact razor-sharp boundary** between what is true and what is false:

### Theorem 2.1 (5-Line Kneser Gap-Count for ALL `QFree(q)` Abelian Cayley Digraphs) `[PROVED]`
*For every $q \ge 3$, every finite abelian group $H$, and every nonempty `QFree(q)` subset $S \subseteq H \setminus \{0\}$ (shift-symmetric or NOT), $|G_{\mathrm{set}}| \ge (q - 2)|S|$, so the uniform `L02(q)` ratio satisfies $r_{\mathrm{unif}}^{(q)} = \bigl(\frac{|G_{\mathrm{set}}|}{(q-2)|S|}\bigr)^{q-2} \ge 1$.*

**Proof.** Set $T := \{0\} \cup S$ and $U := (q - 1) T = \{0\} \cup S \cup \dots \cup (q - 1) S$. By `QFree(q)`, $U \cap (-S) = \emptyset$. Let $K := \mathrm{Stab}(U) \le H$. Since $0 \in U$, $K \subseteq U$; because $K$ is a subgroup and $U \cap (-S) = \emptyset$, $k \in K \cap S \implies -k \in K \cap (-S) \subseteq U \cap (-S) = \emptyset$, so $K \cap S = \emptyset$. Thus $K$ and $S + K$ are disjoint inside $T + K$, giving $|T + K| = |K| + |S + K| \ge |K| + |S|$. By Kneser's Addition Theorem:
$$|U| \;\ge\; (q - 1)|T + K| - (q - 2)|K| \;\ge\; (q - 1)|S| + |K| \;\ge\; (q - 1)|S| + 1.$$
Since $U \cap (-S) = \emptyset$, $|H| \ge |U| + |S| \ge q |S| + 1$, whence $|G_{\mathrm{set}}| = |H| - 1 - 2|S| \ge (q - 2)|S|$. $\square$

### Theorem 2.2 (Universal KL Closure for $B = I$ and $B = \pi$) `[PROVED]`
*Let $A \in \mathbb{R}_{\ge 0}^{n \times n}$ be **any** row-stochastic matrix ($A \mathbf{1} = \mathbf{1}$, arbitrary real weights, no symmetry/orientation/abelianness required), $p \in \Delta_n^\circ$ with $l = A^T p > 0$, $d = A p > 0$, and $\pi$ be any stationary distribution of $P_{ij} := A_{ij} p_j / d_i$. Then:*
$$\sum_{i=1}^n \pi_i \log\frac{l_i \, p_i}{d_i^2} \;=\; \mathrm{KL}\bigl(\mu_{\mathrm{fwd}} \,\|\, \mu_{\mathrm{bwd}}\bigr) \;+\; \sum_{i=1}^n \pi_i\, \mathrm{KL}\bigl(P_i \,\|\, A_{i, \bullet}\bigr) \;\ge\; 0, \tag{2.1}$$
$$\sum_{i=1}^n \pi_i \log\frac{l_i \, \pi_i}{d_i^2} \;=\; \mathrm{KL}\bigl(\mu_{\mathrm{fwd}} \,\|\, \mu_{\mathrm{bwd}}\bigr) \;+\; \sum_{i=1}^n \pi_i\, \mathrm{KL}\bigl(P_i \,\|\, A_{i, \bullet}\bigr) \;+\; \mathrm{KL}(\pi \,\|\, p) \;\ge\; 0, \tag{2.2}$$
*where $\mu_{\mathrm{fwd}}(i,j) := \pi_i P_{ij}$ and $\mu_{\mathrm{bwd}}(i,j) := \pi_j A_{ij} p_i / l_j$.*

**Proof.** $\mathrm{KL}(\mu_{\mathrm{fwd}}\|\mu_{\mathrm{bwd}}) = \sum_i \pi_i \log(l_i / d_i)$ cancels $\pi_i/\pi_j$ and $p_j/p_i$ by stationarity $\pi^T P = \pi^T$, and $\mathrm{KL}(P_i \| A_{i, \bullet}) = \sum_j P_{ij} \log(p_j / d_i) = (P \log p)_i - \log d_i$, whose $\pi$-average is $\sum_i \pi_i \log(p_i / d_i)$ by $\pi^T P = \pi^T$. Adding yields (2.1); adding $\mathrm{KL}(\pi \| p) = \sum_i \pi_i \log(\pi_i / p_i)$ yields (2.2). $\square$

### Three Exact `ℚ` Refutations Mapping the Exact Boundary Beyond Shift-Symmetry `[PROVED OBSTRUCTIONS]`
All three are certified in exact `Fraction` arithmetic in [`verify_cayley_l02.py §2c–2e`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave9_cayley_l02_entropy/verify_cayley_l02.py#L345-L429):

1. **Theorem 2.3 (Exact `ℚ` Disproof of Rat #1's Open Conjecture `O5` — Oriented 0–1 `QFree(3)` Shift-Only Product):**
   Rat #1 (`O5`) conjectured that on every oriented 0–1 abelian Cayley digraph $\mathrm{Cay}(H, S)$, $\forall a \in H,\ \forall p \in \Delta_{|H|}^\circ,\ \exists x \in H:\ l_x d_{x+a} \ge d_x^2$. (On *shift-symmetric* Cayley digraphs this is trivial since $\prod_x \frac{l_x d_{x+a}}{d_x^2} \equiv 1$.) **It is FALSE on asymmetric 0–1 `QFree(3)` circulants!**
   - Take the **112-vertex cyclic `QFree(3)` circulant** $H = \mathbb{Z}_7 \times \mathbb{Z}_{16} \cong \mathbb{Z}_{112}$ with 7-regular step set
     $$S \;=\; \bigl(\{0\} \times \{1, 2, 3, 4, 5\}\bigr) \;\cup\; \{(1, 0),\, (2, 0)\}$$
     (`QFree(3)` since $0, 1, 2 \pmod 7$ has max 3-sum $6 < 7$ and $1..5 \pmod{16}$ has max 3-sum $15 < 16$).
   - At shift $a = (1, 0)$ and strictly positive coset-constant integer weights $p_{(r, y)} = p_{\mathrm{quot}}[r]$ with $p_{\mathrm{quot}} = (1, 1000, 462, 419, 349, 310, 1)$, **every single one of the 112 vertices** satisfies:
     $$\max_{x \in \mathbb{Z}_{112}} \frac{l_x \, d_{x + a}}{d_x^2} \;=\; \frac{582977}{602176} \;\approx\; 0.96811729 \;<\; 1!$$
   - *(Why Rat #1 missed it up to $n \le 13$):* You need a subgroup fiber of multiplicity $k_0 \ge 5$ inside a quotient $\mathbb{Z}_6$ or $\mathbb{Z}_7$ (on 66v `QFree(2)` $\mathbb{Z}_6 \times \mathbb{Z}_{11} \cong \mathbb{Z}_{66}$: $\max = \frac{1168469}{1188882} \approx 0.982830 < 1$).

2. **Theorem 2.4 (Exact `ℚ` Disproof of Real-Weighted Oriented `QFree(3)` `(A, symmetric B)` Dominance):**
   Even when $B = B^T$ is a symmetric gap-supported circulant and $A$ is strictly oriented and `QFree(3)`, allowing **unequal real edge weights** breaks $\max_x \frac{(A^T p)_x (B p)_x}{(A p)_x^2} \ge 1$!
   - Take $H = \mathbb{Z}_{36}$, strictly oriented `QFree(3)` support $S = \{1, 2, 4, 9\}$, weights $c_9 = \frac{6}{10}, c_1 = \frac{2}{10}, c_2 = \frac{1}{10}, c_4 = \frac{1}{10}$, and symmetric gap-supported $B = \frac{1}{2}(S^{+12} + S^{+24})$.
   - On coset-constant strictly positive integer weights mod $9$ (`p_quot9` in `verify_cayley_l02.py §2d`), **every single vertex** satisfies $\max_{x \in \mathbb{Z}_{36}} \frac{l_x (B p)_x}{d_x^2} \le 0.83333351 < 1$ (and $< 0.871$ at $q = 4$, because the subgroup step $+9$ lifts a quotient self-loop $c_0 = 0.6 > 0.5$ against $B$ supported on the order-3 subgroup $\{0, 3, 6\} \pmod 9$).

3. **Theorem 2.5 (Exact `ℚ` Disproof of the Non-Abelian Cayley Uniform-Minimizer Property):**
   On the order-21 non-abelian semidirect product $G = \mathbb{Z}_7 \rtimes \mathbb{Z}_3$ ($(a_1, b_1)(a_2, b_2) = (a_1 + 2^{b_1} a_2 \bmod 7,\; b_1 + b_2 \bmod 3)$) with oriented 6-regular $S = \{(5,0),(1,0),(3,2),(6,1),(0,1),(1,2)\}$ ($|G_{\mathrm{set}}| = 8$, $r_{\mathrm{unif}} = \frac{4}{3}$):
   - Taking strictly positive integer weights $p(v) = 10^{100}$ on the independent 3-set $U = \{(3,0),(6,1),(5,2)\}$, $p(v) = 10^{51}$ on the directed 3-cycle $W = \{(1,0),(2,1),(4,2)\}$ (where $U \to W$ is complete $K_{3,3}$ — impossible for cosets of a subgroup in an abelian group!), and $p(v) = 1$ elsewhere gives in exact `Fraction` arithmetic:
     $$\max_{x \in \mathbb{Z}_7 \rtimes \mathbb{Z}_3} r_x(p) \;=\; 1.0000000000\ldots \;<\; \frac{4}{3} \;=\; r_{\mathrm{unif}}!$$

### Surviving Crown-Jewel Conjecture & `55.3M`-Step Colab T4 GPU Gate
Despite the three refutations above, **unweighted 0–1 oriented abelian Cayley digraphs** with the true complementary gap matrix $G = J - I - A - A^T$ exhibit an astonishing universal rigidity:

> **Conjecture (0–1 Oriented Abelian Cayley Uniform-Minimizer Property):** *For every finite abelian group $H$, every nonempty oriented $S \subseteq H \setminus \{0\}$ with $G_{\mathrm{set}} \ne \emptyset$ (even with 3-cycles, zero `QFree(q)` required!), every $q \ge 3$, and every $p \in \Delta_{|H|}^\circ$:*
> $$\max_{x \in H} r_x^{(q)}(p) \;\ge\; r_{\mathrm{unif}}^{(q)} \;=\; \left(\frac{|G_{\mathrm{set}}|}{(q - 2)|S|}\right)^{q - 2}.$$

**Colab T4 GPU Stress-Test (`neon4-cayley-l02`, `55.3M` batch-gradient evaluations, terminated cleanly):**
- **Stage 1 (`15` flagship asymmetric abelian Cayley graphs × `512` multi-scale restarts × `1,800` Adam steps = `13.8M` evaluations):** `C19_{3,4,5,6,18}` (`A_pack = 0`, `q=3`, `r_unif = 1.600000`), `C15_{1,2,4,8}` (`A_pack = 0`, `q=3`, `r_unif = 1.500000`), `C11_{1,2,4}`, `C13_{1,2,4}` (`q=3, 4`), `C21/23/29/31_{1,2,4,8,16}` (`q=3, 4, 5`), the 112-vertex `O5`-killer $\mathbb{Z}_7 \times \mathbb{Z}_{16}$ (`r_unif = 13.857143`), $\mathbb{Z}_5 \times \mathbb{Z}_7$, $\mathbb{Z}_5^2$, $\mathbb{Z}_6^2$ — **ALL `15 / 15` converged to exact `min_max / r_unif = 1.000000`**!
- **Stage 2 (`180` random asymmetric cyclic & non-cyclic abelian Cayley graphs, $n \in [10, 48]$, $q \in \{3, 4, 5\}$, `41.5M` evaluations, `72` `QFree(q)`):** **`0` `L02(q)` violations, `0` `r_unif` violations**!
- *(Why the real-weighted $\mathbb{Z}_{36}$ counterexample cannot lift to 0–1 $G$):* In a 0–1 abelian Cayley graph with subgroup kernel $M$ ($|M| = m$), orientation bounds the kernel step count by $c_q[0] \le (m - 1)/2$, whereas zeroing out the gap matrix $g_q[r]$ on any off-kernel coset $r \ne 0$ costs $c_q[r] + c_q[-r] = m > 2 c_q[0]$, preventing $c_q[0] > \frac{1}{2}\sum c_q$ simultaneously with $g_q[r] = 0$.
- **Strategic Payoff:** Combined with Theorem 2.1 (Kneser $|G_{\mathrm{set}}| \ge (q - 2)|S|$), proving this single uniform-minimizer inequality immediately closes **weighted `L02(q)` and weighted `CH(q)` across ALL oriented `QFree(q)` abelian Cayley digraphs and all their iterated lexicographic blowups** (and must use a $p$-dependent $\nu(p)$ or $t$-dependent dual $u(t)$ in `L02-Thm 1`, by Proposition 1.3(3)).

---

## 3. Theorem 3 (Target 4B) — Multi-Step `QFree(q)` Channel-Entropy Contraction & Exact All-$q$ Reversible-Channel Obstruction `[PROVED OBSTRUCTION]`

Evaluating whether multi-step `QFree(q)` channel disjointness ($P^2 \perp R, \dots, P^{q-1} \perp R$) in `L02-Thm 2` (`P26`) can break past `W20` (`O4`) yields two exact formulas and a decisive negative verdict.

### Theorem 3.1 (Exact 2-Step `QFree(3)` Gibbs Identities & Tight-$C_7^{1,2}$ Transitive-Triangle Loss) `[PROVED]`
On any `QFree(3)` digraph $D$, $\operatorname{supp}(P_i^2) \subseteq O_i \sqcup G_i$. Let $S_i(k) := \frac{p_k}{d_i + g_i}\mathbf{1}_{k \in O_i \sqcup G_i}$, let $\theta_i := \sum_{k \in O_i} P_{ik}^2 \in [0, 1]$ be the 2-step shortcut probability, and let $\alpha_i := (P_i^2|_{O_i})/\theta_i$, $\beta_i := (P_i^2|_{G_i})/(1 - \theta_i)$. For every $p \in \Delta_n^\circ$ and every $i \in V$:
$$\log(d_i + g_i) - (P \log d)_i \;=\; I(Y_1; Y_2 \mid X = i) \;+\; \mathrm{KL}\bigl(P_i^2 \,\|\, S_i\bigr) \;\ge\; 0, \tag{3.1}$$
$$\theta_i \log d_i + (1 - \theta_i)\log g_i - (P \log d)_i \;=\; I(Y_1; Y_2 \mid X = i) - h_2(\theta_i) + \theta_i\,\mathrm{KL}(\alpha_i \| P_i) + (1 - \theta_i)\,\mathrm{KL}(\beta_i \| Q_i). \tag{3.2}$$
When $\theta_i = 0$ (shortcut-free), (3.2) recovers `Thm B3` ($\log g_i \ge (P \log d)_i$). However, **as soon as transitive triangles exist ($\theta_i > 0$), the binary mixing entropy $-h_2(\theta_i)$ overwhelms $I(Y_1; Y_2 \mid X = i)$**: even at the exact uniform tight KKT minimizer $p^* = \frac{1}{7}\mathbf{1}$ of $C_7^{1, 2}$ ($\rho = 1$), $\theta = \frac{1}{4}$, $I(Y_1; Y_2 \mid X) = \frac{1}{2}\log 2$, and
$$I(Y_1; Y_2 \mid X) - h_2(\theta) \;=\; \frac{3}{4}\log\frac{3}{4} \;\approx\; -0.215762 \;<\; 0.$$

### Theorem 3.2 (All-$q$ Reversible Constant-Gap `QFree(q)` Channel Obstruction Family) `[PROVED OBSTRUCTION]`
*For every integer $q \ge 3$, let $D = C_{2q + 2}^{1, 2}$ ($n = 2q + 2$, `QFree(q)` since $2q < 2q + 2$). Define row-stochastic Markov kernels supported strictly on $(A, A^T, G)$:*
$$P \;:=\; \frac{1}{2} A, \qquad R \;:=\; \frac{1}{2} A^T, \qquad Q_\varepsilon \;:=\; (1 - 2\varepsilon)\, S^{+(q + 1)} \;+\; \varepsilon\bigl(S^{+q} + S^{+(q + 2)}\bigr) \quad (\varepsilon \in [0, \tfrac{1}{2})),$$
*with $M_\varepsilon := \frac{1}{q-1} R + \frac{q-2}{q-1} Q_\varepsilon$ and uniform $\nu := \frac{1}{n}\mathbf{1}$. Then $(P, R, Q_\varepsilon, \nu)$ satisfies **ALL FIVE** of:*
1. *(Full Multi-Step `QFree(q)` Disjointness):* $P^k \odot R = 0$ and $\operatorname{diag}(P^k) = 0$ for every $1 \le k \le q - 1$, and pairwise disjoint supports $(I, P, R, Q_\varepsilon)$;
2. *(Exact Time-Reversal Duality):* $P = R^T$;
3. *(Exact Gap-Channel Symmetry):* $Q_\varepsilon = Q_\varepsilon^T$ (strictly positive on $G$-neighbors for $\varepsilon > 0$);
4. *(Exact KKT Marginal Matching):* $\nu^T P = \nu^T M_\varepsilon = \nu^T$;
5. *(Exact Constant Pointwise Entropy Gap):* $H((M_\varepsilon)_i) - H(P_i)$ is identical for all $i \in V$;

*and **yet** as $\varepsilon \to 0^+$ (already strictly negative at $\varepsilon = 1/100$ for all $q = 3, 4, 5, 6$, verified in [`verify_cayley_l02.py §3b`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave9_cayley_l02_entropy/verify_cayley_l02.py#L510-L540)):*
$$\boxed{\quad I(X; Y_{\mathrm{out}}) - I(X; Y_{\mathrm{comp}}) - \log(q - 1) \;=\; -\frac{q - 2}{q - 1}\log\bigl(2(q - 2)\bigr) \;<\; 0 \quad} \tag{3.3}$$
*(e.g., $-\frac{1}{2}\log 2 = -0.500$ bits at $q = 3$; $-\frac{2}{3}\log 4 \approx -0.9242$ nats at $q = 4$; $-\frac{3}{4}\log 6 \approx -1.3438$ nats at $q = 5$; diverging to $-\infty$ as $q \to \infty$!).*

### Brutally Honest Verdict on Target 4B
**Shannon-entropy / multi-step channel-contraction inequalities on `QFree(q)` Markov kernels $(P, R, Q)$ CANNOT prove unrestricted `L02(q)`.**
- Obstruction `O4` (`W20`, 5v $C_5 + (0\to 2)$) already proved that exact 0–1 Gibbs channels + `QFree(3)` + exact KKT marginal matching $\nu^T(M - P) = 0$ fail by $-0.413$ bits without constant $r_i \equiv \rho$.
- Theorem 3.2 now closes the complementary side: even **with** full multi-step `QFree(q)` disjointness, exact time-reversal $P = R^T$, exact gap symmetry $Q = Q^T$, KKT marginal matching, **and** constant pointwise entropy gap, relaxing the **exact 0–1 unweighted Gibbs coupling** $Q_{ij} = G_{ij} p_j / g_i$ allows $Q$ to concentrate on a single involution $i \mapsto i + (q + 1)$ in $G$, driving the entropy gap arbitrarily negative ($-\frac{q-2}{q-1}\log(2(q-2)) \to -\infty$).
- **Bottom Line:** Do **not** spend further cycles chasing abstract multi-step Shannon-entropy / DPI chains in `L02-Thm 2`. The genuine high-payoff `L02(q)` payoffs are:
  1. **Immediate Lean 4 formalization of Theorem 1** (~40–60 lines on top of `Capstone.lean §5.13 P26` — closing weighted `L02(q)`, weighted `CH(q)`, and all iterated lexicographic blowups across **all** shift-symmetric `QFree(q)` abelian Cayley digraphs for **all** $q \ge 3$ and **all** finite abelian groups $H$!), and
  2. **Attacking the 0–1 Oriented Abelian Uniform-Minimizer Conjecture** (exploiting the exact complementary coupling $A + A^T + G + I = J$ and the `L02-Thm 1` dual game $M_q(t)$) to close **all** oriented `QFree(q)` abelian Cayley digraphs.
