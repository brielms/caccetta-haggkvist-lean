# Cycle 1 — Gate 1 Gap A Closure: Unconditional All-Rank Disjoint-Support & Near-Disjoint Sylvester Exclusion on Eulerian Digraphs

**Verdict: `[PROVED]` — Gate 1 Gap A is 100% CLOSED for ALL ranks $r \ge 1$ unconditionally.**

We prove that **NO nonzero Sylvester kernel matrix $Z \ne 0$ of ANY rank $r \ge 1$ with disjoint supports $I \cap S = \emptyset$ and $J \cap R = \emptyset$ exists on ANY finite Eulerian simple digraph** — without requiring `QFree(2)` or `QFree(4)`, without direction-closedness, without commutant rigidity, without characteristic zero, without Harder–Narasimhan flag-dimension bounds, and even when the two generic matrices are **tied ($X = Y$)**. In fact, the same elementary 10-line argument proves an exact near-disjoint exclusion threshold $\max(0, |I \cap S| - 1) + \max(0, |J \cap R| - 1) \le 1$ (ruling out $|I \cap S| \le 1, |J \cap R| \le 2$ and $|I \cap S| \le 2, |J \cap R| \le 1$ at all ranks $r \ge 1$), which is **sharp to the single vertex** on Eulerian digraphs.

We also document **Obstruction A** (the explicit anti-diagonal flag family $\mathcal{V}_{\mathrm{antidiag}}$), proving why Attack A1 (Bruhat two-flag normalization) and Attack A3 (simultaneous two-sided $K$-derivations on `(E2)` + Gate 1 Theorems 4–5) *cannot* alone close Gap A at $r \ge 4$, and showing precisely how the new **Full-Support Generic König–Hall Support-Cut Identity** (Theorem 1) bypasses the flag-dimension deficit completely by exploiting exact row-support vanishing $X[Z_A, A]\,\alpha_A = 0$.

All theorems, exact identities, exhaustive finite-graph verifications, sharpness witnesses, and the anti-diagonal obstruction are independently verified by [verify_gapA.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle1_gate1_gapA_flag_deficit/verify_gapA.py) (100% Python stdlib, `python -B -W error`, `EXIT=0`, `0` warnings).

---

## Executive Summary

| Result | Status | Scope & Sharpness |
|---|---|---|
| **Lemma 1** (Unique-Monomial Leibniz & König–Hall Rank Lemma) | **`[PROVED]`** | Arbitrary simple digraph, arbitrary field $\mathbb{k}$ (all characteristics), generic OR identity diagonals $X_{ii} = 1$: $\operatorname{rank}_L(X[W, S]) = \nu(E_X[W, S])$ |
| **Theorem 1** (Exact Full-Support Generic König–Hall Support-Cut Identity) | **`[PROVED]`** | Arbitrary simple digraph (not necessarily Eulerian), arbitrary rank $r \ge 1$, all characteristics, untied or tied $X = Y$: exact equality $\|(A \cup \partial^- A) \cap R_{\notin E}\| = \|\partial^- A\| + \dim_L \ker(X[Z_A, A]) \ge \|\partial^- A\| + (r - \dim E)$ |
| **Theorem 2** (Unconditional All-Rank Disjoint-Support & Near-Disjoint Sylvester Exclusion — **Closes Gap A**) | **`[PROVED]`** | Arbitrary finite **Eulerian** simple digraph (no `QFree(q)` needed!), ALL ranks $r \ge 1$, all characteristics, untied OR tied $X = Y$: kills all kernels with $I \cap S = J \cap R = \emptyset$, and more generally whenever $\min_{j \in J_{\min}} \max(0, \|A_j \cap O\| - 1) + \min_{i \in I_{\min}} \max(0, \|B_i \cap O'\| - 1) \le 1$ (in particular $\|O\| \le 1, \|O'\| \le 2$ or $\|O\| \le 2, \|O'\| \le 1$) |
| **Sharpness Witnesses** (Exact Threshold Boundary) | **`[PROVED]`** | Threshold is sharp to 1 vertex: tied $X = Y$ rank-2 kernel on $K_6^{\leftrightarrow}$ with $\|O\| = \|O'\| = 2$; untied rank-2 kernel on $K_5^{\leftrightarrow}$ with $\|O\| = 0, \|O'\| = 5$ (satisfying $m_V = 4 \ge m_U + 1 = 3$ strictly) |
| **Obstruction A** (Anti-Diagonal Flag Family $\mathcal{V}_{\mathrm{antidiag}}$ for Pure Transcendence/Bruhat Counting) | **`[OBSTRUCTION]`** | Explicit char-0 family for every $r \ge 3$ in generic Bruhat position $\sigma = \mathrm{id}$ ($\dim G_\sigma = r$), 1-dim commutant ($r \ge 4$), zero HN leftover, with exact derivation-kernel excess $\binom{r}{2} - (r + 1) > 0$ for all $r \ge 4$ |

---

## Setup & Notation

Let $G = (V, A)$ be a finite simple digraph with no self-loops ($A \subseteq \{(u, v) \in V \times V : u \ne v\}$; opposite arcs / digons are permitted unless explicitly stated). For $v \in V$, let $O_v := \{u \in V : (v, u) \in A\}$ and $I_v := \{u \in V : (u, v) \in A\}$. For any $S \subseteq V$, define the exterior in- and out-boundaries
$$\partial^- S := \{v \in V \setminus S : O_v \cap S \ne \emptyset\}, \qquad \partial^+ S := \{v \in V \setminus S : I_v \cap S \ne \emptyset\},$$
and write $\bar{S} := V \setminus S$ and $e(S, T) := |A \cap (S \times T)|$.

Let $\mathbb{k}$ be an arbitrary field (of arbitrary characteristic). Let $X, Y \in \mathbb{k}[X, Y]^{V \times V}$ be matrices supported on $\{(i, i) : i \in V\} \cup A$ such that:
- The arc entries $\{X_{u,v} : (u, v) \in A\}$ are algebraically independent indeterminates over $\mathbb{k}$, and the diagonal entries $X_{i,i}$ are either all $1$ or additional independent indeterminates over $\mathbb{k}$;
- Symmetrically for $Y$ — where $X$ and $Y$ may be **either** algebraically independent **or** tied ($X = Y$).

Let $L$ be any field extension of $\mathbb{k}(X, Y)$ (for instance $L = \overline{\mathbb{Q}(X, Y)}$). Suppose $Z \in L^{V \times V} \setminus \{0\}$ is a putative Sylvester kernel matrix of rank $r \ge 1$ satisfying
$$\operatorname{supp}(X Z) \subseteq A \qquad \text{and} \qquad \operatorname{supp}(Z Y) \subseteq A.$$
Define the four matrix supports and two overlaps:
$$I := \operatorname{rowsupp}(Z), \qquad J := \operatorname{colsupp}(Z), \qquad R := \operatorname{rowsupp}(X Z), \qquad S := \operatorname{colsupp}(Z Y),$$
$$O := I \cap S, \qquad O' := J \cap R.$$
If $Z = U V^\top$ is any rank-$r$ factorization ($U, V \in L^{V \times r}$ of column rank $r$) with $C := X U$ and $D := Y^\top V$, then full column rank of $U, V$ implies $I = \operatorname{rowsupp}(U)$, $J = \operatorname{rowsupp}(V)$, $R = \operatorname{rowsupp}(C)$, and $S = \operatorname{rowsupp}(D)$, matching [the Gate 1 report](../neon_closure_gate1_sylvester_ch4/report.md) identically. For each $j \in J$ and $i \in I$, define the column/row support sets
$$A_j := \operatorname{supp}(Z_{:, j}) \subseteq I, \qquad R_j := \operatorname{supp}\big((X Z)_{:, j}\big) \subseteq R,$$
$$B_i := \operatorname{supp}(Z_{i, :}) \subseteq J, \qquad S_i := \operatorname{supp}\big((Z Y)_{i, :}\big) \subseteq S.$$
Note that $A_j \ne \emptyset$ for all $j \in J$ and $B_i \ne \emptyset$ for all $i \in I$, and in terms of $Z = U V^\top$, $A_j = \{u \in I : U_u \cdot V_j \ne 0\}$, $R_j = R \setminus R_{[V_j]}$, $B_i = \{v \in J : U_i \cdot V_v \ne 0\}$, $S_i = S \setminus S_{[U_i]}$.

---

## 1. `[PROVED]` The Full-Support Generic König–Hall Support-Cut Identity

### `[PROVED]` Lemma 1 (Unique-Monomial Leibniz & König–Hall Rank Lemma)
*Let $W, T \subseteq V$, and let $M := X[W, T] \in L^{W \times T}$ with bipartite support graph $E_M := \{(w, u) \in W \times T : w = u \text{ or } (w, u) \in A\}$. Then over any field $\mathbb{k}$ of any characteristic, with either generic diagonal indeterminates or identity diagonals $X_{i,i} = 1$,*
$$\operatorname{rank}_L(M) \;=\; \nu(E_M),$$
*where $\nu(E_M)$ is the maximum matching size in $E_M$.*

**Proof.** Since $M$ has entries in $\mathbb{k}(X) \subseteq L$, its rank over $L$ equals its rank over $\mathbb{k}(X)$, which is the maximum $k$ for which some $k \times k$ submatrix $M[W_0, T_0]$ ($W_0 \subseteq W, T_0 \subseteq T$) has $\det M[W_0, T_0] \ne 0$ in the polynomial ring $\mathbb{k}[X]$. Expanding by Leibniz,
$$\det M[W_0, T_0] = \sum_{\pi : W_0 \xrightarrow{\sim} T_0} \operatorname{sgn}(\pi) \prod_{w \in W_0} M_{w, \pi(w)}.$$
A bijection $\pi : W_0 \to T_0$ contributes a nonzero summand iff $\pi$ is a perfect matching in $E_M[W_0, T_0]$. Its monomial in the off-diagonal arc indeterminates $\{X_{u,v} : (u, v) \in A\}$ (whether diagonals are $1$ or additional distinct indeterminates $X_{i,i}$) has off-diagonal factor
$$\mathbf{m}_{\mathrm{off}}(\pi) := \prod_{\substack{w \in W_0 \\ \pi(w) \ne w}} X_{w, \pi(w)}.$$
Because all arc indeterminates $X_{w, u}$ ($w \ne u$) are pairwise distinct, unique factorization in $\mathbb{k}[X]$ implies that $\mathbf{m}_{\mathrm{off}}(\pi_1) = \mathbf{m}_{\mathrm{off}}(\pi_2)$ iff $\{(w, \pi_1(w)) : \pi_1(w) \ne w\} = \{(w, \pi_2(w)) : \pi_2(w) \ne w\}$. For each $w \in W_0$, if $\pi_1(w) \ne w$ then $\pi_2(w) = \pi_1(w)$ directly, while if $\pi_1(w) = w$ then no pair with first entry $w$ appears in either set, forcing $\pi_2(w) = w = \pi_1(w)$. Thus $\pi_1 = \pi_2$: **distinct perfect matchings produce strictly distinct monomials**, each with coefficient $\operatorname{sgn}(\pi) \in \{+1, -1\} \subset \mathbb{k}^\times$. Hence $\det M[W_0, T_0] \ne 0$ iff $E_M[W_0, T_0]$ has a perfect matching, so $\operatorname{rank}_L(M) = \nu(E_M)$. $\square$

### `[PROVED]` Theorem 1 (Exact Full-Support Generic König–Hall Support-Cut Identity)
*Let $G = (V, A)$ be any finite simple digraph (not necessarily Eulerian), with $X$ as above.*

1. *(Vector / Factorization-Free Form — Arbitrary Field $L \supseteq \mathbb{k}(X)$):* Let $z \in L^V \setminus \{0\}$ be any nonzero vector with support $A_z := \operatorname{supp}(z) \ne \emptyset$ and image support $R_z := \operatorname{supp}(X z)$. Set $Z_{A_z} := (A_z \cup \partial^- A_z) \setminus R_z$. Then
   $$\big|(A_z \cup \partial^- A_z) \cap R_z\big| \;=\; |\partial^- A_z| + \dim_L \ker\big(X[Z_{A_z},\, A_z]\big) \;\ge\; |\partial^- A_z| + 1, \tag{1a}$$
   and in particular $|R_z| \ge |\partial^- A_z| + 1$.

2. *(Rank-$r$ Subspace Form — Infinite Field $L \supseteq \mathbb{k}(X)$):* Let $U \in L^{V \times r}$ have column rank $r \ge 1$, $C := X U$, $I = \operatorname{rowsupp}(U)$, $R = \operatorname{rowsupp}(C)$. For any proper subspace $E \subsetneq L^r$ of codimension $c := r - \dim E \ge 1$, define $A_E := \{u \in I : U_u \notin E\}$, $R_{\notin E} := \{w \in R : C_w \notin E\}$, and $Z_{A_E} := (A_E \cup \partial^- A_E) \setminus R_{\notin E}$. Then
   $$\big|(A_E \cup \partial^- A_E) \cap R_{\notin E}\big| \;=\; |\partial^- A_E| + \dim_L \ker\big(X[Z_{A_E},\, A_E]\big) \;\ge\; |\partial^- A_E| + c. \tag{1b}$$
   In particular ($E = \{0\}$): $|(I \cup \partial^- I) \cap R| \ge |\partial^- I| + r$, hence $|R| \ge |\partial^- I| + r$.

**Proof.** We prove the core matrix claim once for any nonempty $T \subseteq V$ and subset $W \subseteq T \cup \partial^- T$ such that $M := X[W, T]$ admits a **full-support** kernel vector $\alpha \in (L^\times)^T$ ($M \alpha = 0$ and $\alpha_u \ne 0$ for all $u \in T$).

- *Every row of $M$ is active:* For any $w \in W \subseteq T \cup \partial^- T$, either $w \in T$ (so $(w, w) \in E_M$ via the diagonal entry) or $w \in \partial^- T$ (so $\exists u \in O_w \cap T$ with $(w, u) \in E_M$). Thus $N_W(T) = W$.
- *Maximizer of Hall deficiency equals $T$:* For $S \subseteq T$, define $\operatorname{def}(S) := |S| - |N_W(S)|$, where $N_W(S) := \{w \in W : \exists u \in S,\; (w, u) \in E_M\}$. Choose $S^* \subseteq T$ maximizing $\operatorname{def}(S)$ with value $d := \operatorname{def}(S^*) \ge \operatorname{def}(\emptyset) = 0$. By Hall's defect theorem and Lemma 1,
  $$\operatorname{rank}_L(M) = \nu(E_M) = |T| - d.$$
  Set $T' := T \setminus S^*$ and $W' := W \setminus N_W(S^*)$. By definition of $N_W(S^*)$, $M[W', S^*] = 0$, so restricting $M \alpha = 0$ to rows $W'$ yields $M[W', T']\,\alpha_{T'} = 0$. For every subset $K \subseteq T'$, maximality of $S^*$ gives
  $$|N_{W'}(K)| = |N_W(S^* \cup K)| - |N_W(S^*)| = |K| + \big(d - \operatorname{def}(S^* \cup K)\big) \ge |K|.$$
  By Hall's Marriage Theorem and Lemma 1, $\operatorname{rank}_L(M[W', T']) = \nu(E_M[W', T']) = |T'|$ (full column rank). Therefore $\alpha_{T'} = 0$. Because $\alpha_u \ne 0$ for every $u \in T$, we must have $T' = \emptyset$, i.e. $S^* = T$.
- *Exact identity:* Substituting $S^* = T$ and $N_W(T) = W$ yields $d = |T| - |W|$, hence
  $$|W| = |T| - d = \operatorname{rank}_L(M) = |T| - \dim_L \ker(M).$$

Now specialize $(T, W)$:
- For `(1a)`: take $T = A_z \ne \emptyset$, $W = Z_{A_z} = (A_z \cup \partial^- A_z) \setminus R_z$, and $\alpha = z_{A_z} \in (L^\times)^{A_z}$. For every $w \in Z_{A_z}$, $(X z)_w = 0$ since $w \notin R_z$, so $X[Z_{A_z}, A_z]\,z_{A_z} = 0$, and $\dim_L \ker(X[Z_{A_z}, A_z]) \ge 1$ (since $z_{A_z} \ne 0$). Because $A_z$ and $\partial^- A_z$ are disjoint ($\partial^- A_z \subseteq V \setminus A_z$),
  $$|Z_{A_z}| = |A_z| + |\partial^- A_z| - \big|(A_z \cup \partial^- A_z) \cap R_z\big|.$$
  Equating this with $|A_z| - \dim_L \ker(X[Z_{A_z}, A_z])$ and cancelling $|A_z|$ yields `(1a)`.
- For `(1b)`: pick a basis $\eta_1, \dots, \eta_c$ of $E^\perp \subseteq (L^r)^*$. Since $\operatorname{span}(U_I) = L^r \not\subseteq E$, $A_E \ne \emptyset$ and the $c$ column vectors $U_{A_E}\eta_1^\top, \dots, U_{A_E}\eta_c^\top \in L^{A_E}$ are linearly independent. Every $w \in Z_{A_E}$ satisfies $C_w \in E$, hence $\eta_k(C_w) = (X U \eta_k^\top)_w = 0$ for all $k = 1, \dots, c$, so all $c$ vectors lie in $\ker(X[Z_{A_E}, A_E])$, giving $\dim_L \ker(X[Z_{A_E}, A_E]) \ge c$. Moreover, for each $u \in A_E$, $(\eta_1(U_u), \dots, \eta_c(U_u)) \ne 0$; since $L$ is infinite, a linear combination $\eta = \sum_{k=1}^c \lambda_k \eta_k$ avoids the $|A_E|$ proper hyperplanes in $L^c$ and produces a full-support kernel vector $\alpha = U_{A_E}\eta^\top \in (L^\times)^{A_E}$. The core claim yields `(1b)`. $\square$

*(Verified to exact equality on 20 non-Eulerian disjoint-support kernels across $r \in \{1, 2, 3, 4, 5\}$, two large primes, both generic and identity diagonals, and 60 subspace codimension checks in `Check 1` and `Check 2` of `verify_gapA.py`.)*

---

## 2. `[PROVED]` Unconditional All-Rank Closure of Gap A (Disjoint & Near-Disjoint Supports)

### `[PROVED]` Theorem 2 (Unconditional All-Rank Disjoint-Support & Near-Disjoint Sylvester Exclusion)
*Let $G = (V, A)$ be any finite **Eulerian** simple digraph (no self-loops; digons allowed; **no `QFree(q)` hypothesis required**). Let $X, Y$ have independent arc indeterminates over any field $\mathbb{k}$ of any characteristic (with diagonals either $1$ or independent indeterminates; $X$ and $Y$ may be independent **or tied $X = Y$**), and let $L \supseteq \mathbb{k}(X, Y)$ be any field extension. Suppose $Z \in L^{V \times V} \setminus \{0\}$ (of **any rank $r \ge 1$**) satisfies $\operatorname{supp}(X Z) \subseteq A$ and $\operatorname{supp}(Z Y) \subseteq A$. Set*
$$m_U := \min_{i \in I} |S_i|, \qquad m_V := \min_{j \in J} |R_j|, \qquad I_{\min} := \arg\min_{i \in I} |S_i|, \qquad J_{\min} := \arg\min_{j \in J} |R_j|.$$
*Then:*

1. *(Exact Overlap-Defect Bounds):* For every $j \in J$ and every $i \in I$,
   $$|R_j| \;\ge\; m_U + 1 - \max\big(0,\; |A_j \cap O| - 1\big), \qquad |S_i| \;\ge\; m_V + 1 - \max\big(0,\; |B_i \cap O'| - 1\big). \tag{2}$$

2. *(Complete Closure of Gap A — All Ranks $r \ge 1$):* **No nonzero kernel $Z \ne 0$ of any rank $r \ge 1$ can satisfy $I \cap S = \emptyset$ and $J \cap R = \emptyset$.**

3. *(Sharp Near-Disjoint Exclusion — All Ranks $r \ge 1$):* More generally, **no nonzero kernel $Z \ne 0$ exists whenever**
   $$\min_{j \in J_{\min}} \max\big(0,\; |A_j \cap O| - 1\big) \;+\; \min_{i \in I_{\min}} \max\big(0,\; |B_i \cap O'| - 1\big) \;\le\; 1. \tag{3}$$
   In particular, every nonzero Sylvester kernel on any Eulerian simple digraph satisfies $|I \cap S| + |J \cap R| \ge 4$ (forbidding all $(|O|, |O'|) \in \{(0,0), (0,1), (1,0), (1,1), (0,2), (2,0), (1,2), (2,1)\}$).

**Proof.**
1. *Primal half of `(2)`:* Fix any $j \in J$, and apply Theorem 1(a) to column $z := Z_{:, j} \ne 0$ (whose support is $A_j \ne \emptyset$ and image support is $R_j$):
   $$|R_j| \;\ge\; |\partial^- A_j| + 1.$$
   Because $G$ is simple and Eulerian ($d^+(v) = d^-(v)$ for all $v \in V$),
   $$|A_j|\,|\partial^- A_j| \;\ge\; e(\bar{A}_j, A_j) \;=\; e(A_j, \bar{A}_j).$$
   For every $i \in A_j \subseteq I$ and every $v \in S_i = \operatorname{supp}((Z Y)_{i, :})$, the hypothesis $\operatorname{supp}(Z Y) \subseteq A$ forces $(i, v) \in A$. Hence all vertices in $S_i \setminus A_j$ receive arcs from $i$ crossing from $A_j$ to $\bar{A}_j$:
   $$|A_j|\,|\partial^- A_j| \;\ge\; e(A_j, \bar{A}_j) \;\ge\; \sum_{i \in A_j} |S_i \setminus A_j| \;=\; \sum_{i \in A_j} \big(|S_i| - |S_i \cap A_j|\big) \;\ge\; |A_j|\,m_U - \sum_{i \in A_j} |S_i \cap A_j|.$$
   Since $S_i \subseteq S$ and $A_j \subseteq I$, we have $S_i \cap A_j \subseteq A_j \cap (I \cap S) = A_j \cap O$. Put $k := |A_j \cap O|$.
   - If $k = 0$: $\sum_{i \in A_j} |S_i \cap A_j| = 0$, so dividing by $|A_j| > 0$ gives $|\partial^- A_j| \ge m_U$.
   - If $k \ge 1$: because $G$ has no self-loops, $i \notin S_i$ for every $i \in A_j$. Hence $|S_i \cap A_j| \le k - 1$ for all $k$ vertices $i \in A_j \cap O$, and $|S_i \cap A_j| \le k$ for all remaining vertices $i \in A_j \setminus O$. Therefore
     $$\sum_{i \in A_j} |S_i \cap A_j| \;\le\; k(k - 1) + (|A_j| - k) k \;=\; k|A_j| - k \;<\; k|A_j|.$$
     Dividing $|A_j|\,|\partial^- A_j| > |A_j|(m_U - k)$ by $|A_j| > 0$ yields $|\partial^- A_j| > m_U - k$; since $|\partial^- A_j|$ and $m_U - k$ are integers, $|\partial^- A_j| \ge m_U - k + 1$.

   In both cases ($k = 0$ and $k \ge 1$), $|\partial^- A_j| \ge m_U - \max(0, k - 1)$. Combining with $|R_j| \ge |\partial^- A_j| + 1$ proves the first inequality of `(2)`.

2. *Dual half of `(2)`:* Reverse every arc of $G$ to form $G^{\mathrm{rev}} = (V, A^{\mathrm{rev}})$ (which remains a finite Eulerian simple digraph), and replace $(X, Y, Z)$ by $(Y^\top, X^\top, Z^\top)$. Then $(Y^\top)_{w,u} = Y_{u,w}$ is an independent arc indeterminate on $A^{\mathrm{rev}}$ (still valid even when $X = Y$ because the primal and dual steps never mix entries of $X$ and $Y$ in the same determinant!), $\operatorname{supp}(Y^\top Z^\top) = \operatorname{supp}((ZY)^\top) \subseteq A^{\mathrm{rev}}$, $\operatorname{supp}(Z^\top X^\top) = \operatorname{supp}((XZ)^\top) \subseteq A^{\mathrm{rev}}$, and $(I, J, R, S, O, O', A_j, R_j, B_i, S_i, m_U, m_V)$ swap with $(J, I, S, R, O', O, B_i, S_i, A_j, R_j, m_V, m_U)$. Applying the primal proof to $G^{\mathrm{rev}}$ yields the second inequality of `(2)`.

3. *Contradiction for `(2)`–`(3)`:* Choosing $j^* \in J_{\min}$ and $i^* \in I_{\min}$ attaining the minima in `(3)` and summing the two inequalities of `(2)` gives
   $$m_V + m_U \;=\; |R_{j^*}| + |S_{i^*}| \;\ge\; m_U + m_V + 2 - \Big(\max(0, |A_{j^*} \cap O| - 1) + \max(0, |B_{i^*} \cap O'| - 1)\Big).$$
   Cancelling $m_U + m_V$ yields
   $$\max(0, |A_{j^*} \cap O| - 1) + \max(0, |B_{i^*} \cap O'| - 1) \;\ge\; 2,$$
   contradicting `(3)` (and in particular contradicting $O = O' = \emptyset$, where the LHS is $0$). $\square$

### `[PROVED]` Exact Sharpness of Theorem 2 (`Check 3` & `Check 4` in `verify_gapA.py`)
Every hypothesis in Theorem 2 is sharp:
1. **Eulerianity is necessary:** On non-Eulerian digraphs, genuine disjoint-support ($O = O' = \emptyset$) kernels exist at every rank $r \ge 1$ (`Check 2` exhibits explicit witnesses for $r = 1, 2, 3, 4, 5$).
2. **Threshold `(3)` is sharp to the single vertex:** On the Eulerian complete digraph $K_6^{\leftrightarrow}$ with tied $X = Y$, there is an explicit rank-2 kernel with $I = J = \{0, 1, 2, 3, 4\}$, $R = S = \{0, 1, 5\}$, so $|O| = |O'| = 2$ and $\max(0, |O|-1) + \max(0, |O'|-1) = 2$ (verified across both primes $1000003$ and $1000033$, attaining $m_U = m_V = 2$!). Meanwhile all 300 tested $(|O| = 1, |O'| = 2)$ systems on $K_6^{\leftrightarrow}$ (both untied and tied) and all 4,384 exhaustive maximal disjoint-support systems on $K_4^{\leftrightarrow}$ and $K_5^{\leftrightarrow}$ (untied & tied, generic & identity diagonals) have kernel $= \{0\}$.
3. **Both overlaps $O$ and $O'$ are required on general Eulerian digraphs:** On $K_5^{\leftrightarrow}$ with untied generic $X, Y$, taking $I = \{0, 1, 2\}, S = \{3, 4\}, J = R = \{0, 1, 2, 3, 4\}$ yields a genuine rank-2 kernel with one-sided disjointness $|O| = 0, |O'| = 5$, obeying $m_U = 2$, $m_V = 4 \ge m_U + 1 = 3$ strictly (verified across both primes $1000003$ and $1000033$).

---

## 3. `[OBSTRUCTION]` Why Pure Transcendence / Bruhat / Simultaneous-Derivation Counting Cannot Close Gap A (`Obstruction A`)

Before discovering the König–Hall Support-Cut Identity of Theorems 1–2, we pursued both proposed algebraic-transcendence attacks on Gap A:
- **Attack A1 (Bruhat Simultaneous Two-Flag Normalization):** Placing $(H_\bullet, H'_\bullet)$ into Bruhat-canonical $\mathbb{Q}$-coordinate form $H_k = \operatorname{span}(e_0, \dots, e_{k-1})$, $H'_k = \operatorname{span}(e^*_{\sigma(0)}, \dots, e^*_{\sigma(k-1)})$ eliminates the $\dim\operatorname{Fl}(H'_\bullet)$ flag-moduli penalty over $\mathbb{Q}$ and retains the stabilizer $G_\sigma \times \mathbb{G}_m$ of dimension $r + \operatorname{inv}(\sigma) + 1 \ge r + 1$.
- **Attack A3 (Simultaneous Two-Sided $K$-Derivation System $\mathcal{M}$):** Factoring out scalar amplitudes into $K_{\mathrm{amp}}$ (which $G_\sigma \times \mathbb{G}_m$ fixes pointwise) and differentiating all flag constraints `(F1),(F2)`, both full Filtered Block-Inversion systems `(I1),(I2)` (including $B \setminus \mathcal{C}$ and $B' \setminus \mathcal{D}$!), and all orthogonality pairings `(O1),(O2)` simultaneously yields a cyclic $4 \times 4$ block linear system $\mathcal{M}(\dot{u}_{\mathcal{P}}, \dot{v}_{\mathcal{Q}}) = 0$.

On over 1,500 random and generically aligned instances across $r \in \{3, 4, 5, 6\}$, $\mathcal{M}$ achieved the ideal bound $\dim \ker(\mathcal{M}) - (\dim G_\sigma + 1) \le \mathrm{target}_{\mathrm{Thm4+5}} - (r + 1)$. **However, this fails on an explicit characteristic-zero algebraic family $\mathcal{V}_{\mathrm{antidiag}}$ for every $r \ge 4$, even with 1-dimensional commutant:**

### `[OBSTRUCTION]` Theorem 3 (The Anti-Diagonal Flag Obstruction $\mathcal{V}_{\mathrm{antidiag}}$)
*For every rank $r \ge 3$, consider complete flags $H_k = \operatorname{span}(e_0, \dots, e_{k-1})$ and $H'_k = \operatorname{span}(e^*_0, \dots, e^*_{k-1})$ in generic Bruhat position $\sigma = \mathrm{id}$ ($\dim G_{\mathrm{id}} = r$). Choose a generic lower-triangular basis $B = \{b_0, \dots, b_{r-1}\}$ adapted to $H_\bullet$, and define $B' = \{b'_0, \dots, b'_{r-1}\}$ adapted to $H'_\bullet$ uniquely (up to scale) by the **anti-diagonal orthogonality** condition*
$$b_a \cdot b'_b = 0 \qquad \forall\, a + b \ge r.$$
*Assign $b_{r-1} \in \mathcal{C}$, $b'_{r-1} \in \mathcal{D}$, and for $t = 0, \dots, r - 2$ let $W_0$ have row closures $\operatorname{cl}(X_t) = \operatorname{span}(b_t, \dots, b_{r-1})$ (so $C_t \in \operatorname{cl}(X_t)$ is generic in that span) and $W'_0$ have $\operatorname{cl}(Y_t) = \operatorname{span}(b'_t, \dots, b'_{r-1})$ (so $D_t \in \operatorname{cl}(Y_t)$ is generic in that span), optionally augmented with $r^2$ extra generic $(r-2)$-orthogonal directions in $\mathcal{C}, \mathcal{D}$ so that the commutant $\{T \in \mathrm{Mat}_r : C T V^\top, U T D^\top \text{ zero on all zero pairings}\} = L \cdot I_r$ has dimension $1$ (for $r \ge 4$). Then:*
1. *Both inversion blocks $M_0, M'_0$ are upper-triangular with nonzero diagonals (satisfying all Theorem 5 invertibility hypotheses), and both HN leftovers vanish identically ($\dim(\operatorname{cl}(X_t) \cap H_{t+1}) = \dim(\operatorname{cl}(Y_t) \cap H'_{t+1}) = 1$).*
2. *The exact simultaneous derivation kernel $\ker(\mathcal{M})$ has left-kernel rank deficiency $\delta(\mathcal{M}) = \binom{r}{2}$ arising from the bilinear identities $\sum_{k \ge t} M_{t,k}(b_k \cdot b'_q) = C_t \cdot b'_q = 0$ ($t + q \ge r$), yielding*
   $$\dim_L \ker(\mathcal{M}) - (\dim G_{\mathrm{id}} + 1) - \mathrm{target}_{\mathrm{Thm4+5}} \;=\; \binom{r}{2} - (r + 1) \;>\; 0 \qquad (\forall\, r \ge 4).$$
   *Equivalently, changing basis to $B = \{e_0, \dots, e_{r-1}\}$ makes $b'_{r-1-j} \in \operatorname{span}(e^*_0, \dots, e^*_j)$ carry $\binom{r}{2}$ genuine free algebraic moduli while preserving every zero pairing $C_t \cdot b'_q = 0$ and $b_p \cdot D_q = 0$, so the actual quotient variety $\mathcal{V}_{\mathrm{antidiag}}/(\operatorname{GL}_r \times \mathbb{G}_m)$ has exact transcendence degree $|I| + |J| + |R| + |S| + \Delta_X^{\mathrm{Thm4}} + \Delta_Y^{\mathrm{Thm4}} + \binom{r}{2} - (r + 1)$.*

**Why Theorem 2 kills $\mathcal{V}_{\mathrm{antidiag}}$ immediately:** In $\mathcal{V}_{\mathrm{antidiag}}$, $b_0 \cdot D_j \ne 0$ for all $j \in S$ (forcing $|\partial^- A_{j_0}| \ge |S|$ on $A_{j_0} = I_{b_0}$) while $C_t \cdot b'_{r-1} = 0$ for all $t \ge 1$ (making $|R_{j_{r-1}}|$ small). Pure global transcendence counting `(E2)` cannot see that the sparse generic matrix $X[Z_{A_j}, A_j]$ forces $|R_j| \ge |\partial^- A_j| + 1$ row-by-row; Theorem 1–2 uses exact König–Hall matching rank on $X[Z_{A_j}, A_j]$ directly and kills $\mathcal{V}_{\mathrm{antidiag}}$ (and every disjoint-support configuration at every rank $r \ge 1$) in four lines.

*(Verified for $r = 3, 4, 5, 6, 7$ in `Check 5` of `verify_gapA.py`: exact net excesses $-1, +1, +4, +8, +13$ with commutant dim $= 1$ for $r \ge 4$.)*

---

## 4. Strategic Consequence for Global Weighted-Eulerian `CH(4)` & Handoff to Gap B

1. **Gap A is completely closed for all ranks $r \ge 1$:** Any nonzero rank-$r$ Sylvester kernel on ANY Eulerian simple digraph (even without `QFree(4)`) is now **forced** to have nontrivial overlaps $O = I \cap S$ and $O' = J \cap R$ satisfying
   $$\min_{j \in J_{\min}} \max\big(0,\; |A_j \cap O| - 1\big) \;+\; \min_{i \in I_{\min}} \max\big(0,\; |B_i \cap O'| - 1\big) \;\ge\; 2, \qquad \text{and hence} \qquad |O| + |O'| \ge 4.$$
2. **Direct tools handed off to Gap B (Overlap $O, O' \ne \emptyset$):**
   - **Theorem 1(a)-(b)** holds with **zero** disjoint-support assumption (`|R_j| >= |\partial^- A_j| + 1`, `|(A_E \cup \partial^- A_E) \cap R_{\notin E}| >= |\partial^- A_E| + r - \dim E`, and `|R| >= |\partial^- I| + r`, `|S| >= |\partial^+ J| + r`).
   - **Theorem 2(a)** bounds the overlap defect directly in terms of the **column/row intersections** $|A_j \cap O|$ and $|B_i \cap O'|$ (not merely $|O|$ and $|O'|$), and on `QFree(2)`/`QFree(4)` digraphs the internal arc count $\sum_{i \in A_j} |S_i \cap A_j|$ is further constrained by the absence of digons, 3-cycles, and 4-cycles inside $O$ (for instance, Gate 1 `§5` forces $O = O_{q^*} \sqcup O_\ell$ at $r = 3$ on `QFree(4)`!).

---

## 5. Verification Summary

Running `python -B -W error verify_gapA.py` executes 6 independent deterministic stdlib checks (`EXIT=0`, `0` warnings):
1. **Check 1:** 100 unique-monomial Leibniz checks (identity diagonals, all characteristics) + 200 exact König–Hall $\operatorname{rank} = \nu(E_M)$ checks across primes `1000003` and `1000033` (both generic and identity diagonals).
2. **Check 2:** 20 genuine non-Eulerian disjoint-support kernels across ranks $r \in \{1, 2, 3, 4, 5\}$, two large primes, generic & identity diagonals, verifying Theorem 1(a) column/row identities and 60 exact Theorem 1(b) subspace identities across all codimensions $c \in \{1, \dots, r\}$.
3. **Check 3:** 4,384 exhaustive maximal disjoint-support systems on Eulerian $K_4^{\leftrightarrow}$ ($196 \times 4$) and $K_5^{\leftrightarrow}$ ($900 \times 4$) covering untied & tied $X = Y$ and generic & identity diagonals — 100% kernel $= \{0\}$.
4. **Check 4:** 300 near-disjoint $(|O| = 1, |O'| = 2)$ systems on $K_6^{\leftrightarrow}$ (untied & tied) all have kernel $= \{0\}$; both sharpness witnesses ($K_6^{\leftrightarrow}$ tied at $|O| = |O'| = 2$ and $K_5^{\leftrightarrow}$ untied at $|O| = 0, |O'| = 5$ with $m_U = 2, m_V = 4$) verified across both primes `1000003` and `1000033`.
5. **Check 5:** Obstruction A ($\mathcal{V}_{\mathrm{antidiag}}$, Bruhat $\sigma = \mathrm{id}$, zero HN leftover, commutant dim $= 1$ for $r \ge 4$) verified across $r \in \{3, 4, 5, 6, 7\}$ with exact derivation-kernel excess $\binom{r}{2} - (r + 1) \in \{-1, +1, +4, +8, +13\}$.
6. **Check 6:** Eulerian `QFree(4)` blown-up $C_5[2^5]$ (Gate 1 Obstruction 3 topology): 40 disjoint-support systems (untied & tied) all have kernel $= \{0\}$, and the tied kernel $Z = D_X^{-1} - X^{-1}$ verifies $|O| + |O'| = 20 \ge 4$.
