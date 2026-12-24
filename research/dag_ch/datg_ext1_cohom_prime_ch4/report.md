# DATG Extension #1: Cohomology (`C^•`), Hodge–Tournament Orthogonality, Resolvent/Coupling-Cone (`Π_4`), and Linear `N_2`-Rigidity on Prime Nearly-Regular `O(log n)`-Hole `QFree(4)` Digraphs

**[SUMMARY]** This report extends the Gen 2 Directed Algebraic & Topological Graph Theory (DATG) library ([`GapComplex.lean`](../../../LeanCH/DATG/GapComplex.lean), [`AllQTower.lean`](../../../LeanCH/DATG/AllQTower.lean)) onto Gen 5's **Prime Nearly-Regular $O(\log n)$-Hole `QFree(4)` Regime** ([`astra_c5_eulerian_qfree4_closure/report.md`](../astra_c5_eulerian_qfree4_closure/report.md), Theorems 1 & 2). All eight structural theorems below are completely proved on paper in Lean-ready form and independently verified with exact integer, rational (`Fraction`), and finite-field (`GF(2)`, `GF(1000003)`) linear algebra by [`verify_ext1.py`](verify_ext1.py) (`python -B -W error`, `EXIT=0`, `0` warnings).

| Tag | Result | Core Mathematical Statement |
|---|---|---|
| `[PROVED]` **Thm 1** | **All-$q$ Exact Girth-Partition Complex $\mathcal{M}^\bullet(r_1,r_2,r_3,r_4)$** | For all $q \ge 3$ and $r_1+r_2+r_3+r_4 = q+1$ ($r_i \ge 1$), `FourCycleDiagIncl(H_{r_1}, H_{r_2}, H_{r_3}, H_{r_4}; D_{r_1+r_2} \cap D_{r_3+r_4}^\top, D_{r_2+r_3} \cap D_{r_4+r_1}^\top)` holds deterministically on every `QFree(q)` digraph — sharpening Gen 2's `GapComplex`/`shrunk_N2` ($q=3$), `balanced_middle_gap` ($q=4$: killing ALL holes $G_2$ and acyclic 2-paths $N_2^{\mathrm{acyc}}$), and every layer of Carbon's All-$q$ Tower. |
| `[PROVED]` **Thm 2** | **4-Partite Pure/Coupled `H^1` Filtration, Exact `E(D)` Decomposition, & `3A-C1c = H^0(C_{12}^•)`** | Generalizes Gen 2's 4-term filtration (`h_L, h_R, h_{\mathrm{int}}, h_{\mathrm{coup}}`) to arbitrary asymmetric `FourCycleDiagIncl` complexes; proves $E(D) = \ker K_1(\mathcal{C}_{21}^\bullet) + \ker K_2(\mathcal{C}_{21}^\bullet) - \dim H^1(\mathcal{C}_{21}^\bullet) - 2g(D)$ and $E(D) = \ker K_1(\mathcal{M}_4^\bullet) + \ker K_2(\mathcal{M}_4^\bullet) - \dim H^1(\mathcal{M}_4^\bullet) - 2|N_2^{\mathrm{acyc}}| - 2g(D)$; identifies Gen 5's `3A-C1c` Sylvester kernel identically as $H^0(\mathcal{C}_{12}^\bullet(B, B))$. |
| `[PROVED]` **Thm 3** | **Exact Direct-Sum Splitting & Prime-Lift Functoriality of Astra B's $F_t$** | Under $U \mapsto F_t(U)$ ($b=4a+1\ge 5$, $1\le t<b$), $H_2(F_t(U))$ is $t$-invariant, $|N_2^{\mathrm{acyc}}|$ shifts by $+5t$, and $\mathcal{M}_4^\bullet(F_t(U)) \cong \mathcal{M}_4^\bullet(U) \oplus \mathcal{M}_4^\bullet(J(b,a))^{\oplus 4} \oplus \mathcal{M}_{\mathrm{ext}}^\bullet(b,t)$, with $\mathcal{M}_4^\bullet(J(b,a))$ explicitly acyclic over every field (even $\mathbb{F}_2$), $\ker K_i$ strictly invariant, and $\dim H^1$ shifting by $+10t$ (explaining Astra B's $-20t$ drop as $-10t$ cohomology and $-10t$ acyclic 2-paths). Meanwhile $\ker K_1(\mathcal{C}_{21}^\bullet)$ and $H^0(\mathcal{C}_{12}^\bullet)$ are monotone non-increasing under $F_t$. |
| `[PROVED]` **Thm 4** | **Acyclic-Neighborhood & `FAS`-Deficit Hall Injectivity on $\mathcal{C}_{21}^\bullet$** | On every $C_3$-free digraph, $\mathrm{def}_i^+(R_V^{(1)}) \le \min_{\pi \in \mathfrak{S}(O_i)} \max_{u \in O_i}(b_\pi(u) + d_i^+ - d_u^+)_+$. Immediately closes ALL $d$-out-regular `QFree(4)` digraphs with acyclic out-neighborhoods (zero Eulerian/hole/primeness hypotheses): $\ker K_1(\mathcal{C}_{21}^\bullet) = H^0(\mathcal{C}_{12}^\bullet) = 0$ and $4|A| \le n(n-1) - 2g(D)$. |
| `[PROVED]` **Thm 5** | **Per-Arc $N_2$-Triangle Identity & Global Bochner Trace Law for $\Delta_0(\mathcal{C}_{21}^\bullet)$** | Exact pointwise identity for $|N_2^+(j)\cap N_2^-(i)|$ on every arc $i \to j$; on Eulerian `QFree(4)` graphs, transitive triangles $T_{\mathrm{TT}}$ cancel identically, yielding $\operatorname{tr}(\Delta_0) = m + \sum_v d_v^2 + \operatorname{tr}(A^\top A N_2) + \operatorname{tr}(N_2 H_2 A^\top) + (\text{hole terms})$, with zero-hole equality iff $D$ is locally transitive and $H_2(N_2^+(v), O_v) = \emptyset$. |
| `[PROVED]` **Thm 6** | **Weighted Simplicial Hodge–Tournament Orthogonality & Dual-Tournament Reversal** | Exact weighted simplicial Hodge identity on $K_n$; on any weighted-Eulerian `QFree(4)` digraph $(D, x)$ and tournament completion $T \supseteq H_2$, six of eight transitive triangle types vanish identically, giving $\#_x(\mathrm{C}_1) = P_{N_2,x} + \#_x(\mathrm{T}_{001})$ and preserving cyclic-triangle weight $c_{3,x}(T') = c_{3,x}(T)$ under the dual tournament $T' = (T \setminus A) \sqcup A^\top$ ($S_{T'} = S_T - 2 S_A$). |
| `[PROVED]` **Thm 7** | **Exact $B_4 / B_{H_2}$ Resolvent Bridge, Nearly-Regular Perturbation, & Sym/Skew $\Pi_4$ Split** | $B_{H_2} = I + 2H_2 = J + S_H - G_2$ is always invertible ($\det \equiv 1 \pmod 2$), forcing $\operatorname{rk}(S_H) \ge n - 1 - 2\tau(G_2)$, $\alpha_H(\alpha_H - 1) = z_R^\top G_2 z_R$ ($\alpha_H = 1$ for odd zero-hole graphs), $1 - \mathbf{1}^\top B_4^{-1}\mathbf{1} = (1-\alpha_H) + 2z_L^\top(A-N_2)q$, $1 - \mathbf{1}^\top B_4^{-1}\mathbf{1} = E(D)/n^2 - (16/n^2)\varepsilon^\top B_4^{-1}\varepsilon$ on Eulerian $n = 4d_0+1$, and the exact symmetric/skew $\Pi_4$ congruence split. |
| `[PROVED]` **Thm 8** | **Universal `QFree(4)` Gap-Connectivity & $\Omega(n)$ $N_2$-Vertex-Connectivity / $\mathrm{SatD}_{N_2} = 1$** | Every strongly connected `QFree(4)` digraph ($n \ge 2$) has a connected gap graph $G$ (zero primeness/saturation/Eulerian hypotheses); combined with the sharp 4-line bound $\delta^+(H) \le (k-2)/3$, every graph in Astra B's reduced class ($n > 48\log_2 n + 10c + 5$) has $\kappa_{\mathrm{strong}}(D) = \Omega(n)$, $\kappa_{\mathrm{vert}}(N_2 \cup N_2^\top) \ge \frac{n}{10} - \frac{24}{5}\log_2 n - c = \Omega(n)$, and exact 1D diagonal-commutator kernel $\mathrm{SatD}_{N_2}(D) = 1$. |
| `[CONJECTURE]` **Conj 1–2** | **Sub-$(\log n)^2$ Cohomological Deficit ($\iff$ Wtd-Eulerian `CH(4)`) & `H^0(C_{12}^•) = 0`** | Two surviving unbroken cohomological conjectures directly equivalent to Full All-$n$ Weighted-Eulerian `CH(4)` and `Conj 3A-C1c` respectively (`0` defects across all `42` verified Eulerian `QFree(4)` instances). |

---

## 0. Notation and Fundamental `QFree(4)` Partition

Let $D = (V, A)$ be a finite loopless oriented digraph on $n = |V|$ vertices with $m = |A|$ arcs, adjacency matrix $A \in \{0,1\}^{V \times V}$, out-neighborhoods $O_v = \{u : v \to u\}$, in-neighborhoods $I_v = \{u : u \to v\}$, and degrees $d_v^+ = |O_v|$, $d_v^- = |I_v|$. For $r \ge 1$, let $H_r$ denote Boolean reachability in $1, \dots, r$ steps (`cumBall r` in `AllQTower.lean`) and $D_r = H_r \setminus (I \cup H_{r-1})$ the exact shortest-path distance stratum (`distStratum r`, with $D_1 = A$).

Write `QFree(q)` for the exclusion of directed closed walks of length $1, \dots, q$. On a `QFree(4)` digraph:
- $N_2 := D_2 = H_2 \setminus A$ (strict 2-step out-neighbors), $H_2 = A \sqcup N_2$, and $H_2 \cap H_2^\top = \emptyset$.
- Hence $V \times V$ decomposes into **six pairwise disjoint relations**:
  $$V \times V \;=\; I \;\sqcup\; A \;\sqcup\; A^\top \;\sqcup\; N_2 \;\sqcup\; N_2^\top \;\sqcup\; G_2,$$
  where $G := N_2 \sqcup N_2^\top \sqcup G_2$ is the full gap relation (`isGap`) and $G_2 := J - I - H_2 - H_2^\top$ is the **symmetric 2-hole graph** with $g(D) := \frac{1}{2}|G_2| = \binom{n}{2} - |H_2|$ unordered holes and vertex cover number $\tau(G_2)$.
- The **`CH(4)` excess** is:
  $$E(D) \;:=\; 4m - n(n-1) \;=\; 2\big(2m - |H_2| - g(D)\big) \;=\; 2\big(|A| - |N_2| - g(D)\big).$$
- Decompose $N_2$ further into **5-cycle 2-paths** and **acyclic 2-paths**:
  $$N_2^{\mathrm{cyc}} \;:=\; N_2 \cap D_3^\top, \qquad N_2^{\mathrm{acyc}} \;:=\; N_2 \setminus D_3^\top, \qquad N_2 \;=\; N_2^{\mathrm{cyc}} \sqcup N_2^{\mathrm{acyc}}.$$
  Note that $D_3 \subseteq N_2^\top \sqcup G_2$ on every `QFree(4)` digraph (a shortest 3-walk $u \leadsto_3 v$ cannot lie in $I, A, N_2$ by minimality, nor in $A^\top$ by `QFree(4)`).
- Define the **symmetric and skew triples**:
  $$R_A := A + A^\top,\quad R_N := N_2 + N_2^\top,\quad R_H := H_2 + H_2^\top = J - I - G_2,$$
  $$S_A := A - A^\top,\quad S_N := N_2 - N_2^\top,\quad S_H := H_2 - H_2^\top = S_A + S_N.$$

Recall **Astra B Theorem 1** (`astra_c5_eulerian_qfree4_closure/report.md` §1): Full All-$n$ Weighted-Eulerian `CH(4)` ($\|x\|_2^2 + 4x^\top A x \le 1$ whenever $x \in \Delta_n$, $Ax = A^\top x$) is equivalent to showing that for every fixed $c \ge 0$, every strongly connected, **prime**, Eulerian `QFree(4)` digraph of order $n = 4d_0 + 1$ with:
$$\#\{v : d_v \ne d_0\} \le 4\log_2 n,\quad \max_v |d_v - d_0| \le 4\log_2 n,\quad g(D) \le \log_2 n,\quad \tau(G_2) \le c$$
satisfies $E(D)_+ = o((\log_2 n)^2)$. We denote this class by $\mathcal{P}_4(c)$.

---

## 1. `[PROVED]` All-$q$ Girth-Partition Cohomology and the `QFree(4)` Complexes $\mathcal{C}_{21}^\bullet, \mathcal{M}_4^\bullet, \mathcal{C}_{12}^\bullet$

Recall from [`AllQTower.lean`](../../../LeanCH/DATG/AllQTower.lean#L192-L446) that any 6-tuple of Boolean relations $(R_U, R_X, R_V, R_W; G_L, G_R)$ satisfying the **4-Cycle Diagonal Inclusion axiom**
$$\mathrm{FourCycleDiagIncl}(R_U, R_X, R_V, R_W; G_L, G_R) \;:\iff\; \forall r,i,j,s,\; R_U(r,i) \land R_X(i,j) \land R_V(j,s) \land R_W(s,r) \implies G_L(r,j) \land G_R(i,s)$$
determines, for all block sizes $a,b,c,d : V \to \mathbb{N}$, every field $\mathbb{F}$, and all $U \in \mathrm{Mat}_{c,a}(R_U;\mathbb{F})$, $V \in \mathrm{Mat}_{b,d}(R_V;\mathbb{F})$, a 3-term cochain complex
$$0 \longrightarrow \mathrm{Mat}_{a,b}(R_X) \xrightarrow{\;d_0\;} \mathrm{Mat}_{c,b}(G_L) \oplus \mathrm{Mat}_{a,d}(G_R) \xrightarrow{\;d_1\;} \mathrm{Mat}_{c,d}(R_W^\top) \longrightarrow 0,$$
with $d_0(X) = (\pi_{G_L}(UX), -\pi_{G_R}(XV))$, $d_1(Z_1, Z_2) = \pi_{R_W^\top}(Z_1 V + U Z_2)$, $d_1 \circ d_0 = 0$, stacked maps $K_1 = (L_U^{(1)}, R_V^{(1)})$ on $\mathrm{Mat}_{a,b}(R_X)$ and $K_2 = (L_V^{(2)}, R_U^{(2)})$ on $\mathrm{Mat}_{d,c}(R_W)$ (into $\mathrm{Mat}_{b,c}(G_L^\top) \oplus \mathrm{Mat}_{d,a}(G_R^\top)$), and exact Euler–cohomology identities (`four_partite_relation_complex_exact_cohomology`):
$$\operatorname{rk}(K_1) + \operatorname{rk}(K_2) + \dim H^1 = g_L(c,b) + g_R(a,d), \tag{1.1}$$
$$\dim\ker(K_1) + \dim\ker(K_2) + g_L(c,b) + g_R(a,d) = m_{R_X}(a,b) + m_{R_W}(d,c) + \dim H^1. \tag{1.2}$$

### Theorem 1 (`[PROVED]` — All-$q$ Exact Girth-Partition Complex $\mathcal{M}^\bullet(r_1,r_2,r_3,r_4)$)

Let $q \ge 3$ and let $r_1, r_2, r_3, r_4 \ge 1$ be any integers satisfying $r_1 + r_2 + r_3 + r_4 = q + 1$. Set
$$M_L := D_{r_1 + r_2} \cap D_{r_3 + r_4}^\top, \qquad M_R := D_{r_2 + r_3} \cap D_{r_4 + r_1}^\top.$$
Then on every `QFree(q)` oriented digraph $D$:
1. Whenever $u_0 \xrightarrow{H_{r_1}} u_1 \xrightarrow{H_{r_2}} u_2 \xrightarrow{H_{r_3}} u_3 \xrightarrow{H_{r_4}} u_0$, every leg lies in its top exact stratum: $(u_{k-1}, u_k) \in D_{r_k}$ for all $k \in \{1,2,3,4\}$ (indices mod $4$).
2. Both $\mathrm{FourCycleDiagIncl}(H_{r_1}, H_{r_2}, H_{r_3}, H_{r_4}; M_L, M_R)$ and $\mathrm{FourCycleDiagIncl}(D_{r_1}, D_{r_2}, D_{r_3}, D_{r_4}; M_L, M_R)$ hold deterministically.

**Proof.** Suppose $u_0 \xrightarrow{H_{r_1}} u_1 \xrightarrow{H_{r_2}} u_2 \xrightarrow{H_{r_3}} u_3 \xrightarrow{H_{r_4}} u_0$. For each $k \in \{1,2,3,4\}$, pick a walk $u_{k-1} \leadsto u_k$ of minimal length $\ell_k \in \{1, \dots, r_k\}$. Concatenating all four walks yields a closed walk of length $L = \ell_1 + \ell_2 + \ell_3 + \ell_4 \in [4, q+1]$. Since $D$ is `QFree(q)`, we must have $L \ge q + 1 = r_1 + r_2 + r_3 + r_4$. As $\ell_k \le r_k$ for every $k$, equality $\ell_k = r_k$ holds for all $k$, and no strictly shorter walk from $u_{k-1}$ to $u_k$ exists (nor $u_{k-1} = u_k$, else $L - \ell_k \le q$ gives a forbidden closed walk of length $\ge 3$), proving $(u_{k-1}, u_k) \in D_{r_k}$.

For diagonal $(u_0, u_2)$: concatenating the first two walks gives a walk $u_0 \leadsto u_2$ of length $r_1 + r_2$. If any walk $u_0 \leadsto u_2$ had length $m < r_1 + r_2$, concatenating it with the walk $u_2 \leadsto u_0$ of length $r_3 + r_4$ would produce a closed walk of length $m + r_3 + r_4 \in [2, q]$ (note $r_3 + r_4 \ge 2$), contradicting `QFree(q)`. Hence $(u_0, u_2) \in D_{r_1 + r_2}$. Symmetrically, $u_2 \leadsto u_0$ has length $r_3 + r_4$ and no walk $u_2 \leadsto u_0$ has length $< r_3 + r_4$ (since $r_1 + r_2 \ge 2$), giving $(u_2, u_0) \in D_{r_3 + r_4}$, i.e., $(u_0, u_2) \in M_L$. Shifting indices by $+1 \pmod 4$ gives $(u_1, u_3) \in D_{r_2 + r_3} \cap D_{r_4 + r_1}^\top = M_R$. $\square$

**Immediate Strict Sharpenings of Gen 2 Complexes:**
- **$q = 3,\ (1,1,1,1)$:** $(A, A, A, A;\; N_2 \cap N_2^\top,\; N_2 \cap N_2^\top)$ — strictly shrinks Gen 2's `GapComplex` ($G$) and `shrunk_N2` ($N_2$) to symmetric $C_4$-diagonals only.
- **$q = 4,\ (2,1,1,1)$:** Yields two nested `QFree(4)` complexes (for any $U \in \mathrm{Mat}_{c,a}(N_2)$ or $\mathrm{Mat}_{c,a}(H_2)$, $V \in \mathrm{Mat}_{b,d}(A)$):
  - **Full Half-Gap Complex** $\mathcal{C}_{21}^\bullet := (N_2, A, A, A;\; N_2^\top, N_2)$,
  - **Sharp 5-Cycle Complex** $\mathcal{M}_4^\bullet := (N_2, A, A, A;\; (N_2^{\mathrm{cyc}})^\top, N_2^{\mathrm{cyc}})$.
  Both eliminate **100% of the hole graph $G_2$** from Gen 2's `balanced_middle_gap` codomain ($N_2^\top \sqcup G_2,\ N_2 \sqcup G_2$ in `AllQTower.lean` L1741), and $\mathcal{M}_4^\bullet$ eliminates all acyclic 2-paths $N_2^{\mathrm{acyc}} = N_2 \setminus D_3^\top$ as well.
- **$q = 4,\ (1,1,1,2)$ and $(1,2,1,1)$:** Sharpens Carbon's `AllQTower` layers $k = 1$ ($\mathcal{C}_{12}^\bullet = (A, A, A, N_2; N_2, N_2)$) and $k = 2$ ($(A, N_2, A, A; D_3, D_3)$) to $N_2^{\mathrm{cyc}}$ and $(N_2^{\mathrm{cyc}})^\top$ respectively — removing $G_2$ from layer $k = 2$ as well.
- **All $q \ge 3,\ (1, k, 1, q-1-k)$:** Sharpens every layer $k \in \{1, \dots, q-2\}$ of Carbon's Distance-Strata Tower from $D_{k+1}$ to $D_{k+1} \cap D_{q-k}^\top$.

---

### Theorem 2 (`[PROVED]` — General 4-Partite Pure/Coupled `H^1` Filtration, Exact `QFree(4)` Excess Formulas, & `3A-C1c = H^0(C_{12}^•)`)

1. **(Asymmetric 4-Term Filtration)** For **any** 6-tuple $(R_U, R_X, R_V, R_W; G_L, G_R)$ obeying `FourCycleDiagIncl`, any $a,b,c,d$, any field $\mathbb{F}$, and any $U, V$, define the pure left/right cohomology submodules $H^1_L := \mathrm{im}(\ker \tilde{R}_V^{(1)} \times \{0\} \to H^1)$, $H^1_R := \mathrm{im}(\{0\} \times \ker \tilde{L}_U^{(1)} \to H^1)$, and $H^1_{\mathrm{coup}} := H^1 / (H^1_L + H^1_R)$. Let $l_1 = \operatorname{rk} L_U^{(1)}$, $r_1 = \operatorname{rk} R_V^{(1)}$, $l_2 = \operatorname{rk} L_V^{(2)}$, $r_2 = \operatorname{rk} R_U^{(2)}$, $k_1 = \operatorname{rk} K_1$, $k_2 = \operatorname{rk} K_2$, $t_1 = \operatorname{rk}(X \mapsto \pi_{R_W^\top}(UXV))$, $g_L = m_{G_L}(c,b)$, $g_R = m_{G_R}(a,d)$, and $h_L, h_R, h_{\mathrm{int}}, h_{\mathrm{coup}}$ the dimensions of $H^1_L, H^1_R, H^1_L \cap H^1_R, H^1_{\mathrm{coup}}$. Then:
   $$h_L + l_2 + k_1 = g_L + r_1,\qquad h_R + r_2 + k_1 = g_R + l_1, \tag{1.3}$$
   $$h_{\mathrm{int}} + t_1 + k_1 = r_1 + l_1,\qquad h_{\mathrm{coup}} + t_1 + k_2 = r_2 + l_2, \tag{1.4}$$
   $$\dim H^1 = h_L + h_R - h_{\mathrm{int}} + h_{\mathrm{coup}}. \tag{1.5}$$

2. **(Exact Cohomological `CH(4)` Excess Formulas)** On every `QFree(4)` digraph $D$, at uniform weights $a=b=c=d=\mathbf{1}$, for every field $\mathbb{F}$ and all $U \in \mathbb{F}^{N_2}$, $V \in \mathbb{F}^A$:
   $$E(D) \;=\; \dim\ker K_1(\mathcal{C}_{21}^\bullet) + \dim\ker K_2(\mathcal{C}_{21}^\bullet) - \dim H^1(\mathcal{C}_{21}^\bullet) - 2 g(D), \tag{1.6}$$
   $$E(D) \;=\; \dim\ker K_1(\mathcal{M}_4^\bullet) + \dim\ker K_2(\mathcal{M}_4^\bullet) - \dim H^1(\mathcal{M}_4^\bullet) - 2|N_2^{\mathrm{acyc}}| - 2 g(D). \tag{1.7}$$

3. **(Exact Gen 2 $\leftrightarrow$ Gen 5 Dictionary: `3A-C1c = H^0(C_{12}^•)`)** On every `QFree(3)` (hence every `QFree(4)`) digraph $D$, for any matrix $B \in \mathbb{F}^A$, consider $\mathcal{C}_{12}^\bullet(B, B) = (A, A, A, N_2; N_2, N_2)$ with $U = V = B$. Then its 0th cohomology equals the exact constant-matrix Sylvester kernel space of `Conj 3A-C1c` (`astra_c5_eulerian_qfree4_closure/report.md` §4.2):
   $$H^0(\mathcal{C}_{12}^\bullet(B, B)) \;=\; \ker K_1^{(12)}(B, B) \;=\; \{Z \in \mathbb{F}^A : B Z \in \mathbb{F}^A \text{ and } Z B \in \mathbb{F}^A\}. \tag{1.8}$$
   Moreover, for the Sylvester operator $\Phi(P, Q) = P(I+B) + (I+B)Q$ on $\mathbb{F}^A \oplus \mathbb{F}^A$, its $N_2$-block is identically $\pi_{N_2}(PB + BQ) = R_B^{(1)}(P) + L_B^{(2)}(Q)$ in $\mathcal{C}_{21}^\bullet$, and every $Z \in H^0(\mathcal{C}_{12}^\bullet(B, B))$ generates a polynomial kernel pair $(P, Q) = (-(I+B)Z, Z(I+tB))$ of the detuned Sylvester operator $\Phi(t)(P, Q) = P(I+tB) + (I+B)Q$.

**Proof.**
(1) The proof of `pure_coupled_H1_filtration` in [`GapComplex.lean`](../../../LeanCH/DATG/GapComplex.lean#L5007-L5295) uses only (i) $d_1 \circ d_0 = 0$ (which holds by `relComplex_d1_comp_d0` in `AllQTower.lean`), (ii) the nondegenerate Frobenius trace dualities $\operatorname{rk}(\tilde{R}_V^{(1)}) = \operatorname{rk}(L_V^{(2)}) = l_2$ and $\operatorname{rk}(\tilde{L}_U^{(1)}) = \operatorname{rk}(R_U^{(2)}) = r_2$ (proved in `AllQTower.lean` L329–424 without assuming symmetry of $G_L$ or $G_R$), and (iii) rank-nullity on the projections of $\mathrm{im}(d_0)$ onto $\ker \tilde{R}_V^{(1)} \times \{0\}$, $\{0\} \times \ker \tilde{L}_U^{(1)}$, and their sum. Thus (1.3)–(1.5) hold verbatim for every asymmetric `FourCycleDiagIncl` tuple.

(2) Applying (1.2) to $\mathcal{C}_{21}^\bullet$ at $a=b=c=d=\mathbf{1}$ gives $\dim\ker K_1 + \dim\ker K_2 + 2|N_2| = 2|A| + \dim H^1(\mathcal{C}_{21}^\bullet)$. Subtracting $2g(D)$ and using $E(D) = 2(|A| - |N_2| - g(D))$ yields (1.6). Applying (1.2) to $\mathcal{M}_4^\bullet$ gives $\dim\ker K_1^{\mathrm{cyc}} + \dim\ker K_2^{\mathrm{cyc}} + 2|N_2^{\mathrm{cyc}}| = 2|A| + \dim H^1(\mathcal{M}_4^\bullet)$; substituting $|N_2| = |N_2^{\mathrm{cyc}}| + |N_2^{\mathrm{acyc}}|$ yields (1.7).

(3) Since $D$ is `QFree(3)`, for any $Z, B \in \mathbb{F}^A$ we have $\operatorname{supp}(BZ) \subseteq A \sqcup N_2$ and $\operatorname{supp}(ZB) \subseteq A \sqcup N_2$. Thus $\pi_{N_2}(BZ) = 0 \iff BZ \in \mathbb{F}^A$ and $\pi_{N_2}(ZB) = 0 \iff ZB \in \mathbb{F}^A$, proving (1.8). For $P = -(I+B)Z$ and $Q = Z(I+tB)$, both are arc-supported whenever $Z \in H^0(\mathcal{C}_{12}^\bullet(B,B))$, and $P(I+tB) + (I+B)Q = -(I+B)Z(I+tB) + (I+B)Z(I+tB) = 0$. $\square$

---

### Theorem 3 (`[PROVED]` — Exact Direct-Sum Splitting & Prime-Lift Functoriality under Astra B's $F_t$)

Let $U$ be any `QFree(4)` oriented digraph of order $b = 4a + 1 \ge 5$ (possibly irregular or having isolated vertices, as in Astra B §1.2), let $1 \le t < b$, and let $F_t(U)$ be Astra B's prime lift of order $5b$ (`astra_c5_eulerian_qfree4_closure/report.md` §1.3): five cyclic blocks $(B_0, B_1, B_2, B_3, B_4) = (U, J(b,a), J(b,a), J(b,a), J(b,a))$ with complete joins $B_p \to B_{p+1}$ minus the $t$-edge matching $M_t = \{(i, i) : 0 \le i < t\}$ on each join. Then:

1. **($t$-Invariance of $H_2$ and Exact Acyclic Split)** The two-ball $H_2(F_t(U))$ (and hence $S_H(F_t(U))$, $G_2(F_t(U))$, and $B_{H_2}(F_t(U))$) is **independent of $t \in \{0, 1, \dots, b-1\}$**. Across block pairs $(B_p, B_q)$ ($p, q \in \mathbb{Z}/5\mathbb{Z}$):
   $$N_2[B_p, B_p] = N_2(B_p),\quad N_2[B_p, B_{p+1}] = M_t,\quad N_2[B_p, B_{p+2}] = J_b,$$
   $$N_2^{\mathrm{cyc}}[B_p, B_p] = N_2^{\mathrm{cyc}}(B_p),\quad N_2^{\mathrm{cyc}}[B_p, B_{p+1}] = \emptyset,\quad N_2^{\mathrm{cyc}}[B_p, B_{p+2}] = J_b.$$
   In particular, $g(F_t(U)) = g(U)$ and $|N_2^{\mathrm{acyc}}(F_t(U))| = |N_2^{\mathrm{acyc}}(U)| + 5t$.

2. **(Deterministic Acyclicity of $J(b, a)$ Over Every Field)** For every $a \ge 1$ and $b = 4a + 1$, over **every field $\mathbb{F}$** (including $\mathbb{F}_2$), the all-ones matrices $(U_{\mathrm{mat}}, V_{\mathrm{mat}}) = (N_2, A)$ make $\mathcal{M}_4^\bullet(J(b, a)) = \mathcal{C}_{21}^\bullet(J(b, a))$ **exact (acyclic)**:
   $$\dim\ker K_1 = \dim\ker K_2 = \dim H^1 = 0.$$

3. **(Exact Direct-Sum Splitting of $\mathcal{M}_4^\bullet$)** For every field $\mathbb{F}$ and any $(U_{\mathrm{mat}}, V_{\mathrm{mat}}) \in \mathbb{F}^{N_2(F_t(U))} \times \mathbb{F}^{A(F_t(U))}$ (and in particular, for generic matrices over a large field, or explicitly with $V_{p, p+1} = P_{\mathrm{shift}}$ and all-ones on $J(b,a)$ over every field $\mathbb{F}$):
   $$\mathcal{M}_4^\bullet(F_t(U)) \;\cong\; \mathcal{M}_4^\bullet(U) \;\oplus\; \bigoplus_{p=1}^4 \mathcal{M}_4^\bullet(J(b, a)) \;\oplus\; \mathcal{M}_{\mathrm{ext}}^\bullet(b, t). \tag{1.9}$$
   Whenever each join block $V_{p, p+1} \in \mathbb{F}^{J_b - M_t}$ is invertible (which holds generically since $P_{\mathrm{shift}}$ avoids $M_t \subseteq I_b$) and each $J(b, a)$ block is acyclic:
   $$\dim\ker K_i(\mathcal{M}_4^\bullet(F_t(U))) = \dim\ker K_i(\mathcal{M}_4^\bullet(U)) \quad (i = 1, 2), \qquad \dim H^1(\mathcal{M}_4^\bullet(F_t(U))) = \dim H^1(\mathcal{M}_4^\bullet(U)) + 10 t. \tag{1.10}$$
   Combined with (1.7), Astra B's exact excess drop $E(F_t(U)) - E(U) = -20t$ splits canonically into **$-10t$ from cohomology $\dim H^1(\mathcal{M}_4^\bullet)$** and **$-10t$ from acyclic 2-paths $-2|N_2^{\mathrm{acyc}}|$**.

4. **(Kernel Monotonicity for $\mathcal{C}_{21}^\bullet$ and $\mathcal{C}_{12}^\bullet$)** Whenever the five join blocks of $V_{\mathrm{mat}}$ are invertible and the four $J(b, a)$ blocks are injective, every join block of $\ker K_1(\mathcal{C}_{21}^\bullet(F_t(U)))$ and $H^0(\mathcal{C}_{12}^\bullet(F_t(U)))$ vanishes identically, and the remaining block $X_{0,0}$ satisfies the internal kernel equations plus the $t$ marked-matching constraints on $M_t \subset N_2[B_0, B_1]$:
   $$\dim\ker K_1(\mathcal{C}_{21}^\bullet(F_t(U))) \le \dim\ker K_1(\mathcal{C}_{21}^\bullet(U)), \qquad \dim H^0(\mathcal{C}_{12}^\bullet(F_t(U))) \le \dim H^0(\mathcal{C}_{12}^\bullet(U)). \tag{1.11}$$

**Proof.**
(1) Every cross-block directed cycle requires at least 5 steps, so no external walk of length $\le 3$ returns to its starting block; hence $A, N_2, D_3, N_2^{\mathrm{cyc}}$ restricted to $B_p \times B_p$ equal those of $B_p$. Between $B_p$ and $B_{p+1}$, $A[B_p, B_{p+1}] = J_b - M_t$. For each deleted pair $(i_p, i_{p+1})$ ($0 \le i < t$), at least one of $B_p, B_{p+1}$ is $J(b, a)$ with $a \ge 1$: if $B_{p+1} = J(b,a)$, pick $u_{p+1} \in I_{i_{p+1}}(B_{p+1})$ ($u \ne i$), giving 2-path $i_p \to u_{p+1} \to i_{p+1}$; if $B_p = J(b,a)$, pick $u_p \in O_{i_p}(B_p)$ ($u \ne i$), giving $i_p \to u_p \to i_{p+1}$. Thus $N_2[B_p, B_{p+1}] = M_t$ (even if $U$ has isolated vertices!), so $H_2[B_p, B_{p+1}] = J_b$ is $t$-invariant. Returning from $B_{p+1}$ to $B_p$ advances $+4 \pmod 5$, impossible in $\le 3$ steps (each arc advances $0$ or $+1$), so $D_3[B_{p+1}, B_p] = \emptyset$ and $N_2^{\mathrm{cyc}}[B_p, B_{p+1}] = \emptyset$. Between $B_p$ and $B_{p+2}$, since $b \ge 5$, every $(u_p, v_{p+2})$ has at least $b - 2 \ge 3$ middle vertices in $B_{p+1}$, so $N_2[B_p, B_{p+2}] = J_b$; and returning $B_{p+2} \to B_{p+3} \to B_{p+4} \to B_p$ has at least $(b-1)(b-2) \ge 12$ 3-paths for every pair, so $D_3[B_{p+2}, B_p] = J_b$ and $N_2^{\mathrm{cyc}}[B_p, B_{p+2}] = J_b$.

(2) On $J(b, a)$ ($b = 4a+1$), for each vertex $i$, $O_i = \{i+1, \dots, i+a\}$ and $N_2^+(i) = \{i+a+1, \dots, i+2a\} = (N_2^{\mathrm{cyc}})^+(i)$. At row $i$ with $V = A$, the $a \times a$ block $A[O_i, N_2^+(i)]$ has entry $(i+k, i+a+\ell)$ equal to $1$ iff $a + \ell - k \in \{1, \dots, a\}$, i.e. $\ell \le k$. This is lower-triangular with all $1$s on the main diagonal, hence has determinant $+1 \in \mathbb{Z}$, invertible over every field $\mathbb{F}$. Thus $R_V^{(1)}$ (and symmetrically $L_V^{(2)}$) has full rank $ab = |A|$, forcing $\ker K_1 = \ker K_2 = 0$ and $\dim H^1 = 2|N_2| - 2|A| = 0$.

(3) Write $A(F_t(U)) = \bigsqcup_{p=0}^4 A(B_p) \sqcup \bigsqcup_{p=0}^4 (J_b - M_t)_{p,p+1}$ and $N_2^{\mathrm{cyc}}(F_t(U)) = \bigsqcup_{p=0}^4 N_2^{\mathrm{cyc}}(B_p) \sqcup \bigsqcup_{p=0}^4 (J_b)_{p,p+2}$. Let $X \in \mathbb{F}^{A(F_t(U))}$.
- For an internal block $X_{p,p}$: $X_{p,p} V_{p,p+1}$ lands in $[B_p, B_{p+1}]$ where $N_2^{\mathrm{cyc}} = \emptyset$, so only $X_{p,p} V_{p,p}$ survives in $\pi_{N_2^{\mathrm{cyc}}}(XV)$. Similarly, $U_{p-2,p} X_{p,p}$ lands in $[B_{p-2}, B_p]$ (where $(N_2^{\mathrm{cyc}})^\top = \emptyset$) and $U_{p-1,p} X_{p,p}$ lands in $[B_{p-1}, B_p]$ (where $(N_2^{\mathrm{cyc}})^\top = \emptyset$), so only $U_{p,p} X_{p,p}$ survives in $\pi_{(N_2^{\mathrm{cyc}})^\top}(UX)$.
- For a join block $X_{p,p+1}$: $X_{p,p+1} V_{p+1,p+1}$ lands in $[B_p, B_{p+1}]$ ($N_2^{\mathrm{cyc}} = \emptyset$) and $U_{p,p} X_{p,p+1}$ lands in $[B_p, B_{p+1}]$ ($(N_2^{\mathrm{cyc}})^\top = \emptyset$), so only $X_{p,p+1} V_{p+1,p+2} \in (J_b)_{p,p+2}$ and $U_{p-2,p} X_{p,p+1} \in (J_b)_{p-2,p+1} = (N_2^{\mathrm{cyc}})^\top[B_{p-2}, B_{p+1}]$ survive.
- By identical block accounting on $d_1$, no cross-term mixes internal and external blocks, establishing the exact direct-sum decomposition (1.9).

In $\mathcal{M}_{\mathrm{ext}}^\bullet(b, t)$, $C^0_{\mathrm{ext}}$ and $C^2_{\mathrm{ext}}$ each have dimension $5(b^2 - t)$ and $C^1_{\mathrm{ext}}$ has dimension $10b^2$. Since the cyclic shift permutation $P_{\mathrm{shift}}$ ($i \mapsto i+1 \bmod b$) has zero diagonal and hence is supported on $J_b - M_t$, each $b \times b$ join block $V_{p,p+1}$ is generically invertible (and deterministically invertible at $V_{p,p+1} = P_{\mathrm{shift}}$ over every field $\mathbb{F}$). Therefore $X_{p,p+1} \mapsto X_{p,p+1} V_{p+1,p+2}$ is injective on $C^0_{\mathrm{ext}}$ and $W_{p+1,p+2} \mapsto V_{p,p+1} W_{p+1,p+2}$ is injective on $C^2_{\mathrm{ext}}$, giving $\ker K_{1,\mathrm{ext}} = \ker K_{2,\mathrm{ext}} = 0$ and $\dim H^1(\mathcal{M}_{\mathrm{ext}}^\bullet(b,t)) = 10b^2 - 2\cdot 5(b^2 - t) = 10t$. Adding the summands yields (1.10).

(4) In $\mathcal{C}_{21}^\bullet(F_t(U))$ (and identically in $\mathcal{C}_{12}^\bullet(F_t(U))$), any $X \in \ker K_1$ satisfies $\pi_{N_2[B_p, B_{p+2}]}(X V) = X_{p,p+1} V_{p+1,p+2} = 0$, forcing $X_{p,p+1} = 0$ for all $p$ since $V_{p+1,p+2}$ is invertible. For $p \in \{1,2,3,4\}$, $\pi_{N_2[B_p, B_p]}(X_{p,p} V_{p,p}) = 0$ forces $X_{p,p} = 0$ by injectivity on $J(b,a)$. Thus $X$ is supported solely on $B_0 \times B_0$, where it lies in the internal kernel of $U$ (plus the extra constraints $(X_{0,0} V_{0,1})_{i,i} = 0$ for $0 \le i < t$), proving (1.11). $\square$

> **Structural Consequence for Astra B Theorem 1:** Theorem 3 reveals a sharp dichotomy between $\mathcal{M}_4^\bullet$ and $\mathcal{C}_{21}^\bullet$ along Astra B's prime-lift tower $B \mapsto F_{b-1}(B) \mapsto F_1^q(F_{b-1}(B))$. In $\mathcal{M}_4^\bullet$, the kernel defect $\ker K_1^{\mathrm{cyc}} + \ker K_2^{\mathrm{cyc}}$ is **strictly invariant** under every prime lift (even as $n = 5^{q+1} b \to \infty$), proving that primeness and near-regularity alone cannot force $\ker K_1^{\mathrm{cyc}} = 0$ (verified on prime `F_8(AltC6)`, which retains $\ker K_1^{\mathrm{cyc}} = 12$!). In contrast, $\mathcal{C}_{21}^\bullet$ couples the $5t$ marked pairs in $N_2^{\mathrm{acyc}}$ into block $B_0$, actively shrinking the kernel (dropping `AltC6`'s kernel from $3$ to $0$ or $1$ depending on whether the unique unmarked vertex lies in a small class).

---

### Theorem 4 (`[PROVED]` — Acyclic-Neighborhood & `FAS`-Deficit Hall Injectivity Bound on $\mathcal{C}_{21}^\bullet$)

Let $D = (V, A)$ be any $C_3$-free oriented digraph. For every vertex $i \in V$ and every linear ordering $\pi = (v_1, \dots, v_{d_i^+})$ of $O_i$, let $b_\pi(v_k) := |\{a < k : v_k \to v_a\}|$ be the backward out-degree of $v_k$ inside $D[O_i]$. Then the exact Hall deficit of the right map $R_V^{(1)} : \mathbb{F}^A \to \mathbb{F}^{N_2}$ at vertex $i$ satisfies:
$$\mathrm{def}_i^+(R_V^{(1)}) \;:=\; \max_{S \subseteq O_i}\Big(|S| - |O(S) \cap N_2^+(i)|\Big) \;\le\; \min_{\pi \in \mathfrak{S}(O_i)} \max_{u \in O_i} \big(b_\pi(u) + d_i^+ - d_u^+\big)_+. \tag{1.12}$$

**Corollary 4.1 (Unconditional Closure of Out-Regular Acyclic-Neighborhood `QFree(4)` Digraphs).**
If $D$ is a $d$-out-regular `QFree(4)` digraph (not necessarily Eulerian, prime, or low-hole) in which $D[O_i]$ is acyclic for every $i \in V$, then:
1. $R_V^{(1)} : \mathbb{F}^A \to \mathbb{F}^{N_2}$ is generically injective ($\dim\ker R_V^{(1)} = 0$), hence $\dim\ker K_1(\mathcal{C}_{21}^\bullet) = 0$ and **$H^0(\mathcal{C}_{12}^\bullet(B, B)) = 0$** (closing `Conj 3A-C1c` unconditionally on this class);
2. $|O_i| \le |N_2^+(i)|$ at every vertex $i \in V$, $|A| \le |N_2|$, and $4|A| \le n(n-1) - 2 g(D)$.

**Proof.** Fix $i \in V$, any ordering $\pi = (v_1, \dots, v_{d_i^+})$ of $O_i$, and any nonempty $S \subseteq O_i$. Let $v_k \in S$ be the element of $S$ with maximum index $k$ in $\pi$; then $k \ge |S|$. Every out-neighbor of $v_k$ inside $O_i$ either has index $> k$ (at most $d_i^+ - k$ vertices) or index $< k$ (exactly $b_\pi(v_k)$ vertices), so $|O_{v_k} \cap O_i| \le d_i^+ - k + b_\pi(v_k) \le d_i^+ - |S| + b_\pi(v_k)$. Because $D$ is $C_3$-free, $O_{v_k} \subseteq O_i \sqcup N_2^+(i)$, whence
$$|O(S) \cap N_2^+(i)| \;\ge\; |O_{v_k} \cap N_2^+(i)| \;=\; d_{v_k}^+ - |O_{v_k} \cap O_i| \;\ge\; |S| - \big(b_\pi(v_k) + d_i^+ - d_{v_k}^+\big).$$
Rearranging gives $|S| - |O(S) \cap N_2^+(i)| \le \max_{u \in O_i}(b_\pi(u) + d_i^+ - d_u^+)_+$, and taking the minimum over $\pi$ proves (1.12). Under the hypotheses of Corollary 4.1, each $D[O_i]$ admits a topological order $\pi$ with $b_\pi \equiv 0$, and $d_i^+ = d_u^+ = d$, so $\mathrm{def}_i^+(R_V^{(1)}) = 0$ for every $i$. By Hall's theorem (Edmonds' generic rank theorem on each row block $i$), $R_V^{(1)}$ is generically injective, implying $\ker K_1(\mathcal{C}_{21}^\bullet) = 0$ and $H^0(\mathcal{C}_{12}^\bullet) = \ker L_B^{(12)} \cap \ker R_B^{(1)} = 0$. Taking $S = O_i$ gives $|O_i| \le |N_2^+(i)|$, summing over $i$ gives $|A| \le |N_2|$, and $E(D) = 2(|A| - |N_2| - g(D)) \le -2g(D)$. $\square$

---

## 2. `[PROVED]` Bochner Trace Law, Weighted Simplicial Hodge–Tournament Orthogonality, and Resolvent / $\Pi_4$ Coupling-Cone Identities

### Theorem 5 (`[PROVED]` — Exact Per-Arc $N_2$-Triangle Identity & Global Bochner Trace Formula for $\Delta_0(\mathcal{C}_{21}^\bullet)$)

Let $D = (V, A)$ be any `QFree(4)` oriented digraph.
1. **(Pointwise Per-Arc Identity)** For every arc $i \to j$ of $D$:
   $$|N_2^+(j) \cap N_2^-(i)| \;=\; 1 + |H_2^-(i)| - |H_2^-(j)| + |O_i \cap H_2^-(j)| + |N_2^+(i) \cap H_2^-(j)| + |G_2(i) \cap H_2^-(j)| - |N_2^-(i) \cap G_2(j)|. \tag{2.1}$$
2. **(Global Bochner Trace Law)** Over $\mathbb{R}$ with the Frobenius inner product, let $\Delta_0 = d_0^* d_0$ be the 0-form Hodge Laplacian of $\mathcal{C}_{21}^\bullet$ at $(U, V) = (N_2, A)$, i.e. $\Delta_0(X) = \pi_A\big(N_2^\top \pi_{N_2^\top}(N_2 X) + \pi_{N_2}(X A) A^\top\big)$. If $D$ is **Eulerian**, then the transitive-triangle counts $T_{\mathrm{TT}}$ cancel identically between the left and right channels, giving:
   $$\operatorname{tr}(\Delta_0) \;=\; m + \sum_{v \in V} d_v^2 + \operatorname{tr}(A^\top A N_2) + \operatorname{tr}(N_2 H_2 A^\top) + \operatorname{tr}(A H_2^\top G_2) - \operatorname{tr}(A G_2 N_2). \tag{2.2}$$
   When $g(D) = 0$ (zero holes), $\operatorname{tr}(\Delta_0) \ge m + \sum_{v \in V} d_v^2$, with equality if and only if $D$ is locally transitive (every $D[O_v]$ and $D[I_v]$ is a transitive tournament) and $H_2(N_2^+(v), O_v) = \emptyset$ for all $v \in V$.

**Proof.**
(1) Fix an arc $i \to j$. Relative to $i$, the vertex set $V$ partitions into six disjoint subsets $V = \{i\} \sqcup I_i \sqcup N_2^-(i) \sqcup O_i \sqcup N_2^+(i) \sqcup G_2(i)$. Since $i \to j$, we have $\{i\} \sqcup I_i \subseteq H_2^-(j)$ (every $u \to i$ gives $u \to i \to j$), so intersecting $H_2^-(j)$ with the 6-way partition yields
$$|H_2^-(j)| = 1 + |I_i| + |N_2^-(i) \cap H_2^-(j)| + |O_i \cap H_2^-(j)| + |N_2^+(i) \cap H_2^-(j)| + |G_2(i) \cap H_2^-(j)|.$$
Next, take any $r \in N_2^-(i)$. We cannot have $r = j$ (as $j \in O_i$) nor $j \to r$ (else $r \leadsto_2 i \to j \to r$ is a $C_4$). Hence $N_2^-(i)$ partitions into three disjoint subsets:
$$N_2^-(i) \;=\; \big(N_2^-(i) \cap H_2^-(j)\big) \;\sqcup\; \big(N_2^-(i) \cap N_2^+(j)\big) \;\sqcup\; \big(N_2^-(i) \cap G_2(j)\big).$$
Eliminating $|N_2^-(i) \cap H_2^-(j)|$ and using $|I_i| + |N_2^-(i)| = |H_2^-(i)|$ gives (2.1).

(2) For each basis arc $E_{i,j}$, the diagonal entry $(\Delta_0)_{(i,j),(i,j)}$ equals $\|L_{N_2}(E_{i,j})\|_F^2 + \|R_A(E_{i,j})\|_F^2 = |N_2^+(j) \cap N_2^-(i)| + |N_2^+(i) \cap O_j|$. Since $O_j \subseteq O_i \sqcup N_2^+(i)$, we have $|N_2^+(i) \cap O_j| = d_j^+ - |O_i \cap O_j|$. Meanwhile $|O_i \cap H_2^-(j)| = |O_i \cap I_j| + |O_i \cap N_2^-(j)|$. Summing over all arcs $i \to j$ on an Eulerian digraph:
- $\sum_{i \to j} (|H_2^-(i)| - |H_2^-(j)|) = \sum_v (d_v^+ - d_v^-)|H_2^-(v)| = 0$;
- $\sum_{i \to j} |O_i \cap I_j| = T_{\mathrm{TT}} = \sum_{i \to j} |O_i \cap O_j|$ cancel identically;
- $\sum_{i \to j} d_j^+ = \sum_j d_j^- d_j^+ = \sum_v d_v^2$;
- $\sum_{i \to j} |O_i \cap N_2^-(j)| = \operatorname{tr}(A^\top A N_2)$, $\sum_{i \to j} |N_2^+(i) \cap H_2^-(j)| = \operatorname{tr}(N_2 H_2 A^\top)$, $\sum_{i \to j} |G_2(i) \cap H_2^-(j)| = \operatorname{tr}(A H_2^\top G_2)$, and $\sum_{i \to j} |N_2^-(i) \cap G_2(j)| = \operatorname{tr}(A G_2 N_2)$.
This establishes (2.2). When $G_2 = 0$, the last two terms vanish and $\operatorname{tr}(A^\top A N_2), \operatorname{tr}(N_2 H_2 A^\top) \ge 0$; vanishing of $\operatorname{tr}(A^\top A N_2)$ forces every $D[O_v]$ to have zero non-arcs (hence to be a $C_3$-free tournament, i.e., a transitive tournament), and Eulerian balance $\sum_v \binom{d_v^-}{2} = \sum_v \binom{d_v^+}{2} = T_{\mathrm{TT}} = \sum_v |A[I_v]|$ automatically forces every $D[I_v]$ to be a transitive tournament as well. $\square$

---

### Theorem 6 (`[PROVED]` — Weighted Simplicial Hodge–Tournament Orthogonality & Dual-Tournament Reversal)

Let $K_n$ be the complete graph on $V$, $x \in \mathbb{R}^V$ any vertex weight vector with $X = \sum_{v \in V} x_v$, and $d : C^1(K_n) \to C^2(K_n)$ the simplicial coboundary $(d\omega)(u,v,w) = \omega_{uv} + \omega_{vw} + \omega_{wu}$ on skew-symmetric matrices $\omega = -\omega^\top$.

1. **(Weighted Simplicial Hodge–Bochner Identity)** For every skew-symmetric $\omega \in \mathbb{R}^{V \times V}$:
   $$\sum_{\{u,v,w\}} x_u x_v x_w \big((d\omega)(u,v,w)\big)^2 + \sum_{v \in V} x_v (\omega x)_v^2 \;=\; X \sum_{\{u,v\}} x_u x_v \, \omega_{uv}^2. \tag{2.3}$$
2. **(Exact 3-Term Weighted Triangle Balance on `QFree(4)`)** Let $D = (V, A)$ be any `QFree(4)` digraph, let $T \supseteq H_2$ be any tournament completion of $H_2$ (as in Astra B Theorem 2, so $A$ marks $\le 1$ arc of every cyclic 3-cycle of $T$), and let $T' := (T \setminus A) \sqcup A^\top$ be the **dual tournament** obtained by reversing $A$ inside $T$ (so $S_{T'} = S_T - 2 S_A$). Write $\mathrm{C}_1(T, A)$ for cyclic 3-cycles of $T$ containing one arc of $A$, $\mathrm{T}_{110}(T, A)$ for transitive $T$-triangles $u \to v \to w, u \to w$ with $u \to v, v \to w \in A, u \to w \notin A$ (strict 2-paths), and $\mathrm{T}_{001}(T, A)$ for transitive $T$-triangles with $u \to w \in A$ and $u \to v, v \to w \notin A$. Then for every $x \in \mathbb{R}^V$:
   $$2\big(\#_x(\mathrm{C}_1) - \#_x(\mathrm{T}_{110}) - \#_x(\mathrm{T}_{001})\big) + \sum_{v \in V} x_v (S_A x)_v \big((S_T - S_A) x\big)_v \;=\; 0, \tag{2.4}$$
   where $\#_x(\mathcal{F}) := \sum_{\{u,v,w\} \in \mathcal{F}} x_u x_v x_w$. In particular, whenever $(D, x)$ is **weighted-Eulerian** ($A x = A^\top x \iff S_A x = 0$):
   $$\#_x(\mathrm{C}_1(T, A)) \;=\; P_{N_2, x}(D) + \#_x(\mathrm{T}_{001}(T, A)), \qquad c_{3,x}(T') \;=\; c_{3,x}(T), \tag{2.5}$$
   and $\sum_{\{u,v,w\}} x_u x_v x_w (d S_A)(u,v,w)^2 = X \, x^\top A x$.

**Proof.**
(1) Expanding the left-hand side of (2.3) over unordered triples $\{u,v,w\}$ gives
$$\sum_{\{u,v\}} x_u x_v (X - x_u - x_v) \omega_{uv}^2 + 2 \sum_{\{u,v,w\}} x_u x_v x_w (\omega_{uv}\omega_{vw} + \omega_{vw}\omega_{wu} + \omega_{wu}\omega_{uv}).$$
Expanding $\sum_v x_v (\sum_{u \ne v} x_u \omega_{vu})^2$ gives $\sum_{\{u,v\}} x_u x_v (x_u + x_v) \omega_{uv}^2 + 2\sum_v x_v \sum_{\{u,w\}} x_u x_w \omega_{vu}\omega_{vw}$. Since $\omega_{vu}\omega_{vw} = -\omega_{uv}\omega_{vw}$, the cross terms cancel identically upon addition, and $(X - x_u - x_v) + (x_u + x_v) = X$, proving (2.3).

(2) Polarizing (2.3) on $\omega_1 = S_A$ and $\omega_2 = S_{T \setminus A} = S_T - S_A$ (which have disjoint supports, so $\omega_1 \circ \omega_2 = 0$) gives
$$\sum_{\{u,v,w\}} x_u x_v x_w \, (d S_A)(\Delta) \big((d S_T)(\Delta) - (d S_A)(\Delta)\big) + \sum_{v \in V} x_v (S_A x)_v \big((S_T - S_A)x\big)_v = 0.$$
Evaluate $a_\Delta(\tau_\Delta - a_\Delta)$ on every triangle $\Delta = \{u,v,w\}$ oriented canonically by $T$:
- On a cyclic 3-cycle of $T$, $\tau_\Delta = +3$ and $a_\Delta \in \{0, 1\}$ (since $A$ marks $\le 1$ arc by `QFree(4)`), giving $0$ on $\mathrm{C}_0$ and $+2$ on $\mathrm{C}_1$.
- On a transitive $T$-triangle $u \xrightarrow{T} v \xrightarrow{T} w, u \xrightarrow{T} w$, $\tau_\Delta = +1$ and $a_\Delta = \mathbf{1}_A(uv) + \mathbf{1}_A(vw) - \mathbf{1}_A(uw) \in \{-1, 0, 1, 2\}$. For **six of the eight** binary patterns, $a_\Delta \in \{0, 1\}$ so $a_\Delta(1 - a_\Delta) = 0$ identically! The only nonzero patterns are $(1,1,0) \in \mathrm{T}_{110}$ ($a_\Delta = 2$, product $-2$) and $(0,0,1) \in \mathrm{T}_{001}$ ($a_\Delta = -1$, product $-2$).

This proves (2.4). When $S_A x = 0$, the divergence term vanishes; note $\#_x(\mathrm{T}_{110}) = P_{N_2, x}(D)$ since every strict 2-path $u \to v \to w$ has $(u,w) \in N_2 \subseteq T$. Finally, $(d S_{T'})(\Delta) = \tau_\Delta - 2 a_\Delta$ equals $\pm 3$ precisely on $\mathrm{C}_0 \sqcup \mathrm{T}_{110} \sqcup \mathrm{T}_{001}$, so $c_{3,x}(T') - c_{3,x}(T) = \#_x(\mathrm{T}_{110}) + \#_x(\mathrm{T}_{001}) - \#_x(\mathrm{C}_1) = 0$. $\square$

---

### Theorem 7 (`[PROVED]` — Exact $B_4 / B_{H_2}$ Resolvent Bridge, Nearly-Regular Perturbation Identity, & Sym/Skew $\Pi_4$ Split)

Let $D = (V, A)$ be any `QFree(4)` oriented digraph, $B_4 := I + 4A$, $K_4 := B_4 - J$, and $B_{H_2} := I + 2 H_2 = J + S_H - G_2$.

1. **(Invertibility of $B_{H_2}$ & Skew Rank Floor)** $\det(B_{H_2}) \equiv 1 \pmod 2$, so $B_{H_2}$ is invertible over $\mathbb{Q}$ and $\mathbb{R}$, and
   $$\operatorname{rk}(S_H) \;\ge\; n - 1 - \operatorname{rk}(G_2) \;\ge\; n - 1 - 2\tau(G_2). \tag{2.6}$$
2. **(Quadratic Hole Law & Exact $B_4 / B_{H_2}$ Resolvent Bridge)** Set $z_R := B_{H_2}^{-1}\mathbf{1}$, $z_L := (B_{H_2}^\top)^{-1}\mathbf{1}$, $\alpha_H := \mathbf{1}^\top z_R = \mathbf{1}^\top z_L$, and $q := B_4^{-1}\mathbf{1}$, $P := \mathbf{1}^\top q$. Then:
   $$\alpha_H(\alpha_H - 1) \;=\; z_R^\top G_2 z_R, \tag{2.7}$$
   $$1 - P \;=\; (1 - \alpha_H) + 2 \, z_L^\top (A - N_2) q. \tag{2.8}$$
   In particular, on every **odd-order zero-hole** `QFree(4)` digraph ($2 \nmid n$, $g(D) = 0$), $\alpha_H = 1$, $z_R = z_L \in \ker(S_H)$ is the unique normalized null vector of $S_H$, and $1 - P = 2 z_R^\top (A - N_2) q$.
3. **(Exact Nearly-Regular Perturbation Law)** On any Eulerian digraph $D$ of order $n$, set $r_v := 1 + 4 d_v - n$ (so when $n = 4d_0 + 1$, $r_v = 4\varepsilon_v = 4(d_v - d_0)$ and $\mathbf{1}^\top r = E(D)$). Then:
   $$q = \frac{1}{n}\mathbf{1} - \frac{1}{n} B_4^{-1} r, \qquad 1 - \mathbf{1}^\top B_4^{-1}\mathbf{1} \;=\; \frac{E(D)}{n^2} - \frac{1}{n^2}\, r^\top B_4^{-1} r. \tag{2.9}$$
4. **(Exact Symmetric/Skew $\Pi_4$ Coupling-Cone Split)** Whenever $K_4 \Pi_4 = \delta I$ (e.g. $P \ne 1$, $\delta = (1-P)/P$, $\Pi_4 = \delta K_4^{-1} = \delta B_4^{-1} + \frac{1}{P} q x^\top$):
   $$\Pi_4^\top (R_A - R_N - G_2) \Pi_4 \;=\; \frac{\delta}{2}(\Pi_4 + \Pi_4^\top), \qquad \Pi_4^\top S_A \Pi_4 \;=\; -\frac{\delta}{4}(\Pi_4 - \Pi_4^\top). \tag{2.10}$$

**Proof.**
(1) Modulo $2$, $B_{H_2} = I + 2H_2 \equiv I$, so $\det(B_{H_2}) \equiv 1 \pmod 2$ is nonzero (`det_one_add_m_smul_int_mod_m` at $m=2$). Since $J + S_H - G_2$ has rank $n$ and $\operatorname{rk}(J) = 1$, subadditivity of rank yields $\operatorname{rk}(S_H) \ge n - 1 - \operatorname{rk}(G_2)$. If $C$ is a vertex cover of $G_2$ of size $\tau$, then $G_2$ is supported on the rows $C$ and columns $C$, so $\operatorname{rk}(G_2) \le 2\tau$.

(2) From $(J + S_H - G_2) z_R = \mathbf{1}$, multiplying on the left by $z_R^\top$ gives $(\mathbf{1}^\top z_R)^2 + z_R^\top S_H z_R - z_R^\top G_2 z_R = \mathbf{1}^\top z_R$. Since $S_H$ is skew-symmetric, $z_R^\top S_H z_R = 0$, proving (2.7). Since $B_4 - B_{H_2} = 4A - 2(A + N_2) = 2(A - N_2)$, the resolvent identity $B_{H_2}^{-1} - B_4^{-1} = 2 B_{H_2}^{-1}(A - N_2) B_4^{-1}$ evaluated between $\mathbf{1}^\top$ and $\mathbf{1}$ gives $\alpha_H - P = 2 z_L^\top (A - N_2) q$, which is (2.8). When $G_2 = 0$, (2.7) forces $\alpha_H \in \{0, 1\}$. If $n$ is odd, $\operatorname{rk}(S_H) \le n - 1$ (skew-symmetric matrices have even rank), while $\operatorname{rk}(J + S_H) = n$, forcing $\dim\ker(S_H) = 1$ and $\mathbf{1} \notin \operatorname{im}(S_H)$. Since $S_H z_R = (1 - \alpha_H)\mathbf{1}$, we must have $1 - \alpha_H = 0$, so $\alpha_H = 1$, $S_H z_R = 0$, and $z_R^\top(J + S_H) = \mathbf{1}^\top \implies z_L = z_R$.

(3) Since $D$ is Eulerian, $B_4 \mathbf{1} = n \mathbf{1} + r$ and $\mathbf{1}^\top B_4 = n \mathbf{1}^\top + r^\top$. Multiplying $B_4 \mathbf{1} = n \mathbf{1} + r$ on the left by $B_4^{-1}$ gives $n q = \mathbf{1} - B_4^{-1} r$; symmetrically $n x = \mathbf{1} - (B_4^\top)^{-1} r$. Summing entries of $n q$ gives $n P = n - \mathbf{1}^\top B_4^{-1} r = n - x^\top r$. Substituting $n x^\top = \mathbf{1}^\top - r^\top B_4^{-1}$ gives $n^2(1 - P) = \mathbf{1}^\top r - r^\top B_4^{-1} r = E(D) - r^\top B_4^{-1} r$, proving (2.9).

(4) Using $J - I = R_A + R_N + G_2$, we have $K_4 = (I + 2 R_A - J) + 2 S_A = (R_A - R_N - G_2) + 2 S_A$, so $\frac{1}{2}(K_4 + K_4^\top) = R_A - R_N - G_2$ and $\frac{1}{4}(K_4 - K_4^\top) = S_A$. Left-multiplying by $\Pi_4^\top$ and right-multiplying by $\Pi_4$, using $K_4 \Pi_4 = \delta I$ and $\Pi_4^\top K_4^\top = \delta I$, gives both halves of (2.10). $\square$

---

## 3. `[PROVED]` Universal `QFree(4)` Gap-Connectivity and $\Omega(n)$ $N_2$-Vertex-Connectivity / $\mathrm{SatD}_{N_2} = 1$ Rigidity

In Gen 2 (`GapComplex.lean` L4900–4963), proving gap-connectivity (`SatD = 1`) on `QFree(3)` required saturation, primeness, no in-domination, and TT-free weighted `CH(3)`. On `QFree(4)`, $C_4$-exclusion makes gap-connectivity **completely unconditional** on strongly connected digraphs, and on Astra B's reduced class upgrades it to **linear $\Omega(n)$ vertex-connectivity of the $N_2$-graph** and exact 1-dimensional diagonal-commutator rigidity!

### Theorem 8 (`[PROVED]` — Universal `QFree(4)` Gap-Connectivity & $\Omega(n)$ $N_2$-Rigidity)

1. **(Universal `QFree(4)` Gap-Connectivity)** Let $D = (V, A)$ be **any** strongly connected `QFree(4)` oriented digraph on $n \ge 2$ vertices (no primeness, saturation, or Eulerian balance assumed). Then the undirected gap graph $G = N_2 \cup N_2^\top \cup G_2$ is **connected**.
2. **(Sharp 4-Line `QFree(4)` Minimum-Degree Lemma)** Every `QFree(4)` oriented digraph $H$ on $k \ge 2$ vertices satisfies
   $$\delta^+(H) \;:=\; \min_{v \in V(H)} d_H^+(v) \;\le\; \frac{k - 2}{3} \qquad (\text{sharp on } C_5:\ 1 = (5-2)/3). \tag{3.1}$$
3. **($\Omega(n)$ Strong & $N_2$-Vertex-Connectivity + $\mathrm{SatD}_{N_2} = 1$)** Let $D$ be any `QFree(4)` digraph on $n \ge 5$ vertices with $\delta_0 := \min_v \min(d_v^+, d_v^-)$, $d_{\max} := \max_v \max(d_v^+, d_v^-)$, $g(D)$ holes, and hole vertex-cover number $\tau(G_2) \le c$. Set $K_0 := \lceil (6\delta_0 - n + 4)/5 \rceil$. Then:
   - If $K_0 \ge 1$, the directed strong vertex-connectivity of $D$ satisfies $\kappa_{\mathrm{strong}}(D) \ge K_0$.
   - If $K_0 > c$ and $n - K_0 \ge 2 d_{\max} + g(D)$, then the undirected $N_2$-graph $N_2(D) \cup N_2(D)^\top$ has vertex-connectivity
     $$\kappa_{\mathrm{vert}}\big(N_2(D) \cup N_2(D)^\top\big) \;\ge\; K_0 - c. \tag{3.2}$$
   - In particular, on **Astra B's reduced class $\mathcal{P}_4(c)$**, for every $n > 48 \log_2 n + 10c + 5$, both $D$ and $N_2(D) \cup N_2(D)^\top$ are **$\Omega(n)$-vertex-connected** ($\kappa_{\mathrm{vert}}(N_2) \ge \frac{n + 5}{10} - \frac{24}{5}\log_2 n - c$), and for generic $V \in \mathbb{F}^A$ (every entry of $\pi_{N_2}(V^2)$ nonzero on $N_2$), the Gen 2 diagonal-commutator operator (`J_UU_plus_commutator_eq_neg_SatD`) has **exact 1-dimensional kernel**:
     $$\mathrm{SatD}_{N_2}(D) \;:=\; \dim\ker\Big(E \mapsto \pi_{N_2}(V[E, V] + [E, V]V)\Big) \;=\; 1 \quad (\text{kernel } = \operatorname{span}(I)). \tag{3.3}$$

**Proof.**
(1) Suppose for contradiction that $V = V_1 \sqcup V_2$ ($V_1, V_2 \ne \emptyset$) has $G(V_1, V_2) = \emptyset$, so every $(u, v) \in V_1 \times V_2$ satisfies $u \to v$ or $v \to u$.
- *Total preorder on $V_1$:* For any $x, y \in V_1$, if neither $O_x \cap V_2 \subseteq O_y \cap V_2$ nor $O_y \cap V_2 \subseteq O_x \cap V_2$, then there exist $v \in (O_x \cap V_2) \setminus O_y$ and $w \in (O_y \cap V_2) \setminus O_x$. Since $G(V_1, V_2) = \emptyset$, $v \to y$ and $w \to x$, creating a directed 4-cycle $x \to v \to y \to w \to x$, contradicting `QFree(4)`.
- *Arc monotonicity in $V_1$:* If $u, u' \in V_1$ and $u \to u'$, then $O_{u'} \cap V_2 \subseteq O_u \cap V_2$; otherwise some $v \in (O_{u'} \cap V_2) \setminus O_u$ satisfies $v \to u$, creating a 3-cycle $u \to u' \to v \to u$.
- *Sink contradiction:* Since $\{O_x \cap V_2 : x \in V_1\}$ is finite and totally ordered by inclusion, let $M$ be its minimum element and $A_{\min} := \{x \in V_1 : O_x \cap V_2 = M\} \ne \emptyset$.
  - If $M = \emptyset$, any $x \in A_{\min}$ has no arcs to $V_2$, and any $x' \in V_1$ with $x \to x'$ has $O_{x'} \cap V_2 \subseteq M = \emptyset$, so $x' \in A_{\min}$. Thus $A_{\min} \subsetneq V$ is a nonempty sink set, contradicting strong connectivity.
  - If $M \ne \emptyset$, take any $v \in M$ and any $z \in V$ with $v \to z$. We cannot have $z \in V_1$, since $M \subseteq O_z \cap V_2$ gives $z \to v$. We cannot have $z \in V_2 \setminus M$: choosing $x \in A_{\min}$ gives $x \to v$ and $z \to x$ (as $z \notin M = O_x \cap V_2$ and $G(V_1,V_2) = \emptyset$), forming a 3-cycle $x \to v \to z \to x$. Thus $z \in M$, so $M \subsetneq V$ is a nonempty sink set, contradicting strong connectivity.

(2) If $\delta := \delta^+(H) = 0$, $3\delta = 0 \le k - 2$ holds. If $\delta \ge 1$, since $H$ is `QFree(4)`, $|H_2(H)| \le \binom{k}{2}$, so some $v \in V(H)$ has $|H_2^+(v)| \le (k-1)/2$. Let $S = O_H(v)$ ($|S| \ge \delta \ge 1$). Since $H[S]$ is oriented, $|A(H[S])| \le \binom{|S|}{2}$, so some $u \in S$ has $|O_H(u) \cap S| \le (|S|-1)/2$. By $C_3$-freeness, $O_H(u) \setminus S \subseteq N_2^+(v)$, whence
$$\frac{k-1}{2} \;\ge\; |S| + |N_2^+(v)| \;\ge\; |S| + \delta - \frac{|S|-1}{2} \;=\; \delta + \frac{|S|+1}{2} \;\ge\; \frac{3\delta + 1}{2},$$
giving $3\delta \le k - 2$.

(3) Take any $S' \subset V$ with $s' := |S'| \le K_0 - 1$, so $5 s' \le 6\delta_0 - n + 3 < 6\delta_0 - n + 4$. By Part (2) on $D$, $\delta_0 \le (n - 2)/3$, hence $\delta_0 - s' \ge (n - \delta_0 - 3)/5 \ge (2n - 7)/15 > 0$, so $\delta_0 - s' \ge 1$ (as $n \ge 5$) and $n' := n - s' \ge 2$. Let $D' := D[V \setminus S']$; every vertex of $D'$ has in- and out-degree at least $\delta_0 - s' \ge 1$. If $D'$ were not strongly connected, there would exist a partition $V \setminus S' = X \sqcup Y$ ($X, Y \ne \emptyset$) with no arcs $Y \to X$. The smaller side $Z \in \{X, Y\}$ has $k := |Z| \le n'/2$. We cannot have $k = 1$ (since $\delta_0 - s' \ge 1$). For $k \ge 2$, applying Part (2) to $D'[Y]$ (or $(D'[X])^{\mathrm{rev}}$) yields $\delta_0 - s' \le (k - 2)/3 \le (n' - 4)/6 = (n - s' - 4)/6$, i.e. $5 s' \ge 6\delta_0 - n + 4$, contradiction! Thus $D[V \setminus S']$ is strongly connected, proving $\kappa_{\mathrm{strong}}(D) \ge K_0$.

Now let $C$ be a hole vertex cover of $G_2$ with $|C| \le c$, and take any $S \subset V$ with $|S| \le K_0 - c - 1$. Put $S' := S \cup C$; then $|S'| \le K_0 - 1$, so $D' := D[V \setminus S']$ is strongly connected and `QFree(4)`. By Part (1), $G(D')$ is connected. Since $C \subseteq S'$, no pair inside $V \setminus S'$ lies in $G_2(D)$, so $G(D') = (N_2(D) \cup N_2(D)^\top)[V \setminus S']$ is connected. Finally, every $w \in C \setminus S$ has at most $2 d_{\max}$ incident arcs and at most $g(D)$ incident holes in $D$, so its number of neighbors in $V \setminus S'$ within $N_2(D) \cup N_2(D)^\top$ is at least $(n - |S'|) - 2 d_{\max} - g(D) \ge (n - K_0 + 1) - 2 d_{\max} - g(D) \ge 1$. Hence $(N_2(D) \cup N_2(D)^\top)[V \setminus S]$ is connected, proving (3.2).

On $\mathcal{P}_4(c)$, $\delta_0 \ge (n-1)/4 - 4\log_2 n$, $d_{\max} \le (n-1)/4 + 4\log_2 n$, $g(D) \le \log_2 n$, and $K_0 \ge \lceil (n+5)/10 - (24/5)\log_2 n \rceil$; for $n > 48\log_2 n + 10c + 5$, both $K_0 > c$ and $n - K_0 \ge 2 d_{\max} + g(D)$ hold (noting $\delta_0 \le (n-1)/4 + 4\log_2 n$ gives $n - K_0 - 2 d_{\max} - g(D) \ge (2n+1)/5 - (69/5)\log_2 n > 0$). Finally, by `J_UU_plus_commutator_eq_neg_SatD` (`GapComplex.lean` L5480), for any diagonal matrix $E = \operatorname{diag}(e_1, \dots, e_n)$, $\pi_{N_2}(V[E, V] + [E, V]V) = \pi_{N_2}([E, V^2])$, whose $(i,j)$ entry on $N_2$ is $(e_i - e_j)(V^2)_{i,j}$. Since $(V^2)_{i,j} \ne 0$ for all $(i,j) \in N_2$ generically and $N_2 \cup N_2^\top$ is connected, $e_i = e_j$ for all $(i,j) \in N_2$ forces $e_1 = \dots = e_n$, proving (3.3). $\square$

---

## 4. `[CONJECTURE]` Surviving Unbroken Cohomological Laws

Two exact cohomological conjectures survive every test (`0` counterexamples across all `42` tested Eulerian `QFree(4)` graphs, including `D_{2,1}`, `D_{3,1}`, `Reg6Class(4,5)`, `J(5,1)[J(5,1)]`, `RepairLift(C6)` [105v], and all 16 prime/non-prime $F_t$ lifts):

- **Conjecture 1 (`[CONJECTURE]` — Sub-$(\log n)^2$ Cohomological Deficit on $\mathcal{P}_4(c)$ $\iff$ Weighted-Eulerian `CH(4)`).**
  For every fixed $c \ge 0$, every $D \in \mathcal{P}_4(c)$ admits $(U, V) \in \mathbb{F}^{N_2} \times \mathbb{F}^A$ (e.g. generic over $\mathbb{Q}$) such that
  $$\Big(\dim\ker K_1(\mathcal{C}_{21}^\bullet) + \dim\ker K_2(\mathcal{C}_{21}^\bullet) - \dim H^1(\mathcal{C}_{21}^\bullet)\Big)_+ \;=\; o\big((\log_2 n)^2\big)$$
  (or equivalently the same with $\mathcal{M}_4^\bullet$ minus $2|N_2^{\mathrm{acyc}}|$). By Theorem 2 (Eq. 1.6–1.7) and Astra B Theorem 1, Conjecture 1 is **100% equivalent to Full All-$n$ Weighted-Eulerian `CH(4)`**.

- **Conjecture 2 (`[CONJECTURE]` — Cohomological `3A-C1c` Vanishing).**
  For every Eulerian `QFree(4)` digraph $D$ and generic $B \in \mathbb{F}^A$ (and in fact for every $D \in \mathcal{P}_4(c)$), the 0th cohomology of $\mathcal{C}_{12}^\bullet(B, B)$ vanishes:
  $$H^0(\mathcal{C}_{12}^\bullet(B, B)) \;=\; \{Z \in \mathbb{F}^A : B Z \in \mathbb{F}^A \text{ and } Z B \in \mathbb{F}^A\} \;=\; \{0\}.$$
  By Theorem 3(4), this property is preserved under Astra B's prime lift $F_t$; by Theorem 4, it holds unconditionally whenever every $D[O_i]$ is acyclic and $D$ is out-regular.

---

## 5. Verification Summary (`verify_ext1.py`)

Executed deterministically from repository root via `python -B -W error research/dag_ch/datg_ext1_cohom_prime_ch4/verify_ext1.py` (Python stdlib only: `int`, `Fraction`, exact sparse Gaussian elimination over $\mathbb{F}_2$, $\mathbb{F}_{1000003}$, and $\mathbb{Q}$). **Exit code `0`, `0` warnings, runtime ~24s.**

| Suite | Exact Verification Count | Result |
|---|---|---|
| **Theorem 1** (All-$q$ Girth-Partition Complex, $q=3..6$) | `109` 4-partition `FourCycleDiagIncl` checks (`H` & `D`), `23` exact complexes (`d_1∘d_0 = 0` + 4-term filtration) | **PASS** |
| **Theorem 2** (Exact `E(D)` & `3A-C1c = H^0(C_{12}^•)`) | `12` extra Eulerian `QFree(4)` graphs (`J5[J5]`, `D_{2,1}`, `D_{3,1}`, `Reg6Class(4,5)`, `DelJ`, `RepairLift(C6)` [105v], random 5-cycle graphs) + `23` $U$/$F_t$ graphs + `7` out-reg closures (`0` `3A-C1c` defects across all `42` graphs) | **PASS** |
| **Theorem 3** ($F_t$ Direct-Sum Splitting & `GF(2)` Acyclicity) | `8` deterministic all-ones `J(b,a)` checks over `GF(2)` and `GF(1000003)`; `16` $F_t(U)$ lifts (incl. isolated-vertex padded $U$ and relabeled `AltC6(1,2)` confirming `C21` drop `3→0` vs `3→1` while `M4` stays invariant at `12` with `ΔH^1 = +10t`, `Δ|N_2^{acyc}| = +5t`, and $t$-invariant $H_2$) | **PASS** |
| **Theorem 4** (Acyclic-Nbhd & `FAS`-Deficit Hall Bound) | `7` out-regular acyclic-$O_i$ closures (incl. non-Eulerian `2`- and `3`-out-regular `QFree(4)` graphs); `555` vertex `FAS`-deficit Hall inequalities | **PASS** |
| **Theorems 5 & 6** (Bochner Trace & Weighted Hodge) | `14` graphs, `817` per-arc $N_2$-triangle identities, exact global Bochner trace $\operatorname{tr}(\Delta_0)$, exact weighted simplicial Hodge over $\mathbb{Q}$, 3-term triangle balance, and dual-tournament $T'$ reversal | **PASS** |
| **Theorem 7** ($B_4 / B_{H_2}$ Resolvent & Sym/Skew $\Pi_4$) | `14` exact $\mathbb{Q}$ inverses verifying $\alpha_H(\alpha_H-1) = z_R^\top G_2 z_R$, resolvent bridge, nearly-regular perturbation law, and $\operatorname{rk}(S_H) \ge n-1-\operatorname{rk}(G_2)$; `11` exact $\mathbb{Q}$ symmetric/skew $\Pi_4$ congruence splits | **PASS** |
| **Theorem 8** (Gap/$N_2$ Connectivity & $\mathrm{SatD}_{N_2}=1$) | `150` maximal strongly connected (non-Eulerian, non-prime) `QFree(4)` gap-connectivity & sharp $\delta^+ \le (k-2)/3$ checks; `6` linear vertex-connectivity + exact 1D $\mathrm{SatD}_{N_2}$ commutator checks | **PASS** |

---

## 6. Lean Formalization Plan & Next Research Steps

1. **Direct Lean Formalization (Zero New Dependencies Needed):**
   - **Theorem 1** drops straight into [`AllQTower.lean`](../../../LeanCH/DATG/AllQTower.lean) right after `distStratum_fourCycleDiagIncl` (~40 lines using `hasWalk_trans` and `distStratum_eq_true_of_no_short_walk`).
   - **Theorem 2(1)** generalizes `pure_coupled_H1_filtration` in [`GapComplex.lean`](../../../LeanCH/DATG/GapComplex.lean#L5007) to arbitrary `FourCycleDiagIncl` using the existing `relTrace_rightMap` / `relTrace_leftMap` lemmas in `AllQTower.lean`.
   - **Theorems 4, 5, 6, 7, 8** are elementary finite-set / matrix-algebra proofs (`Finset.card`, `Matrix.trace`, `det_one_add_m_smul_int_mod_m`, and `J_UU_plus_commutator_eq_neg_SatD`).
2. **Primary Theoretical Attack Fronts Opened by This Extension:**
   - **Coupling Theorem 2's $\mathcal{C}_{21}^\bullet$ with Theorem 7's $B_{H_2}$ Tournament Kernel $z_R$:** On odd-order zero-hole graphs (and $O(\log n)$-hole perturbations in $\mathcal{P}_4(c)$), $z_R = (I + 2H_2)^{-1}\mathbf{1}$ satisfies $S_H z_R = 0$ and $1 - P = 2 z_R^\top(A - N_2)q$. Investigating the exact spectral gap of $B_4$ on $\mathbf{1}^\perp$ relative to the tournament skew matrix $S_H$ (and bounding $\varepsilon^\top B_4^{-1} \varepsilon$ in Eq. 2.9 when $E(D) > 0$) directly targets Conjecture 1.
   - **Bounding $\ker K_1(\mathcal{C}_{21}^\bullet) - \dim H^1(\mathcal{C}_{21}^\bullet)$ via the 4-Term Filtration (Eq. 1.3–1.5):** Because Theorem 3 proves $\ker K_i(\mathcal{M}_4^\bullet)$ is preserved under $F_t$ while $\dim H^1$ grows linearly, any closure through $\mathcal{C}_{21}^\bullet$ or $\mathcal{M}_4^\bullet$ must bound the *difference* $\ker K_1 + \ker K_2 - \dim H^1$ (equivalently controlling $h_{\mathrm{coup}} - h_{\mathrm{int}}$ in Eq. 1.5), not $\ker K_1$ in isolation.
   - **Closing Conjecture 2 (`H^0(C_{12}^•) = 0`) on $\mathcal{P}_4(c)$:** Theorem 8 gives $\kappa_{\mathrm{vert}}(N_2) = \Omega(n)$ and $\mathrm{SatD}_{N_2} = 1$ on $\mathcal{P}_4(c)$; combining this linear $N_2$-rigidity with the block-commutator structure of $BZ, ZB \in \mathbb{F}^A$ is a clean direct attack on `3A-C1c` for arbitrary transitive-triangle density.
