# Round 10 Global DATG Report: Weighted Simplicial Bochner–Weitzenböck Decomposition of `VSG`, Direct 992-Vertex Flat-Harmonic Falsification of Pure `VSG` / `VSG-CX` (Barrier 13) & 1-Line `DualRowTri` Repair, and $k$-Connected / Atom-Transfer Closure of Strike 2

**Status Ledger:**
- **Theorem 45** (Exact Weighted Simplicial Bochner–Weitzenböck Decomposition of `VSG`: $A_{\text{VSG}}(G, x) = D_{\text{tot}}(W) - \Delta_1^{\text{down}}(W) - \Delta_1^{\text{up}}(W)$, valid for arbitrary fractional irregular weighted graphs, plus 1-line $\beta_1 = 0$ Hodge-gap closure on `Petersen`, $K_4 \square K_4$, $K_5 \square K_5$): **`PROVED`** (`max err = 1.60e-16`!)
- **Barrier 13** (Direct Brute-Force $992 \times 992 \times 3$ Falsification of BOTH `VSG` and `VSG-CX` on Doubly-Regular Supercritical $A_3$, $n = 992, g = 0.333202 < \tfrac{1}{3}, a = 0.333399 > \tfrac{1}{3}$, via an exact flat unit-norm harmonic 1-cochain $V^{(0)} \in \mathcal{H}^1(\Sigma(W(K_4 \square K_3)); \mathbb{R}^2)$ with $\beta_1 = 2$, AND 1-line topological repair via the `DualRowTri` 2-coboundary floor $\|(\delta_1 u)_{ijk}\| \ge 1$): **`BARRIER (PROVED)`** (`VSG = VSG-CX = -7.72818552e-8 < 0`; repaired $D_3 \ge +2.2045e-7 > 0$!)
- **Theorem 46** (Non-Transitive Generalization of Theorem 42: (46A) 3-line proof of pointwise Seymour SNC, sharp Zero-Triangle Edge Packing, and unrestricted `CH(3)` for ALL $k$-vertex-connected oriented graphs with $\delta^+(D) \ge k$, regular or non-regular; (46B) Exact Atom Transfer Inequality $|N^{++}_D(u)| - k \ge |N^{++}_{D[K]}(u)| - d^+_K(u)$; (46C) Exact Alternating-Block Quadratic Global Excess $(k - b)^2 = \tfrac{(k-1)^2}{4} > 0$): **`PROVED`** (SymPy + exhaustive $\kappa$ & `(SNC-LC)` verification!)
- **Hodge-Repaired `DualRowTri` / `VSG + LinkTri`** (`Q_VSG` coupled with the simplicial 2-coboundary floor $\|(\delta_1 u)_{ijk}\| \ge 1$ or `LinkTri` $M^{(z)}_{123} \ge 0$): **`CONJECTURED-PROMISING`** (kills Barrier 13 in 1 line, keeps all global skew-symmetry gains of `VSG`!)
- **Doubly-Regular `(SNC-LC)` & Average Seymour SNC** (arbitrary $\kappa(D) \le k - 1$ non-vertex-transitive $k$-regular digraphs): **`CONJECTURED-PROMISING / OPEN`** (`0` violations across all alternating-block $\kappa = (k+1)/2 < k$ extreme tests!)

All identities, Hodge spectra, brute-force $992 \times 992 \times 3$ rank-3 matrix evaluations, SymPy proofs, and connectivity checks are verified standalone (`EXIT=0`, zero warnings) in [`neon_hodge_datg_round10_lab.py`](neon_hodge_datg_round10_lab.py).

---

## Section 1 — Theorem 45 (`PROVED`): Exact Weighted Simplicial Bochner–Weitzenböck Decomposition of `VSG`

Let $(x, G)$ be **any** finite weighted gap graph ($x \in \Delta_n$, $0 \le G = G^T \le J$, $G_{ii} = 0$, $W := J - G$ with $W_{\text{off}}$ having zero diagonal), and let $u_{ij} = -u_{ji} \in \mathbb{R}^r$ ($u_{ii} = 0$, $\|u_{ij}\| \le 1$) be **any** skew-symmetric vector 1-cochain with $V_{ij} := W_{ij} u_{ij}$ ($\|V_{ij}\| \le W_{ij}$).

### Theorem 45 (Weighted Simplicial Bochner–Weitzenböck Identity for `VSG` — `PROVED`)
The quadratic objective of `VSG` satisfies the **exact** identity (for arbitrary fractional $W$, arbitrary irregular $x$, and arbitrary rank $r$, with zero remainder):
$$\mathbf{Q_{\text{VSG}}(V) \;:=\; -\sum_{k,i,j} x_k x_i x_j G_{ij}\langle V_{ki}, V_{kj}\rangle \;=\; \sum_{k, i} x_k x_i^2 W_{ki}^2 \|u_{ki}\|^2 \;+\; \frac{1}{2}\sum_{\substack{i,j,k \\ \text{distinct}}} x_i x_j x_k W_{ij} W_{jk} W_{ki}\|u_{ij}\|^2 \;-\; \big\|\delta_0^* V\big\|_x^2 \;-\; \frac{1}{6}\big\|\delta_1 u\big\|_W^2,}$$
where:
- $\|\delta_0^* V\|_x^2 := \sum_k x_k \big\|\sum_i x_i V_{ki}\big\|^2 \ge 0$ is the weighted **Hodge down-Laplacian** (Star-SOS) energy,
- $\frac{1}{6}\|\delta_1 u\|_W^2 := \frac{1}{6}\sum_{\text{distinct } i,j,k} x_i x_j x_k W_{ij} W_{jk} W_{ki}\|u_{ij} + u_{jk} + u_{ki}\|^2 \ge 0$ is the weighted **Hodge up-Laplacian** (Curl-SOS) energy.

In matrix form on the $m$ active edges $e = \{i, j\}$ ($i < j, W_{ij} > 0$) with $y_e := u_{ij}$:
$$\mathbf{A_{\text{VSG}}(G, x) \;=\; D_{\text{tot}}(W) \;-\; \Delta_1^{\text{down}}(W) \;-\; \Delta_1^{\text{up}}(W) \;=\; D_{\text{tot}}(W) \;-\; \mathcal{L}_1^{\text{Hodge}}(\Sigma(W)).}$$

### 3-Line Proof
1. Expand $\|\delta_0^* V\|_x^2 = \sum_{k,i,j} x_k x_i x_j \langle V_{ki}, V_{kj}\rangle$ using $1 = \mathbf{1}_{i=j} + \mathbf{1}_{i \ne j}(W_{ij} + G_{ij})$:
   $$\|\delta_0^* V\|_x^2 \;=\; \sum_{k, i} x_k x_i^2 \|V_{ki}\|^2 \;+\; \sum_{\substack{k,i,j \\ \text{distinct}}} x_k x_i x_j W_{ij}\langle V_{ki}, V_{kj}\rangle \;+\; \sum_{k,i,j} x_k x_i x_j G_{ij}\langle V_{ki}, V_{kj}\rangle.$$
2. Expand $\|u_{ij} + u_{jk} + u_{ki}\|^2 = \|u_{ij}\|^2 + \|u_{jk}\|^2 + \|u_{ki}\|^2 - 2(\langle u_{ji}, u_{jk}\rangle + \langle u_{kj}, u_{ki}\rangle + \langle u_{ik}, u_{ij}\rangle)$ using skew-symmetry $u_{ab} = -u_{ba}$, weight by $x_i x_j x_k W_{ij} W_{jk} W_{ki}$, and sum over distinct $(i, j, k)$:
   $$\frac{1}{6}\|\delta_1 u\|_W^2 \;=\; \frac{1}{2}\sum_{\text{distinct}} x_i x_j x_k W_{ij} W_{jk} W_{ki}\|u_{ij}\|^2 \;-\; \sum_{\text{distinct}} x_k x_i x_j W_{ij}\langle V_{ki}, V_{kj}\rangle.$$
3. Add (1) and (2) and solve for $Q_{\text{VSG}}(V) = -\sum x_k x_i x_j G_{ij}\langle V_{ki}, V_{kj}\rangle$. $\blacksquare$

### Exact Topological Diagnosis via First Betti Number $\beta_1(\Sigma(W)) = \dim\ker\mathcal{L}_1^{\text{Hodge}}$
Evaluating $A_{\text{VSG}} = D_{\text{tot}}(W) - \mathcal{L}_1^{\text{Hodge}}(\Sigma(W))$ across 8 benchmarks (`Section 1` of lab, `max err = 1.60e-16` on 40 random fractional irregular graphs) explains **every** `VSG` behavior topologically:

| Graph | $n$ | $m$ | $\beta_1(\Sigma(W))$ | $\lambda_{\min}(\mathcal{L}_1^{\text{Hodge}})$ | Top-eig $(\text{down}, \text{up})$ | $\text{rhs} - m\lambda_{\max}(A_{\text{VSG}})$ | Topological Mechanism |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `Petersen` | 10 | 30 | **0** | $+2.00\times 10^{-3}$ | $(0, 2.0\text{e-}3)$ | **`+0.030000`** | **1-line $\beta_1 = 0$ Hodge-gap closure** (exact Phase 5 match!) |
| $K_4 \square K_4$ | 16 | 72 | **0** | $+4.88\times 10^{-4}$ | $(0, 4.9\text{e-}4)$ | **`+0.007812`** | **1-line $\beta_1 = 0$ Hodge-gap closure** |
| $K_5 \square K_5$ | 25 | 200 | **0** | $+4.48\times 10^{-4}$ | $(0, 4.5\text{e-}4)$ | **`+0.051200`** | **1-line $\beta_1 = 0$ Hodge-gap closure** (exact Phase 5 match!) |
| `C16 = C4[C4]` | 16 | 80 | **1** | $0$ | $(0, 0)$ | $-0.015625$ | Unique $S^1$ harmonic mode on inter-block $\vec{C}_4$ (non-flat; SDP exact `0`) |
| `18v 6reg K7` | 18 | 99 | **6** | $0$ | $(0, 0)$ | $-0.007888$ | 6 localized harmonic modes (non-flat; non-uniform $d_e$ gives `+0.011831`) |
| $K_3 \square K_3$ | 9 | 18 | **4** | $0$ | $(0, 0)$ | **`-0.041152`** | **Flat** unit-norm harmonic 1-cochain hits full ceiling $D_{\text{tot}}$! |
| **$K_4 \square K_3$** | 12 | 36 | **2** | $0$ | $(0, 0)$ | **`-0.032407`** | **Flat** rank-2 unit-norm harmonic 1-cochain $\implies$ **kills `VSG` on $A_3$!** |

---

## Section 2 — Barrier 13 (`PROVED`): Direct Brute-Force 992-Vertex Falsification of Pure `VSG` & `VSG-CX` (and Exact 1-Line `DualRowTri` Repair!)

### Barrier 13 (`PROVED` — Pure `VSG` and `VSG-CX` Are FALSE Even at Supercritical $a > \tfrac{1}{3}$, $\sigma^2 = 0$, Rank 3!)
Because `VSG` drops the simplicial 2-coboundary floor $\|(\delta_1 u)_{ijk}\| \ge 1$ (`DualRowTri`) and allows $\delta_1 u = 0$, **any** active complex $\Sigma(W)$ supporting a **flat unit-norm harmonic 1-cochain** $V \in \mathcal{H}^1(\Sigma(W); \mathbb{R}^r)$ ($\delta_0^* V = 0$, $\delta_1 u = 0$, $\|u_{ij}\| \equiv 1$) attains the unpenalized Bochner–Weitzenböck ceiling $Q_{\text{VSG}}(V) = \operatorname{tr}(D_{\text{tot}}(W))$ with zero Hodge penalty!

1. **Exact Flat Rank-2 Harmonic 1-Cochain on $K_4 \square K_3$ ($n = 12$):**
   The top eigenspace of $A_{\text{VSG}}(K_4 \square K_3)$ is the 2-dimensional harmonic space $\mathcal{H}^1(\Sigma(W(K_4 \square K_3))) \cong \mathbb{R}^2$ ($\beta_1 = 2$). By edge-transitivity of $W(K_4 \square K_3)$, its row norms are **identically constant** ($\sqrt{2/36} = 1/\sqrt{18}$ on all 36 edges), normalizing to a rank-2 unit skew 1-cochain $V^{(0)}_{ij} = -V^{(0)}_{ji} \in S^1 \subset \mathbb{R}^2$ with:
   - $\max |V^{(0)} x| = 1.1\times 10^{-16}$ (exact divergence-free!),
   - $\max \|(\delta_1 V^{(0)})_{ijk}\| = 1.54\times 10^{-15}$ (exact curl-free — equilateral $120^\circ$ triangles!),
   - $\min M^{(0)}_{123} = -\tfrac{1}{2}$ (violates `LinkTri`!),
   - $Q_{\text{VSG}}(V^{(0)}) = \tfrac{1}{12} = 0.08333333$ (matching the decoupled bound to `1.39e-17`!), giving `VSG gap` $= -\tfrac{7}{216} = -0.03240741 < 0$ and $C_0^{\text{VSG}} = -\tfrac{5}{576} < 0$.
2. **Direct Brute-Force $992 \times 992 \times 3$ Falsification on Supercritical Doubly-Regular $A_3$:**
   Composing $K_4 \square K_3$ recursively via $\Phi(G_0, G_1) = C_4[G_0, G_1, G_0, G_1]$ with $S_{16}, S_{64}, S_{256}$ (placing scalar cyclic $\vec{C}_4$ + $S_{4^r}$ orientations in coordinate $0$ and the flat harmonic witness $V^{(0)}$ in orthogonal coordinates $\{1, 2\}$) constructs an **explicit rank-3 global skew-symmetric unit vector assignment** $V^{(3)}_{ij} = -V^{(3)}_{ji} \in \mathbb{R}^3$ ($\|V^{(3)}_{ij}\| \le W^{(3)}_{ij}$, $\max |V^{(3)} x| = 2.2\times 10^{-16}$) on the **100% doubly-regular ($\sigma^2 = 6.7\times 10^{-32}$) supercritical** graph $A_3$ ($n = 992$, $g_3 = 0.333202 < \tfrac{1}{3}$, $a_3 = 0.333399 > \tfrac{1}{3}$). Direct matrix evaluation gives:
   - $A_1$ ($n = 56$, $a_1 = 0.329676$): `VSG = VSG-CX = -4.36856760e-4 < 0`;
   - $A_2$ ($n = 240$, $a_2 = 0.333205$): `VSG = VSG-CX = -6.13116426e-6 < 0`;
   - **$A_3$ ($n = 992$, $a_3 = 0.333399 > \tfrac{1}{3}$): `VSG = VSG-CX = -7.72818552e-8 < 0`!**
   *(Thus no Hodge-SOS proof of $\operatorname{diag}(d) \succeq A_{\text{VSG}}(G, x)$ with $\sum d_e \le g(1-2g) - \tfrac{1}{3}Z$ can exist universally without triangle cuts!)*
3. **Exact 1-Line Topological Repair via `DualRowTri` ($\|(\delta_1 u)_{ijk}\| \ge 1$):**
   In Theorem 45, replacing the unpenalized harmonic floor $\tfrac{1}{6}\|\delta_1 u\|_W^2 \ge 0$ by the **single** `DualRowTri` 2-coboundary floor $\|(\delta_1 u)_{ijk}\|^2 \ge 1$ (valid for all scalar orientations since $\delta_1 u \equiv 1 \pmod 2$ can never vanish!) immediately subtracts $\tfrac{1}{6}\operatorname{tr}((W_{\text{off}} X)^3) = \tfrac{1}{72}$ on $K_4 \square K_3$ (zero SDP, zero eigenvalues!), lowering $Q$ from $\tfrac{1}{12}$ to $\tfrac{5}{72}$, jumping $C_0(K_4 \square K_3)$ from $-\tfrac{5}{576}$ to **$+\tfrac{1}{576} > 0$**, and flipping $A_3$ to **$D_3(A_3) \ge +2.2045 \times 10^{-7} > 0$**!
   - **Strategic Takeaway for Strike 1:** Pure `VSG` fails precisely because it violates nonnegativity of $C(V) = 2T_3(V)$ on flat harmonic 1-cochains ($\delta_1 u = 0$). The right global Hodge SDP is **`DualRowTri` / `VSG + LinkTri`** (which keeps Theorem 45's exact Bochner–Weitzenböck coupling while forbidding $\delta_1 u = 0$!).

---

## Section 3 — Theorem 46 (`PROVED`): Strike 2 Non-Transitive Generalization of Theorem 42 ($k$-Connected Oriented Graphs, Atom Transfer, & Alternating-Block Quadratic Excess)

Pushing Strike 2 from Cayley digraphs (Theorem 42) to **arbitrary non-transitive oriented graphs** yields three clean universal results:

### Theorem 46 (Non-Transitive Connectivity & Atom Structure for Seymour SNC and `CH(3)` — `PROVED`)
1. **Theorem 46A (3-Line Universal Proof for ALL $k$-Vertex-Connected Oriented Graphs — Regular OR Non-Regular!):**
   Let $D = (V, E)$ be **any** finite oriented graph (no loops, no digons; zero symmetry and zero regularity assumed!) with minimum out-degree $\delta^+(D) \ge k$ and vertex connectivity $\kappa(D) := \min\{|\partial^+(X)| : \emptyset \ne X \subset V,\; X \cup \partial^+(X) \ne V\} \ge k$. Then for **every single vertex $u \in V$**:
   $$\big|N^{++}(u)\big| \;\ge\; k \qquad\text{AND}\qquad h^-(u) \;\le\; n - 1 - d^+(u) - k \;\le\; n - 1 - 2k.$$
   In particular, **unrestricted (regular AND non-regular) Caccetta–Häggkvist `CH(3)` holds in 3 lines** whenever $\kappa(D) \ge \delta^+(D)$: if $T_3 = 0$, then $d^-(u) = h^-(u)$ for all $u$, so summing over $u$ gives $\sum_u d^+(u) = \sum_u d^-(u) \le \sum_u (n - 1 - d^+(u) - k) \implies 2\sum_u d^+(u) \le n(n - 1 - k) \implies 3k \le n - 1$.
   *(Proof: For any $u \in V$, $S := N^+(u)$ has $u \notin S \cup \partial^+(S)$ since $D$ has no loops or digons, so $S \cup \partial^+(S) \ne V$, hence $|N^{++}(u)| = |\partial^+(S)| \ge \kappa(D) \ge k$. Plugging into the exact partition identity $h^-(u) + |R(u) \setminus N^{++}(u)| = n - 1 - d^+(u) - |N^{++}(u)|$ yields $h^-(u) \le n - 1 - d^+(u) - k$. $\blacksquare$)*
2. **Theorem 46B (Exact Atom Transfer Lemma for Arbitrary $k$-Regular Oriented Graphs with $\kappa(D) \le k - 1$):**
   Let $D$ be **any** $k$-regular oriented graph with $\kappa = \kappa(D) \le k - 1$, and let $K \in \mathcal{F}_D$ be an atom ($|\partial^+(K)| = \kappa$). Then every $u \in K$ has internal out-degree $d^+_K(u) \ge k - \kappa \ge 1$ (forcing $|K| \ge 2(k - \kappa) + 1 \ge 3$), and for every $u \in K$ with $X_u := K \cup (N^+(u) \setminus K) \in \mathcal{F}_D$:
   $$\big|N^{++}_D(u)\big| - k \;\ge\; \big|N^{++}_{D[K]}(u)\big| - d^+_K(u).$$
   *(Proof: Identical to Subcase 2A of Theorem 42: $|N^{++}_D(u) \setminus K| \ge |\partial^+(X_u)| - (\kappa - |S_1|) \ge |S_1| = k - d^+_K(u)$, and $|N^{++}_D(u) \cap K| \ge |N^{++}_{D[K]}(u)|$. $\blacksquare$)*
3. **Theorem 46C (Exact Alternating-Block Quadratic Excess — SymPy-Verified):**
   Even when a non-vertex-transitive $k$-regular oriented graph ($k \ge 5$ odd) saturates $\kappa(D) = b = \tfrac{k+1}{2} \approx \tfrac{k}{2}$ via an alternating cycle $A_0 \to B_0 \to A_1 \to B_1 \to \dots \to A_{m-1} \to B_{m-1} \to A_0$ ($m \ge 2$, $|A_r| = k$ inducing regular tournament $T_k$, $|B_r| = b = \tfrac{k+1}{2}$ empty inside, so EVERY vertex of $B_r$ has $|N^{++}(v)| = b < k$!), the atoms $A_r$ gain $k(k - b)$ while $B_r$ loses only $b(k - b)$, yielding the **exact positive quadratic global excess**:
   $$\sum_{u \in A_r \cup B_r} \big(|N^{++}(u)| - k\big) \;=\; k(k - b) - b(k - b) \;=\; (k - b)^2 \;=\; \frac{(k - 1)^2}{4} \;>\; 0$$
   (and full `(SNC-LC)` holds with `0` violations across $k = 5, 7, 9$, $n = 16, 22, 28$!).

*Lab check (`Section 3`):* Exhaustively verified Theorem 46A across all $2^{11} - 2 = 2,046$ subsets on an irregular $n = 11$ oriented graph ($\delta^+ = 4, \kappa = 4$), and verified Theorem 46B/C + full `(SNC-LC)` on $k = 5, 7, 9$ alternating cycles (`sum(|N^++| - k) = +8, +18, +32 == 2(k-b)^2`, `min(SNC-LC) = 0.00e+00`).

---

## Sharpest Open Global Targets Entering Round 11 (`OPEN`)

1. **Strike 2 Target (Highest Leverage — Closes Doubly-Regular `CH(3)` & `SharpCubicHolds` in One Shot!):**
   - Prove **Average Seymour SNC** ($\tfrac{1}{n}\sum_u |N^{++}(u)| \ge k$) for arbitrary $k$-regular oriented graphs with **low vertex connectivity $\kappa(D) \le k - 1$** (Theorem 46A already closes ALL $\kappa(D) \ge k$, Theorem 42 closes ALL Cayley digraphs, Theorem 46B controls vertices inside atoms $K$, and Theorem 46C shows that low-$\kappa$ alternating atoms generate positive quadratic excess $(k-b)^2 > 0$ — the exact remaining question is closing the global balance between vertices inside atoms $K$ and their external pre-images $\partial^-(K)$!), and lift to full `(SNC-LC)` ($2\mathbb{E}[(1-C)\min(T, P)] \ge T(2a - T)$).
2. **Strike 1 Target (Hodge-Repaired `DualRowTri` / `VSG + LinkTri`):**
   - Pure `VSG` / `VSG-CX` is now cleanly retired by **Barrier 13** ($A_3$, $n = 992, a_3 > \tfrac{1}{3}$). Any Hodge-cochain proof MUST retain the simplicial 2-coboundary floor $\|(\delta_1 u)_{ijk}\| \ge 1$ (`DualRowTri`) or `LinkTri` ($M^{(z)}_{123} \ge 0$) inside Theorem 45's exact Bochner–Weitzenböck identity!
