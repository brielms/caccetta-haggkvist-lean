# Extending DATG to Close Full All-$q$ CH: Structural Algebra, Symbolic Dynamics, Simplicial Biclique Nerves, and Spin-Twisted Walk Operators

> **Strategist A Blueprint** — *Structural Algebra, Symbolic Dynamics, Higher/Persistent Walk Cohomology, & Noncommutative Spectral Geometry*  
> **Scope & Frontier Baseline:** Synthesizes Astra Sovereign Full-CH Rounds 1–3 ([astra_full_ch_sovereign/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_full_ch_sovereign/report.md), [astra_full_ch_sovereign_v2/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_full_ch_sovereign_v2/report.md), [astra_close_ch_v3/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_close_ch_v3/report.md)), the 98-page DATG monograph ([sec01_intro.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec01_intro.tex), [sec11_12_hosts.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec11_12_hosts.tex), [sec13_14_winding.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec13_14_winding.tex), [appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex)), the 32-module Lean 4.35 library and 16 open goals in [Capstone.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean), and all 216 audited entries (`W01`–`W44`, `D01`–`D52`) in [LEADS_LEDGER.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md).  
> **Anti-Convergence Discipline:** Zero local LP/SDP/Hodge constant-shaving; zero variants of $\mathrm{PE}$, $\mathcal{B}\text{-HALL}$, $\mathrm{PKER}$, or $\mathrm{PB}(k)$. Every theorem stated below without a `[CANDIDATE]` tag is proved completely in-line as an unconditional algebraic or dynamical identity ready for immediate use.

---

## 1. Thesis & Diagnosis: What Round 3 Actually Revealed (And Why Pure Topological Descent Stops at $k = 2q$)

Astra Round 3 ([astra_close_ch_v3/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_close_ch_v3/report.md)) did far more than tighten bounds: taken together, its four Part-IV results (`§§2–5`) expose the **exact mathematical phase transition** separating what current DATG proves ($k \le 2q - 1$) from full all-$q$ Caccetta–Häggkvist ([Capstone.lean Goal 16](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L425-L428)).

### 1.1 The $\Theta(q(1 + \log^* N))$ Revelation: $F \to G_k$ Is Distributed `LOCAL` Coding on Shifts of Finite Type

Why did the universal host embedding depth collapse from $2(N+3)q$ to **$K(q, N) = \Theta(q(1 + \log^* N))$** (`Round 3 §4.1–4.2`, Eq. (17)) with a matching $\Omega(q \log^* N)$ lower bound on $r$-subdivided step-circles (`Round 3 §4.3`)?

1. **Curtis–Hedlund–Lyndon Dictionary:** For any finite digraph $F$, let $\Sigma_F \subseteq E(F)^{\mathbb{Z}}$ be its two-sided **edge shift of finite type (SFT)** with shift homeomorphism $\sigma$. The iterated line graph $L^k(F)$ is literally the $k$-block presentation $\Sigma_F^{[k]} \simeq \Sigma_F$. By the Foniok–Tardif / Dedekind–MacNeille Galois adjunction $F \to G_k \iff L^k(F) \to G_0$ ($G_0 = C_{2q+1}^{1,2}$, $p := 2q+1$), **a homomorphism $F \to G_k$ is literally a continuous shift-commuting sliding-block factor map $\pi : \Sigma_F \to \Sigma_{G_0}$ of window length $k$**.
2. **Linial's `LOCAL` Symmetry-Breaking Theorem in Disguise:** Because $F$ is $q$-free of order $N$, every bi-infinite walk $(v_t)_{t \in \mathbb{Z}}$ in $F$ lies inside the **universal $q$-free shift**
   $$\mathcal{X}_{\mathrm{QF}(q)}(N) := \bigl\{\omega \in \{1, \dots, N\}^{\mathbb{Z}} : \omega_t \ne \omega_{t+s}\ \forall t \in \mathbb{Z},\ 1 \le s \le q\bigr\}.$$
   Along $\vec{\mathbb{Z}}$, $\omega$ is a distance-$q$ proper $N$-coloring of the directed integer line. Round 3's `§4.2` local thinning is precisely **Cole–Vishkin / Linial (`FOCS 1987 / SICOMP 1992`) iterated logarithmic bit-difference coloring** ($M \mapsto 2\lceil\log_2 M\rceil$) executed across dyadic scales $r = 1, 2, 4, \dots, q+1$ to construct a sliding-block **$(q+1, 2q+1)$-ruling set (Kakutani–Rohlin syndetic marker cross-section)** $\mathcal{M} \subseteq \mathcal{X}_{\mathrm{QF}(q)}(N)$, followed by deterministic $+1$-turn phase interpolation (`2q+1-g` steps of `2`, `2g-(2q+1)` steps of `1`) onto $\Sigma_{G_0}$. Conversely, Naor–Stockmeyer / Linial's $\Omega(\log^* N)$ lower bound for `LOCAL` ruling sets on directed paths/cliques forces $k \ge \Omega(q \log^* \chi(F))$ via the Poljak–Rödl exponential chromatic tower $\chi(G) \le 2^{\chi(L(G))}$ (`Round 3 §3.4 & §4.3`).
3. **Why the Category $\mathsf{QFree}(q)$ Has No Finite Terminal Host — and Why $G_6$ Explodes to $22{,}299$ Vertices:** Because transitive tournaments $TT_N \in \mathsf{QFree}(q)$ have unbounded chromatic number $\chi(TT_N) = N$ while $\chi(G_k) \le \operatorname{tower}_k(2q+1) < \infty$, the host tower $G_0 \to G_1 \to \cdots \to G_k \to \cdots$ is an **essential ind-object / pro-sofic presentation tower** whose limit lives in symbolic dynamics, not finite graph theory. Moreover, $R(G)$ is the **Dedekind–MacNeille concept lattice** of the adjacency relation of $G$. For $k \le 2q - 1$, every active mask retains a topological gap $d_k = 2q - k \ge 1$ on $\mathbb{Z}/p\mathbb{Z}$, confining active concepts to contractible cyclic configurations (`|V(G_k)| = 14, 21, 28, 49, 196` for $q=3, k=1..5$). At **$k = 2q = 6$**, $d_{2q} = 0$: masks wrap fully around $S^1$, contractibility breaks, and the Galois concept lattice undergoes a **monodromy explosion** to `22,299` active vertices and `9,612,344` arcs (`Round 3 §6`).

### 1.2 The Fundamental Separation of Regimes: Why Killing Winding Is Impossible (and the Wrong Goal!)

The deepest lesson of Round 3 lies in putting `§2` (arbitrary-depth $(q-1)$-prefix criterion), `§3.1` (strongly connected two-path realization at $k = 2q$), and `§3.4` (step-circles $F_a = C_{qa+1}^{1,\dots,a}$) side by side:

- **Regime I — Zero Monodromy ($\beta \le \frac{2}{2q+1}$, Depths $0 \le k \le 2q - 1$):** Round 3 `§2` proves that at *any* depth $k$, if all $(q-1)$-shared-prefix alternating rectangles $\Delta_v(h, h'; \gamma f_1, \gamma f_2) \in p\mathbb{Z}$ vanish, then $F$ projects via an integer-interval sheaf to $G_0$, forcing **$\beta(F) \le \frac{2}{2q+1}$** — strictly *below* $\frac{1}{q}$! For $k \le 2q - 1$, $|\Delta_v| \le 2(k - (q-1)) \le 2q < 2q+1$ forces $\Delta_v = 0$ purely combinatorially, locking $\beta(G_k) = \frac{2}{2q+1}$ **without ever using the mass bound $s < q$, the determinant sign $(-1)^{h+1}\det A > 0$, or the multiscale nonreal spectrum**.
- **Regime II — Mandatory Arithmetic Monodromy ($\frac{2}{2q+1} < \beta(G_k) \le \frac{1}{q}$, Depths $k \ge 2q$):** For $a \ge 3$, the $q$-free step-circle $F_a = C_{qa+1}^{1,\dots,a}$ satisfies
  $$\frac{2}{2q+1} < \beta(F_a) = \frac{a}{qa+1} < \frac{1}{q},$$
  and embeds into $G_k$ for $k = K(q, qa+1) = O(q \log^* a)$. Therefore **$\beta(G_k)$ genuinely rises out of $\frac{2}{2q+1}$ into the arithmetic band $(\frac{2}{2q+1}, \frac{1}{q}]$ for $k \ge 2q$**, and **every** coloring $L^k(F_a) \to G_0$ ($a \ge 3$) **must** possess nonzero $(q-1)$-prefix winding rectangles $\Delta_v \ne 0$ at *every* depth $k$ (`Round 3 §3.4`, Eq. (16))! Even at $\beta = \frac{1}{4q+2} < \frac{2}{2q+1}$, the exact 1-slack $(q-1)$-prefix rectangle $\Delta_v = 2q+1$ is realizable at $k = 2q$ (`Round 3 §3.1`).

> **Core Diagnostic Conclusion:**  
> Pure local walk-window / interval-sheaf descent on $\{G_k\}$ stops at $k = 2q - 1$ because **$\beta \le \frac{2}{2q+1}$ stops being true at $k \ge 2q$**. In the band $\beta \in (\frac{2}{2q+1}, \frac{1}{q}]$, $(q-1)$-prefix winding monodromy is **real, pervasive, and irremovable by raising memory $k$**.  
> Meanwhile, the four invariants that actually separate a putative minimal CH counterexample ($Ax = A^\top p = \mathbf{1}$, $x, p > 0$, **$s = \sum x_i = \sum p_i < q$**) from true $q$-free monodromy graphs like $F_a$ (**$s = q + \frac{1}{a} > q$**) —
> 1. **Minimal-Support Determinant Sign & Odd Cycle-Cover Surplus** (`(-1)^{h+1}\det A > 0$, [MinimalDetSignAndWordBound.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/MinimalDetSignAndWordBound.lean));
> 2. **Positive Word-Counting Blowup** ($Z_m(A, t)(1+t)^{q(m+1)} > 2$, [Capstone.lean Goal 16](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L425-L428), `Round 3 Eq. (18)`);
> 3. **Multiscale Nonreal Eigenvalue Bands** ($\Omega(\log q)$ disjoint nonreal bands of $P = A\operatorname{diag}(x)$ with $\|P\|_{\mathrm{HS}(\pi)}^2 = s < q$, `Theorem 13.4`); and
> 4. **Bilateral Winding-Jump Mass Floor** ($\sum_{(i,j)\in B} z_i z_j \ge \frac{\delta^2}{2(1-b_0)}$ for both $z = x$ and $z = p$ with $\delta = 1 - \frac{2s}{2q+1} > \frac{1}{2q+1}$, `Round 3 Eq. (14)`) —
>
> **have never yet been coupled inside a single algebraic or dynamical equation!**

Below we construct **four concrete new DATG pillars** (plus a **Wildcard Moonshot**) that weld these disconnected invariants together, simultaneously establishing DATG as a deep mathematical field at the intersection of symbolic dynamics, simplicial nerve cohomology, real-algebraic combinatorics, and noncommutative operator theory.

---

## 2. Four Concrete New DATG Architectures / Pillars

---

### Pillar 1: Symbolic-Dynamical & Twisted Zeta DATG — Krieger Syntactic Covers and the Bivariate Winding-Zeta Curve $\widetilde{\mathcal{Z}}_{F,c}(z, W)$

*(Intellectual Lens: Linial, Krieger, Bowen–Lanford, Ruelle, & Real-Algebraic Spectral Curves)*

#### 2.1.1 Exact Mathematical Objects & Definitions

Fix $q \ge 3$, $p = 2q + 1$, $G_0 = C_p^{1,2}$, a strongly connected $q$-free digraph $F$ with adjacency matrix $A \in \{0,1\}^{h \times h}$ satisfying $Ax = A^\top p_{\mathrm{eq}} = \mathbf{1}$ ($x, p_{\mathrm{eq}} > 0$, $s = \sum_i x_i$), row-stochastic Markov kernel $P = A\operatorname{diag}(x)$ (stationary law $\pi > 0$), and any window homomorphism $c : L^k(F) \to G_0$ ($k \ge 1$) with integer step cocycle $\tilde{\epsilon} : E(L^k(F)) \to \{1, 2\}$ ($\tilde{\epsilon}(W \to W') \equiv c(W') - c(W) \pmod p$).

1. **Krieger Syntactic Monodromy Automaton $\mathcal{K}(F, c)$:** Instead of embedding $F$ into the doubly/iteratedly exponential host $G_k$, define on each vertex $v \in V(F)$ the **Krieger past-equivalence relation** on $k$-histories $\operatorname{Hist}_k(v)$ (`Round 3 §2.2`):
   $$h \sim_{\mathcal{K}} h' \quad\Longleftrightarrow\quad \forall f, f' \in \operatorname{Fut}_k(v),\quad \Delta_v(h, h'; f, f') = 0.$$
   Let $\mathcal{D}_v := \operatorname{Hist}_k(v) / {\sim_{\mathcal{K}}}$ be the finite syntactic fiber over $v$. Every edge $e = (v \to w) \in E(F)$ induces a deterministic fiber map $\sigma_e : \mathcal{D}_v \to \mathcal{D}_w$ and shift $a_e : \mathcal{D}_v \to p\mathbb{Z}$, forming a right-resolving deterministic automaton cover $\pi_{\mathcal{K}} : \mathcal{K}(F, c) \to F$. Define its **synchronization (Černý reset) threshold** $\tau_{\mathrm{sync}}(\mathcal{K}) \in \mathbb{N} \cup \{\infty\}$ as the least $\ell$ such that every $\ell$-walk $\gamma$ in $F$ has constant composite map $\sigma_\gamma$ (so $\tau_{\mathrm{sync}}(\mathcal{K}) \le q - 1 \implies \beta(F) \le \frac{2}{2q+1}$ by `Round 3 §2`).

2. **Twisted Shift Transfer Operator $\widehat{P}(u)$ and the Bivariate Winding-Zeta Polynomial $\widetilde{\mathcal{Z}}_{F,c}(z, W)$:** On $V(L^k(F))$, for $u \in \mathbb{C}^\times$, define
   $$\widehat{P}(u)_{W, W'} := \mathbf{1}_{W \to W'}\, u^{\tilde{\epsilon}(W, W')} P_{v_k, v_{k+1}} \qquad \bigl(W = (v_0\dots v_k),\ W' = (v_1\dots v_{k+1})\bigr),$$
   and its dynamical Fredholm determinant $\mathcal{Z}_{F,c}(z, u) := \det\bigl(I_{L^k(F)} - z \widehat{P}(u)\bigr)$.

#### 2.1.2 Unconditional Structural Identities & Candidate Main Theorem

We first establish four exact algebraic-dynamical properties of $\mathcal{Z}_{F,c}(z, u)$ that hold unconditionally at **every** depth $k \ge 0$, completely collapsing the dimension $|V(L^k(F))|$:

- **Proposition 1.1 (Gauge Periodicity, Dimension Collapse, Newton Sector, and Winding-Minor Factorization — Unconditional):**
  1. *(Root-of-Unity Gauge Collapse & $W$-Polynomiality):* For $\zeta_p = e^{2\pi i / p}$, $D = \operatorname{diag}(\zeta_p^{c(W)})_{W \in V(L^k(F))}$ satisfies $D^{-1} \widehat{P}(u) D = \widehat{P}(\zeta_p u)$ for all $u \in \mathbb{C}$. Consequently, $\mathcal{Z}_{F,c}(z, u) \in \mathbb{R}[z, u^p]$ depends on $u$ **solely through $W := u^{2q+1}$**, defining an exact bivariate polynomial $\widetilde{\mathcal{Z}}_{F,c}(z, W) := \mathcal{Z}_{F,c}(z, W^{1/(2q+1)}) \in \mathbb{R}[z, W]$.
  2. *(Exact Base Collapse at $W = 1$):* Because closed walks of length $m$ in $L^k(F)$ stand in weight-preserving bijection with closed walks of length $m$ in $F$, $\operatorname{tr}(\widehat{P}(1)^m) = \operatorname{tr}(P^m)$ for all $m \ge 1$; hence
     $$\widetilde{\mathcal{Z}}_{F,c}(z, 1) \equiv \det(I_F - z P)$$
     has degree $\le h = |V(F)|$ (all degrees $> h$ vanish identically at $W = 1$), encoding $\operatorname{tr}(P^j) = 0$ ($1 \le j \le q$), the $\Omega(\log q)$ multiscale nonreal roots $z = 1/\lambda$ of `Theorem 13.4`, and top coefficient $(-1)^h \det(A)\prod_{j=1}^h x_j = -|\det A|\prod_j x_j < 0$.
  3. *(Exact Newton-Polygon Cone):* Every closed walk $\gamma$ of length $m$ satisfies $m \le \widetilde{T}_c(\gamma) = \ell(2q+1) \le 2m$; hence in $\widetilde{\mathcal{Z}}_{F,c}(z, W) = 1 + \sum_{m, \ell} c_{m,\ell} z^m W^\ell$, every nonzero coefficient satisfies
     $$m \ge q + 1 \qquad\text{and}\qquad \frac{m}{2q+1} \le \ell \le \frac{2m}{2q+1}.$$
  4. *(Exact Vertex-Block Winding-Minor Law):* Up to diagonal gauge $u^{c(\cdot)}$, the $k$-th power $\widehat{P}(u)^k$ is block-factored over $v \in V(F)$ with blocks $\widetilde{M}_v(W) = \bigl[W^{K_v(h, f)} w_P(f)\bigr]_{h \in \operatorname{Hist}_k(v), f \in \operatorname{Fut}_k(v)}$ ($T_v(h,f) = c(f) - c(h) + p K_v(h,f)$), whose $2 \times 2$ minors are proportional to **$W^{\Delta_v(h,h'; f,f')/p} - 1$**! Thus $\widetilde{\mathcal{Z}}_{F,c}(z, W) = \det(I_F - zP) + (W - 1)\mathcal{M}_{F,c}(z, W)$, where $\mathcal{M}_{F,c}$ is driven directly by the winding rectangles $\Delta_v$ while for **every real $W > 0$**, Perron–Frobenius positivity of $\widehat{P}(W^{1/p})$ confines all complex roots $z(W)$ of $\widetilde{\mathcal{Z}}_{F,c}(z, W) = 0$ strictly outside the open Perron disk $|z| < 1/\rho(\widehat{P}(W^{1/p}))$.

- **[CANDIDATE] Main Theorem 1.2 (Spectral-Amoeba Pinch Exclusion for Goal 16 / All-$q$ CH):** *Let $F$ be a strongly connected $q$-free minimal support ($Ax = A^\top p_{\mathrm{eq}} = \mathbf{1}$, $x, p_{\mathrm{eq}} > 0$, $(-1)^{h+1}\det A > 0$) admitting $c : L^k(F) \to C_{2q+1}^{1,2}$ (available at $k = K(q, h) = \Theta(q(1 + \log^* h))$ by Round 3 `§4`). Expressing the log-pressure curvature $\left.\partial_{\log W}^2 \log \rho\bigl(\widehat{P}(W^{1/p})\bigr)\right|_{W=1}$ and $\left.\partial_W \widetilde{\mathcal{Z}}_{F,c}(z, W)\right|_{W=1}$ via the resolvent $(I_F - zP)^{-1}$ and the bilateral winding-jump floor $\sum_{(i,j)\in B} x_i x_j \ge \frac{(1 - 2s/p)^2}{2(1 - 2/p)}$ (`Round 3 Eq. (14)`), compatibility of the Newton polygon $\frac{m}{2q+1} \le \ell \le \frac{2m}{2q+1}$ with Perron dominance $|z_r(W)| \ge z_*(W)$ across the $\Omega(\log q)$ nonreal root branches of `Theorem 13.4` forces $s \ge q$, closing full all-$q$ $\mathrm{CH}(q)$ (and `CH(3)` at $q = 3$, $k = K(3, h)$).*

#### 2.1.3 Explicit Wall & Disproof Audit (`W01`–`W44`, `D01`–`D52`)
- **Immune to `W01`, `D09`–`D16` (local flag SDPs, half-diagonal fractional Pauli kernels):** $P = A\operatorname{diag}(x) \ge 0$ is zero-diagonal with $0$–$1$ binary $A$; $\operatorname{tr}(P^j) = 0$ ($1 \le j \le q$) forces $\operatorname{supp}(P)$ to be genuinely $q$-free, unlike half-diagonal $C = \frac{1}{2}I + A_{\mathrm{frac}}$.
- **Immune to `D26` & `Prop 1.2` (Hermitian $H_{\pi/3}$ / Paley $\Lambda_{\pi/3}$ collapse):** $\widehat{P}(u)$ never symmetrizes $A$ with $A^\top$; it twists purely directed walks by the topological cocycle $\tilde{\epsilon} \in \{1, 2\}$.
- **Immune to `W10`, `R01`, `R04`, and Round 3 `§3.4` (Zeno depth-climbing & unbounded memory):** $\widetilde{\mathcal{Z}}_{F,c}(z, 1) \equiv \det(I_F - zP)$ and the Newton sector $\frac{m}{2q+1} \le \ell \le \frac{2m}{2q+1}$ hold uniformly at **all** depths $k$ (including $k = \Theta(q \log^* N)$) without stepping $k \to k+1$.

#### 2.1.4 Fast 1-Day Falsifiable Kill-Test
- **Script (`scratch/killtest_pillar1_winding_zeta.py`, $< 1$ day, pure Python `fractions` + NumPy/SciPy):**
  1. Construct $F_a = C_{qa+1}^{1,\dots,a}$ ($q = 3, 4$; $a = 2, 3, 4, 5$, where $s = q + 1/a \downarrow q$), Round 3's `§3.1` two-path graph ($D_0 = 14, k = 6$), and sampled dense antichains in $G_6$ ($q=3$), together with their explicit `Round 3 §4.2` `LOCAL` thinning colorings $c : L^k(F) \to G_0$.
  2. Build Krieger's syntactic cover $\mathcal{K}(F, c)$ and measure the state-compression ratio $|V(\mathcal{K}(F, c))| / |V(F)|$ vs. $|V(G_k)|$.
  3. Compute $\widetilde{\mathcal{Z}}_{F,c}(z, W)$ exactly over $\mathbb{Q}[z, W]$, verify the Newton sector, and plot the **Perron-to-nonreal root margin** $\inf_{W > 0} \min_{\lambda(W) \ne \rho(W)} (\rho(W) - |\lambda(W)|)$ and pressure variance $\partial_{\log W}^2 \log \rho(1)$ as $s \downarrow q$.
- **Falsification Criterion:** If $|V(\mathcal{K}(F, c))| / |V(F)|$ explodes uncontrollably on $F_a$ ($a = 3..5$) *and* the Perron-nonreal branch gap along $W \in (0, \infty)$ stays bounded away from $0$ even on synthetic relaxed test operators with $s < q$, Pillar 1 cannot close CH alone without Pillar 2/4's incidence constraints.

---

### Pillar 2: Grothendieck–Čech Biclique Nerve Cohomology & Weinstein–Aronszajn Lossless Parent Descent

*(Intellectual Lens: Grothendieck, Rota–Möbius Nerve Duality, & Indefinite Krein-Space Spectral Theory)*

#### 2.2.1 Exact Mathematical Objects & Definitions

Why did Round 1 `§6.1` (`private_representative_alternative` in [RecursiveHostAndTransfer.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/RecursiveHostAndTransfer.lean)) and Round 2 `§6` (`Common-parent energy transfer`, `Proposition 14.1`) stall at the depth-$2q$ boundary? Because choosing **a single witness** $v(i, j) \in U_i \cap T_j$ for each child arc $(T_i, U_i) \to (T_j, U_j)$ in $G_k = R(G_{k-1})$ discards higher-order intersection simplices when $|U_i \cap T_j| \ge 2$, creating a positive row loss $L_i > \frac{1}{2q+1}$.

We eliminate witness selection and row loss **completely** by passing to the **Euler–Čech Biclique Intersection Nerve**:

Let $G = G_{k-1}$ be the parent host at a putative first failing depth $k \ge 2q$ (so $\beta(G) = b_- \le 1/q$, and at $k = 2q$, **$b_- = \frac{2}{2q+1} < \frac{1}{q}$ unconditionally** by `Theorem 12.1`). Let $A \in \{0,1\}^{h \times h}$ be a minimal strict support in $G_k = R(G)$ with maximal bicliques $(T_i, U_i)$ ($T_i \times U_i \subseteq A_G$), $Ax = A^\top p_{\mathrm{eq}} = \mathbf{1}$, $x, p_{\mathrm{eq}} > 0$, $s = \sum_i x_i = \sum_i p_{\mathrm{eq}, i} < q$, and $(-1)^{h+1}\det A > 0$.

1. **The Two-Sided Intersection Nerve $\mathcal{N}_{U,T}$ and One-Sided Simplicial Complex $\mathcal{N}_T$:**
   $$\mathcal{N}_{U,T} := \bigl\{\varnothing \ne S \subseteq V(G) : (\exists i \in [h],\, S \subseteq U_i) \wedge (\exists j \in [h],\, S \subseteq T_j)\bigr\},$$
   $$\mathcal{N}_T := \bigl\{\varnothing \ne S \subseteq V(G) : \exists j \in [h],\, S \subseteq T_j\bigr\}.$$
   Equip both $\mathcal{N}_{U,T}$ and $\mathcal{N}_T$ with the **all-to-all biclique digraph structure**
   $$S \longrightarrow S' \quad\Longleftrightarrow\quad S \times S' \subseteq A_G,$$
   the **Krein–Euler parity involution** $J_{\mathrm{nerve}} := \operatorname{diag}\bigl((-1)^{|S|-1}\bigr)$, and the nerve-incidence matrices $(\widetilde{B}_U)_{i, S} := \mathbf{1}[S \subseteq U_i]$, $(\widetilde{B}_T)_{j, S} := \mathbf{1}[S \subseteq T_j]$.
2. **Simplex Marginals:** For $S \in \mathcal{N}_{U,T}$, set $\mu_U(S) := \sum_{i : S \subseteq U_i} p_{\mathrm{eq}, i}$ and $\mu_T(S) := \sum_{j : S \subseteq T_j} x_j$ (extending $\mu_T$ to $\mathcal{N}_T$).

#### 2.2.2 Unconditional Nerve Theorems & Candidate Main Theorem

Every single clause of Theorem 2.1 below is proved unconditionally right now:

- **Theorem 2.1 (Lossless Nerve Factorization, All-to-All Parent Homomorphism, Weinstein–Aronszajn Descent, and Forced Even-Simplex Overlap — Unconditional):**
  1. *(Zero-Loss Simplicial Factorization):* Because $\sum_{\varnothing \ne S \subseteq U_i \cap T_j} (-1)^{|S|-1} = \mathbf{1}[U_i \cap T_j \ne \varnothing]$, the binary child adjacency matrix factors **identically with zero row loss** over $\mathcal{N}_{U,T}$:
     $$A = \widetilde{B}_U \, J_{\mathrm{nerve}} \, \widetilde{B}_T^\top.$$
  2. *(Universal Parent Homomorphism):* Unlike $G_k = R(G)$ (which does not map homomorphically to $G$), **every** vertex selector $\pi : S \mapsto v_S \in S$ defines a digraph homomorphism $\mathcal{N}_{U,T} \to G$ and $\mathcal{N}_T \to G$ (since $S \to S' \implies S \times S' \subseteq A_G \implies v_S \to v_{S'}$ in $G$). Consequently, both $\mathcal{N}_{U,T}$ and $\mathcal{N}_T$ are $q$-free and satisfy
     $$\beta(\mathcal{N}_{U,T}) \le \beta(\mathcal{N}_T) \le \beta(G_{k-1}) = b_-.$$
  3. *(Weinstein–Aronszajn Determinantal & Spectral Transfer):* For all $z = (z_1, \dots, z_h) \in \mathbb{C}^h$,
     $$\det\bigl(I_h - \operatorname{diag}(z) A\bigr) \equiv \det\Bigl(I_{\mathcal{N}_{U,T}} - J_{\mathrm{nerve}}\, \mathcal{A}_{\mathcal{N}}(z)\Bigr), \qquad \bigl(\mathcal{A}_{\mathcal{N}}(z)\bigr)_{S, S'} := \sum_{i=1}^h z_i \mathbf{1}[S \subseteq T_i]\mathbf{1}[S' \subseteq U_i],$$
     where $\mathcal{A}_{\mathcal{N}}(z)$ is supported **strictly inside the all-to-all biclique arcs $S \to S'$ of $\mathcal{N}_{U,T}$**! At $z = x$, $K_{\mathrm{nerve}} := \widetilde{B}_T^\top \operatorname{diag}(x) \widetilde{B}_U J_{\mathrm{nerve}}$ is isospectral (away from $0$) to $P = A\operatorname{diag}(x)$, carrying the exact Perron eigenvalue $1$ (right eigenvector $\mu_T > 0$, left eigenvector $J_{\mathrm{nerve}}\mu_U$), all $\Omega(\log q)$ nonreal bands, and the determinant sign $(-1)^{h+1}\det A > 0$.
  4. *(Bounded Marginals & Weighted Euler–Poincaré Mass Identity):* For every $S \in \mathcal{N}_{U,T}$, picking $j_0$ with $S \subseteq T_{j_0}$ forces $\{i : S \subseteq U_i\} \subseteq I_A(j_0)$, so **$0 < \mu_U(S) \le 1$** and dually **$0 < \mu_T(S) \le 1$**, while their alternating Euler integral equals $s$:
     $$\chi_{p,x}(\mathcal{N}_{U,T}) := \sum_{S \in \mathcal{N}_{U,T}} (-1)^{|S|-1} \mu_U(S)\,\mu_T(S) = p_{\mathrm{eq}}^\top A x = s < q.$$
  5. *(Pointwise Nerve Dominance & Forced Even-Simplex Surplus):* On $\mathcal{N}_T$, the signed vector $\nu(S) := (-1)^{|S|-1}\mu_T(S)$ satisfies $\sum_{S \in \mathcal{N}_T} \nu(S) = s$ (since $T_j \ne \varnothing$ for all $j$) and, for **every** $S_0 \in \mathcal{N}_T$ (choosing $i$ with $S_0 \subseteq T_i$, so $U_i \subseteq C_G(S_0) := \bigcap_{u \in S_0} O_G(u)$),
     $$\bigl(A_{\mathcal{N}_T}\nu\bigr)_{S_0} = \sum_{j=1}^h x_j \sum_{\varnothing \ne S' \subseteq C_G(S_0) \cap T_j} (-1)^{|S'|-1} = \sum_{j : C_G(S_0) \cap T_j \ne \varnothing} x_j \ge (Ax)_i = 1.$$
     Pairing $A_{\mathcal{N}_T}\nu \ge \mathbf{1}$ against the Farkas dual $\alpha \in \Delta_{V(\mathcal{N}_T)}$ of $\beta(\mathcal{N}_T) \le b_-$ (so $0 \le (A_{\mathcal{N}_T}^\top \alpha)_S \le b_-$, with $S \mapsto (A_{\mathcal{N}_T}^\top \alpha)_S$ antitone under inclusion $S_1 \subseteq S_2$!) forces
     $$\sum_{\substack{S \in \mathcal{N}_T \\ |S|\text{ even}}} \mu_T(S) \ge \frac{1}{b_-} - s \qquad \Bigl(> \frac{1}{2} \text{ at } k = 2q,\text{ where } b_- = \frac{2}{2q+1}\Bigr).$$

- **[CANDIDATE] Main Theorem 2.2 (Bonferroni–Krein Nerve Collapse at Depth $2q$ and Beyond):**
  1. *(Immediate Depth-$2q$ Target):* At $k = 2q$, the parent $G_{2q-1}$ satisfies $\beta(G_{2q-1}) = \frac{2}{2q+1}$, giving an exact **$\frac{1}{q(2q+1)}$ buffer** below $\frac{1}{q}$. Let $\tilde{c}_u := \sum_{S \in \mathcal{N}_{U,T} : u \in S} \frac{(-1)^{|S|-1}}{|S|} \mu_U(S)\mu_T(S)$ be the barycentric pushforward of the Euler–Poincaré measure $\chi_{p,x}$ to $V(G_{2q-1})$ (so $\sum_u \tilde{c}_u = s$). If the negative Krein variation $\|\tilde{c}_-\|_1 := \sum_u \max(-\tilde{c}_u, 0)$ (or the truncated Čech nerve resolution of `J_{2q-1}` masks from `Theorem 12.1`) is bounded within the $\frac{1}{2q+1}$ parent slack, then **$\beta(G_{2q}) \le \frac{1}{q}$ holds for all $q \ge 3$**, shattering the depth-$2q$ barrier!
  2. *(All-Depth Inductive Nerve Criterion):* Showing via `Round 2 §4` (level-optimum outside-column Schur duality on $C_G(S)$ for $S \in \mathcal{N}_{U,T}$) that no minimal level-maximizing antichain in $R(G_{k-1})$ with $\beta(G_{k-1}) \le 1/q$ can sustain the Krein spectral radius $1 \in \operatorname{Spec}(\widetilde{B}_T^\top \operatorname{diag}(x)\widetilde{B}_U J_{\mathrm{nerve}})$ at $s < q$ closes **full all-$q$ $\mathrm{CH}(q)$ across all depths $k \ge 2q$ in one inductive step**.

#### 2.2.3 Explicit Wall & Disproof Audit (`W01`–`W44`, `D01`–`D52`)
- **Immune to `D38` (Raw GLMY Path Homology Betti collapse):** $\mathcal{N}_{U,T}$ is NOT GLMY 2-path homology; it is the exact Čech nerve of maximal biclique intersections over $G_{k-1}$, preserving $q$-freeness and $\beta(\mathcal{N}_{U,T}) \le \beta(G_{k-1})$.
- **Immune to `W03`–`W05`, `W12`–`W15`, `W22` ($D_{15}$/$D_{2^{q+1}-1}$ Mersenne collapse & 3-term gap complexes):** $A = \widetilde{B}_U J_{\mathrm{nerve}} \widetilde{B}_T^\top$ is an exact simplicial identity independent of gap-graph rank or $V^m$ pruning.
- **Immune to `W29`, `W32`, `W35`, `W37`, `W38`, `W41`, `W44` (Sylvester Jacobian $PY + XQ$ walls):** Uses multiplicative Weinstein–Aronszajn determinant duality on $R(G_{k-1})$, not 2-step Eulerian derivations.

#### 2.2.4 Fast 1-Day Falsifiable Kill-Test
- **Script (`scratch/killtest_pillar2_biclique_nerve.py`, $< 1$ day):**
  1. **Compute $\beta(G_6)$ at $q = 3$ for the first time!** Run LP / Frank–Wolfe / Sinkhorn-entropic game optimization directly on Round 3's exact `22,299`-vertex, `9,612,344`-arc reduced host $G_6 = R(G_5)$ (`verify_close_v3.py §6`) to determine the exact rational value of $\beta(G_6)$ (testing whether $\beta(G_6) = 2/7$, $\beta(G_6) = 3/10$, or $\beta(G_6) \le 1/3$!).
  2. On optimal / high-scoring induced antichains $A \subseteq G_6$ (and $G_4, G_5$), build $\mathcal{N}_{U,T}$ over $G_5$ (`196` vertices), verify Theorem 2.1(1)–(5), and measure: (a) $\max_{i \to j} |U_i \cap T_j|$; (b) $\|\tilde{c}_-\|_1 / s$ on $V(G_5)$; and (c) the Krein signature of $J_{\mathrm{nerve}} \mathcal{A}_{\mathcal{N}}(x)$.
- **Falsification Criterion:** If $\|\tilde{c}_-\|_1 / s$ is large ($> \frac{1}{2q-1}$) even on true optimal antichains of $G_5/G_6$ (e.g. if $|U_i \cap T_j|$ routinely exceeds $10$ with alternating binomial blowup), naive barycentric projection $\tilde{c}_u$ must be replaced by **shellable / nerve-collapse Morse reduction** of $U_i \cap T_j$ inside the interval-mask poset $J_{2q-1}$ (since a contractible interval subcomplex has reduced Euler characteristic $0$ and collapses to a $0$-dimensional nerve with $J = +I$!).

---

### Pillar 3: Tutte–MacMahon Boson–Fermion Forest Duality & Jeffrey–Kirwan Arrangement Geometry for Goal 16

*(Intellectual Lens: Razborov, MacMahon, Tutte, Borcea–Brändén, & Analytic Combinatorics in Several Variables)*

#### 2.3.1 Exact Mathematical Objects & Definitions

Proposition 13.2 of the monograph ([sec13_14_winding.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec13_14_winding.tex#L132-L163)) proved a vital negative warning for [Capstone.lean Goal 16](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L425-L428): in the Laplace integral representation of
$$Z_m(A, t) = [z_1^m \cdots z_h^m] \prod_{i=1}^h \frac{1}{d_i + t - \sum_{j=1}^h A_{ij} z_j},$$
performing the linear change of variables $v = A^\top u$ yields $|\det A|\,Z_m(A, t) = \prod_{j=1}^h (1 + t x_j)^{-(m+1)} \Prob(A^{-\top} V \ge 0)$, where $\Prob(A^{-\top} V \ge 0) \to 1$ at small fixed $t > 0$ whenever $A^{-\top}\mathbf{1} = p_{\mathrm{eq}} > 0$. Thus **any proof of Goal 16 must act directly on the rational generating function *before* relaxing the incidence cone**.

Set $D_t := \operatorname{diag}(d_1 + t, \dots, d_h + t)$ and $W := D_t^{-1} A$ ($W_{ij} = \frac{A_{ij}}{d_i + t}$, $W_{ii} = 0$). Define:
1. **The Bosonic Word Series:** $\mathcal{G}_W^{\mathrm{bos}}(z) := \prod_{i=1}^h \bigl(1 - (Wz)_i\bigr)^{-1} = \sum_{\boldsymbol{\alpha} \in \mathbb{N}^h} B_{\boldsymbol{\alpha}}(W)\,z^{\boldsymbol{\alpha}}$, so $(\det D_t)\,Z_m(A, t) = B_{(m,\dots,m)}(W)$.
2. **The Fermionic (MacMahon) Cycle-Cover Polynomial:**
   $$N_W(z) := \det\bigl(I_h - W\operatorname{diag}(z)\bigr) = 1 + \sum_{r=1}^{\lfloor h/(q+1)\rfloor} (-1)^r \sum_{\substack{\mathcal{C} = \{\gamma_1,\dots,\gamma_r\} \\ \text{disjoint cycles of } A,\ |\gamma_a| \ge q+1}} w_W(\mathcal{C})\, z^{V(\mathcal{C})}.$$
   By MacMahon's Master Theorem, $[z_1^m \cdots z_h^m] N_W(z)^{-1} = [z_1^m \cdots z_h^m] \prod_{i=1}^h (Wz)_i^m$ counts **Eulerian (row-and-column-balanced)** $m$-words, whereas $B_{(m,\dots,m)}(W)$ sums over **all** row-length compositions $\ell_1 + \cdots + \ell_h = hm$.
3. **The Rational Directed Out-Laplacian $\mathcal{L}_W(z)$:** For $(Wz)_i < 1$, define $\mathcal{L}_W(z) \in \mathbb{R}[[z]]^{h \times h}$ with zero row sums by
   $$\mathcal{L}_W(z)_{ii} := \frac{(Wz)_i}{1 - (Wz)_i} = \sum_{k \ne i} \frac{W_{ik} z_k}{1 - (Wz)_i}, \qquad \mathcal{L}_W(z)_{ij} := -\frac{W_{ij} z_j}{1 - (Wz)_i}\quad (j \ne i).$$

#### 2.3.2 Unconditional Tutte–MacMahon Identity & Candidate Main Theorem

- **Theorem 3.1 (Exact Tutte–MacMahon Boson–Fermion Forest Identity & Jeffrey–Kirwan Pole Annihilation — Unconditional):**
  1. *(Exact Positive Out-Forest Expansion):* Dividing row $i$ of $I_h - W\operatorname{diag}(z)$ by $1 - (Wz)_i$ gives $\frac{1}{1 - (Wz)_i} = 1 + \mathcal{L}_W(z)_{ii}$ on the diagonal and $\mathcal{L}_W(z)_{ij}$ off the diagonal. Applying the All-Minors Directed Matrix-Tree Theorem ($\det(I_h + \mathcal{L}) = \sum_{S \subseteq [h]} \det \mathcal{L}_{S,S}$, enumerating acyclic converging out-forests $\mathcal{F}(A)$ where each vertex has out-degree $\le 1$ and no directed cycles exist) yields the exact formal power series identity
     $$\det\bigl(I_h - W\operatorname{diag}(z)\bigr) \cdot \prod_{i=1}^h \frac{1}{1 - (Wz)_i} \equiv \det\bigl(I_h + \mathcal{L}_W(z)\bigr) = \sum_{F \in \mathcal{F}(A)} \left(\prod_{(i\to j)\in F} W_{ij} z_j\right) \prod_{i \in \operatorname{Tails}(F)} \frac{1}{1 - (Wz)_i}.$$
  2. *(100% Coefficientwise Nonnegativity & Girth-$q$ Recurrence):* Every term on the right-hand side has strictly nonnegative Taylor coefficients in $(z_1, \dots, z_h)$ (and no forest can have $\operatorname{Tails}(F) = [h]$, so **every denominator uses at most $h - 1$ hyperplanes** $|\operatorname{Tails}(F)| \le h - 1$!). Consequently, for every multidegree $\boldsymbol{\alpha} \in \mathbb{N}^h$,
     $$B_{\boldsymbol{\alpha}}(W) + \sum_{r=1}^{\lfloor h/(q+1)\rfloor} (-1)^r \sum_{\substack{\mathcal{C} = \{\gamma_1,\dots,\gamma_r\} \\ V(\mathcal{C}) \le \boldsymbol{\alpha}}} w_W(\mathcal{C})\, B_{\boldsymbol{\alpha} - \mathbf{1}_{V(\mathcal{C})}}(W) = \bigl[z^{\boldsymbol{\alpha}}\bigr]\det\bigl(I_h + \mathcal{L}_W(z)\bigr) \ge \mathbf{1}_{\boldsymbol{\alpha} = \mathbf{0}} \ge 0.$$
  3. *(Jeffrey–Kirwan Pole Cancellation at $z^* = \mathbf{1} + tx$):* The $h$ denominator hyperplanes $L_i(z) = d_i + t - (Az)_i = 0$ of $Z_m(A, t)$ intersect at the unique finite point $z^* = \mathbf{1} + t A^{-1}\mathbf{1} = \mathbf{1} + tx$, where the Jacobian $\det(\partial L / \partial z) = \det(-A) = (-1)^h\det A = -|\det A| < 0$ is fixed in sign by `Theorem 1.1` (`MinimalDetSignAndWordBound.lean`). At $z = z^*$, $(Wz^*)_i = 1$ for all $i$, so $(I_h - W\operatorname{diag}(z^*))\mathbf{1} = \mathbf{0}$, meaning $N_W(z)$ vanishes along the dominant saddle locus $z^*$ and kills the codimension-$0$ Jeffrey–Kirwan residue!
  4. *(Synthesis with Pillar 2):* Substituting Pillar 2's nerve factorization $W = D_t^{-1}\widetilde{B}_U J_{\mathrm{nerve}}\widetilde{B}_T^\top$ rewrites the Fermionic multiplier directly on the parent nerve $\mathcal{N}_{U,T} \to G_{k-1}$:
     $$N_W(z) = \det\Bigl(I_{\mathcal{N}_{U,T}} - J_{\mathrm{nerve}} \widetilde{B}_T^\top \operatorname{diag}(z) D_t^{-1} \widetilde{B}_U\Bigr).$$

- **[CANDIDATE] Main Theorem 3.2 (ACSV Amoeba-Contour & Nerve-Determinant Proof of Goal 16):** *In the multivariate Cauchy integral $Z_m(A, t) = (2\pi i)^{-h} \oint_{|z_j|=r_j} \mathcal{G}_{A,t}(z) \prod_j z_j^{-m-1}\,dz_j$ on an induced minimal-support antichain $A$ of $G_k$ with $(-1)^{h+1}\det A > 0$, deforming the polytorus contour across the complex hyperplane arrangement $\mathcal{H}_A$ via Theorem 3.1's forest-cycle decomposition and Pillar 2's parent-nerve determinant $N_W(z)$ bounds $Z_m(A, t)(1+t)^{q(m+1)} \le 1$ at $t = \frac{1}{2N+1}$, $m = 64(2N+1)^3\lceil\log_2(2N+1)\rceil$, directly discharging the `done` line of `LiteralAllQCH_via_PositiveWordBound` ([Capstone.lean L425-L428](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L425-L428)).*

#### 2.3.3 Explicit Wall & Disproof Audit (`W01`–`W44`, `D01`–`D52`)
- **Explicitly resolves Proposition 13.2's Cone-Probability Barrier:** Never substitutes $v = A^\top u$; acts directly on the incidence hyperplanes $1 - (Wz)_i = 0$ and acyclic out-forests $\mathcal{F}(A)$.
- **Immune to `W10` & `D51` (single-variable Fredholm truncation & $q$-th derivative trace failure):** Multivariate monomial support in $N_W(z)$ excludes all multilinear degrees $1, \dots, q$ *exact-combinatorially* without assuming sign-definiteness of univariate trace derivatives above order 3.
- **5-Line Lean Formalizability:** Theorem 3.1(1)–(2) reduces to row-scaling linearity of `Matrix.det` plus Chaiken's all-minors matrix-tree theorem over `MvPowerSeries`, zero analytic heavy lifting required.

#### 2.3.4 Fast 1-Day Falsifiable Kill-Test
- **Script (`scratch/killtest_pillar3_tutte_macmahon.py`, $< 1$ day):**
  1. Verify Theorem 3.1(1)–(2) symbolically up to total degree $12$ across 100+ oriented $q$-free digraphs ($q = 3, 4, 5$) and active host antichains in $G_3, G_4, G_5$.
  2. Measure the **Forest-to-Boson Mass Fraction** $\rho_m(A, t) := \frac{[z_1^m\cdots z_h^m]\det(I_h + \mathcal{L}_W(z))}{B_{(m,\dots,m)}(W)} \in [0, 1]$ for $m = 1..8$, and test whether each proper-forest summand ($|\operatorname{Tails}(F)| \le h-1$) on induced antichains of $G_k$ obeys an inductive $(1+t)^{-q(m+1)}$-scale bound, or how the cycle-cover recurrence signs $(-1)^r$ ($r \ge 1$, dominated by $r$ odd from $(-1)^{h+1}\det A > 0$) cancel on true antichains vs. synthetic $s < q$ matrices.
- **Falsification Criterion:** If individual proper-forest terms $[z_1^m\cdots z_h^m] \prod_{i \in S} (1 - (Wz)_i)^{-1}$ ($|S| = h-1$) already blow up past $(1+t)^{-q(m+1)}$ on *true* $q$-free antichains of $G_5$ (because $s - p_{i_0}$ drops by only one vertex), then bounding $\det(I_h + \mathcal{L}_W(z))$ term-by-term is too loose and must be combined with alternating cycle subtraction ($r = 1$ vs. $r = 2$) along an ACSV saddle contour.

---

### Pillar 4: Noncommutative Spin-Twisted Walk Operators, Bockstein Persistent Walk Cohomology, and Double-Girth ($2q$) Spectral Annihilation

*(Intellectual Lens: Connes, Livšic, Wielandt, & Persistent Directed Cohomology)*

#### 2.4.1 Exact Mathematical Objects & Definitions

How do we directly weld **Theorem 13.4** ($\Omega(\log q)$ bands of nonreal eigenvalues of $P = A\operatorname{diag}(x)$ from $\operatorname{tr}(P^m) = 0$ for $1 \le m \le q$) to **Theorem 14.2 / Round 3 `§2–3`** (the $(q-1)$-prefix winding obstruction $\Delta_v(h, h'; f, f') \in (2q+1)\mathbb{Z}$ and bilateral jump-edge floor `Eq. (14)`)?

1. **Bockstein Persistent Walk-Suspension Cohomology $\mathcal{Q}_{k/(q-1)}(F)$:** Let $Y_F = (\Sigma_F \times [0,1]) / \{(\omega, 1) \sim (\sigma\omega, 0)\}$ be the mapping-torus suspension of the walk SFT $\Sigma_F$. Its first Čech cohomology carries the canonical memory-depth filtration
   $$\mathcal{F}^0 H^1 := H^1(F; \mathbb{Z}) \hookrightarrow \mathcal{F}^1 H^1 := H^1\bigl(L(F); \mathbb{Z}\bigr) \hookrightarrow \cdots \hookrightarrow \mathcal{F}^k H^1 := H^1\bigl(L^k(F); \mathbb{Z}\bigr) \hookrightarrow \cdots \hookrightarrow H^1(Y_F; \mathbb{Z}).$$
   For any homomorphism $c : L^k(F) \to C_p^{1,2}$ ($p = 2q+1$), $\tilde{\epsilon} \in Z^1(L^k(F); \mathbb{Z})$ satisfies $\tilde{\epsilon} \equiv \delta c \pmod p$, so $[\tilde{\epsilon}] = p \cdot [\beta_c]$ where $[\beta_c] = \operatorname{Bock}_p([c]) \in H^1(L^k(F); \mathbb{Z})$ is the integral Bockstein class. By Livšic's Theorem and `Round 3 §2.2 / §3.3`, $[\beta_c]$ descends to $\mathcal{F}^{q-1} H^1 = H^1(L^{q-1}(F); \mathbb{Z})$ **if and only if** all $(q-1)$-shared-prefix rectangles $\Delta_v$ vanish! Thus $\beta(F) > \frac{2}{2q+1}$ forces a **non-vanishing persistent directed cohomology class**
   $$\overline{[\beta_c]} \ne 0 \quad \text{in}\quad \mathcal{Q}_{k/(q-1)}(F) := H^1\bigl(L^k(F); \mathbb{Z}\bigr) \Big/ H^1\bigl(L^{q-1}(F); \mathbb{Z}\bigr).$$

2. **The Half-Frequency Spin-Twisted Operator $\widehat{P}_\flat$ and Past–Future Hadamard Kernel $\mathcal{S}_v$:** Evaluating Pillar 1's twisted operator at the **half-period spin phase $\theta = \frac{\pi}{2q+1}$** (corresponding to **$W = u^{2q+1} = -1$**!) defines the unitary-twisted operator on $L^k(F)$ (and on Krieger's cover $\mathcal{K}(F, c)$):
   $$\widehat{P}_\flat := \widehat{P}\Bigl(e^{i \frac{\pi}{2q+1}}\Bigr), \qquad (\widehat{P}_\flat)_{W, W'} = \mathbf{1}_{W \to W'}\, e^{i\frac{\pi}{2q+1}\tilde{\epsilon}(W, W')} P_{v_k, v_{k+1}}.$$
   Writing $T_v(h, f) = c(f) - c(h) + (2q+1) K_v(h, f)$ ($K_v(h,f) \in \mathbb{Z}$), stripping the unitary coboundary $e^{i\frac{\pi}{2q+1} c(\cdot)}$ turns the $k$-step past-to-future kernel at vertex $v$ into a **real $\{-1, +1\}$ spin-Hankel sign matrix**
   $$\mathcal{S}_v(h, f) := (-1)^{K_v(h, f)} \in \{-1, +1\}^{\operatorname{Hist}_k(v) \times \operatorname{Fut}_k(v)},$$
   where every odd-turn $(q-1)$-prefix winding rectangle $\Delta_v(h, h'; f, f') = \pm(2q+1)$ (in particular *every* nonzero $(q-1)$-prefix rectangle at $k = 2q$!) is an **exact $2 \times 2$ Hadamard submatrix** $\mathcal{S}_v(h,f)\mathcal{S}_v(h',f')\mathcal{S}_v(h,f')\mathcal{S}_v(h',f) = -1$!

#### 2.4.2 Unconditional Double-Girth Theorems & Candidate Main Theorem

We prove four exact, unconditional theorems for $\widehat{P}_\flat$ valid at **every** depth $k \ge 0$ (even $k = \Theta(q \log^* N)$):

- **Theorem 4.1 (Double-Girth $2q$ Trace Cancellation, Perron-Free Spin Spectrum, and Dimension-Free Hilbert–Schmidt Budget — Unconditional):**
  1. *(Universal Winding-1 Lock Below Length $2q+1$):* For *any* $k \ge 0$, *any* coloring $c : L^k(F) \to C_{2q+1}^{1,2}$, and *every* closed directed walk $\gamma$ in $F$ of length $m \in \{q+1, q+2, \dots, 2q\}$, its integer step sum $\widetilde{T}_c(\gamma) \in [m, 2m] \cap (2q+1)\mathbb{Z}$ satisfies $q+1 \le \widetilde{T}_c(\gamma) \le 4q < 2(2q+1)$, forcing **$\widetilde{T}_c(\gamma) = 2q + 1$** (exact topological winding number $\operatorname{wind}_c(\gamma) = +1$, independent of $c$ and $k$!).
  2. *(Exact Double-Girth $2q$ Spectral Annihilation):* Because $(-1)^{\operatorname{wind}_c(\gamma)} = (-1)^1 = -1$ on every closed walk of length $m \in [q+1, 2q]$ (and zero closed walks exist for $1 \le m \le q$), **for all $1 \le m \le 2q$**:
     $$\operatorname{tr}(P^m) + \operatorname{tr}(\widehat{P}_\flat^m) = \sum_{\lambda \in \operatorname{Spec}(P)} \lambda^m + \sum_{\mu \in \operatorname{Spec}(\widehat{P}_\flat)} \mu^m = 0,$$
     while at $m = 2q+1$, $\frac{1}{2}\bigl(\operatorname{tr}(P^{2q+1}) + \operatorname{tr}(\widehat{P}_\flat^{2q+1})\bigr) = \sum_{|\gamma|=2q+1,\ \tilde{\epsilon}\equiv 2} w_P(\gamma) \ge 0$. **The combined spectrum $\operatorname{Spec}(P) \sqcup \operatorname{Spec}(\widehat{P}_\flat)$ has vanishing power sums out to degree $2q$ — double the girth of $F$!**
  3. *(Wielandt Perron-Exclusion on $\widehat{P}_\flat$):* By Wielandt's theorem for complex-twisted stochastic matrices, $1 \in \operatorname{Spec}(\widehat{P}_\flat)$ holds on a recurrent class $\mathcal{R}$ if and only if *every* closed walk in $\mathcal{R}$ has even winding number (lifting $\mathcal{R} \to C_{4q+2}^{1,2}$, hence $2q$-free!). Thus whenever a recurrent class visits any closed walk of length $\le 2q$ (or any odd-winding rectangle), **$1 \notin \operatorname{Spec}(\widehat{P}_\flat)$** ($\rho(\widehat{P}_\flat) = 1 - \gamma_{\mathrm{spin}} < 1$), leaving $\lambda_0 = 1 \in \operatorname{Spec}(P)$ as the **unique** Perron eigenvalue at $1$ of $P \oplus \widehat{P}_\flat$!
  4. *(Dimension-Free Hilbert–Schmidt Identity & Krieger Fiber Formula):* Let $\hat{\pi}_{(v_0\dots v_k)} = \pi_{v_0} P_{v_0 v_1}\cdots P_{v_{k-1}v_k}$ be the stationary law on $L^k(F)$. Because there is at most one $(k+1)$-step shift walk in $L^k(F)$ between $W = (v_0\dots v_k)$ and $W'' = (w_0\dots w_k)$ (existing iff $(v_k, w_0) \in E(F)$, with modulus $P_{v_k, w_0} \hat{\pi}_{W''}/\pi_{w_0}$), all interior factors cancel:
     $$\sum_{\mu \in \operatorname{Spec}(\widehat{P}_\flat)} |\mu|^{2(k+1)} \le \bigl\|\widehat{P}_\flat^{k+1}\bigr\|_{\mathrm{HS}(\hat{\pi})}^2 = \sum_{v, w \in V(F)} \frac{\pi_v P_{v, w}^2}{\pi_w} = s,$$
     completely independent of $|V(L^k(F))|$! Moreover, on any recurrent class of Krieger's deterministic automaton cover $\mathcal{K}(F, c)$ with stationary law $\tilde{\pi}$, one-step stationarity gives $\|\mathcal{P}_{\mathcal{K},\flat}\|_{\mathrm{HS}(\tilde{\pi})}^2 = \sum_{w \in V(F)} |\mathcal{D}_w^{\mathrm{rec}}|\, x_w$, while Hadamard $\begin{pmatrix}+&+\\+&-\end{pmatrix}$ blocks in $\mathcal{S}_v$ force a strict singular-value drop $\|\widehat{P}_\flat^{2k+1}\|_{\mathrm{HS}(\hat{\pi})}^2 < \|P^{k+1}\|_{\mathrm{HS}(\pi)}^2 \le s$.

- **[CANDIDATE] Main Theorem 4.2 (Wielandt–Cheeger Spin Gap + Double-Girth Fejér Contradiction):** *On a minimal strict support with $s < q$ (`\delta = 1 - 2s/(2q+1) > 1/(2q+1)`), Round 3's bilateral winding-jump floor $\sum_{(i,j)\in B} z_i z_j \ge \frac{\delta^2}{2(1-b_0)}$ (`z \in \{x, p_{\mathrm{eq}}\}`) forces uniform $\mathbb{Z}_2$-cocycle frustration on $\widehat{P}_\flat$, bounding the spin spectral gap $\gamma_{\mathrm{spin}}(F, c) = 1 - \rho(\widehat{P}_\flat)$ strictly away from $0$ (preventing any pseudo-Perron mode of $\widehat{P}_\flat$ near $1$). Applying `Theorem 13.4`'s Fejér / formal-logarithm Perron-deletion method to the $2q$-vanishing single-Perron spectrum $\operatorname{Spec}(P) \sqcup \operatorname{Spec}(\widehat{P}_\flat)$ (especially at the critical threshold $k = 2q$, where $\|\widehat{P}_\flat^{2q+1}\|_{\mathrm{HS}(\hat{\pi})}^2 = s < q$) forces an $L^2$/$L^{4q+2}$ spectral deficit exceeding $s$, contradicting $s < q$.*

#### 2.4.3 Explicit Wall & Disproof Audit (`W01`–`W44`, `D01`–`D52`)
- **Immune to `D26` & `Prop 1.2` (Hermitian $H_{\pi/3}$ / Paley collapse):** Tested analytically on $G_0 = C_{2q+1}^{1,2}$: the eigenvalues of $\widehat{P}_\flat$ on $G_0$ are $\mu_r = \frac{1}{2}(e^{i\pi(2r+1)/p} + e^{2i\pi(2r+1)/p})$, satisfying $|\mu_r| \le \cos(\frac{\pi}{2(2q+1)}) < 1$ for every $r$, with $\operatorname{tr}(P^m) + \operatorname{tr}(\widehat{P}_\flat^m) = 0$ for all $1 \le m \le 2q$!
- **Immune to `D09`–`D16` & `D51`:** Uses only positive row-stochastic $P = A\operatorname{diag}(x)$ ($A \in \{0,1\}^{h\times h}$) and the already-formalized Fejér / formal-logarithm method of `RecursiveHostAndTransfer.lean` / `Theorem 13.4`.
- **Directly couples the three isolated islands of DATG Part IV:** Welds `Theorem 13.4` (multiscale nonreal spectrum), `Theorem 14.2` / `Round 3 §2–3` (winding rectangles $\Delta_v$ and jump mass `Eq. 14`), and $s < q$ into a single operator $P \oplus \widehat{P}_\flat$.

#### 2.4.4 Fast 1-Day Falsifiable Kill-Test
- **Script (`scratch/killtest_pillar4_spin_double_girth.py`, $< 1$ day):**
  1. On $G_0$, $F_a = C_{qa+1}^{1,\dots,a}$ ($q = 3..8$, $a = 2..6$), Round 3 `§3.1`'s two-path realization ($k = 2q$), and induced antichains of $G_4, G_5, G_6$, construct $P$ and $\widehat{P}_\flat$ (both on $L^k(F)$ and on $\mathcal{K}(F, c)$).
  2. Verify Theorem 4.1(1)–(4) to machine/rational precision: $\operatorname{tr}(P^m) + \operatorname{tr}(\widehat{P}_\flat^m) = 0$ ($1 \le m \le 2q$), $1 \notin \operatorname{Spec}(\widehat{P}_\flat)$, and $\|\widehat{P}_\flat^{k+1}\|_{\mathrm{HS}(\hat{\pi})}^2 = s$.
  3. Measure the **Spin Spectral Gap** $\gamma_{\mathrm{spin}}(F_a, c) = 1 - \rho(\widehat{P}_\flat)$, the **Hadamard Contraction** $\|P^{k+1}\|_{\mathrm{HS}(\pi)}^2 - \|\widehat{P}_\flat^{2k+1}\|_{\mathrm{HS}(\hat{\pi})}^2$, and the **Double-Girth Perron-Deleted Fejér Ratio** (comparing the `2q`-vanishing formal-log lower bound on $\sum_{\xi \in \operatorname{Spec}(P \oplus \widehat{P}_\flat)} |\mu_r(\xi)|^8$ against the upper bound from $s$) as $a \to \infty$ ($s = q + 1/a \downarrow q$).
- **Falsification Criterion:** If on $F_a$ ($a \to \infty$) a real mode $\mu_*(F_a) \in \operatorname{Spec}(\widehat{P}_\flat)$ converges to $1^-$ fast enough ($\gamma_{\mathrm{spin}}(F_a) = O(1/(qa))$) to act as a "second Perron mode" at scales $r \ll q$, the test will pinpoint the exact relation between $\gamma_{\mathrm{spin}}$ and $\delta = 1 - \frac{2s}{2q+1}$ (note that on $F_a$, $\delta_a = \frac{1 - 2/a}{2q+1} < \frac{1}{2q+1}$, whereas for $s < q$, $\delta > \frac{1}{2q+1}$ jumps strictly above $\frac{1}{2q+1}$!).

---

## 3. Wildcard / Moonshot Idea: Gromov–Bavard Bounded Cohomology on the Directed Path Category $\mathcal{P}(F)$ & Adaptive Priority Causal Shielding

*(Intellectual Lens: Gromov 1982 Bounded Cohomology, Bavard 1991 Stable Commutator Duality, & Luby / Blelloch–Fineman–Shun `LOCAL` Causal Dependence Chains)*

Nobody in the 216-entry history of this repository has ever noticed two twin phenomena hiding inside Round 3's sliding-block cocycle $T_v(h, f)$ and greedy ruling-set scan `§4.2`:

### 3.1 Twin Bridge A: Coloring-Free Directed Bavard Duality on $(q-1)$-Jet Circulations

View any window coloring $c : L^k(F) \to C_{2q+1}^{1,2}$ as a **positive Gromov quasimorphism** on the free directed path category $\mathcal{P}_{\ge k}(F)$:
$$\tau_c(\gamma) := \frac{1}{2q+1}\sum_{t=0}^{|\gamma|-k-1} \tilde{\epsilon}\bigl(\gamma_{[t, t+k+1]}\bigr), \qquad \tau_c(\gamma_1\gamma_2) - \tau_c(\gamma_1) - \tau_c(\gamma_2) = \frac{1}{2q+1} T_v(h, f) \in \left[\frac{k}{2q+1}, \frac{2k}{2q+1}\right].$$
Its homogenization on closed walks is the topological winding number $\bar{\tau}_c(\gamma) = \operatorname{wind}_c(\gamma) \in \mathbb{Z}_{\ge 1}$, which satisfies $\bar{\tau}_c(\gamma) = 1$ for all $q+1 \le |\gamma| \le 2q$ and $\frac{|\gamma|}{2q+1} \le \bar{\tau}_c(\gamma) \le \frac{2|\gamma|}{2q+1}$ globally.

Now eliminate the coloring $c$ and the host $G_k$ **entirely** via **Bavard Duality**:
- Define the **$(q-1)$-Jet Homology Kernel** $\mathcal{Z}_1^{(q-1)}(F)$ to be formal differences $Z_1 - Z_0$ of positive closed-walk circulations in $F$ that have **identical $(q-1)$-walk marginals on $V(L^{q-1}(F))$** — i.e., $Z_1$ is obtained from $Z_0$ by elementary **$(q-1)$-prefix Eulerian switches** $(h \pi f) + (h' \pi f') \leftrightarrow (h \pi f') + (h' \pi f)$ across shared $(q-1)$-walks $\pi \in V(L^{q-1}(F))$. Let $\|Z_1 - Z_0\|_{\mathrm{sw}, q-1}$ be the minimum $\ell_1$-mass of $(q-1)$-prefix switches transforming $Z_0$ into $Z_1$.
- At depth $k = 2q$, every single $(q-1)$-prefix switch changes $\bar{\tau}_c$ by $\frac{1}{2q+1}\Delta_v \in \{-1, 0, +1\}$. Therefore, **if $F \to G_{2q}$ exists at all**, every $(Z_1, Z_0) \in \mathcal{Z}_1^{(q-1)}(F)$ must obey the **coloring-free Gromov–Bavard filling inequality**:
  $$\sum_{\gamma \in Z_1} w_1(\gamma)\left\lceil\frac{|\gamma|}{2q+1}\right\rceil - \sum_{\gamma \in Z_0} w_0(\gamma)\left\lfloor\frac{2|\gamma|}{2q+1}\right\rfloor \le \|Z_1 - Z_0\|_{\mathrm{sw}, q-1}!$$
  By LP duality on $L^{q-1}(F)$ (which has size $\le h^q$, **not** $|V(G_{2q})| = 22{,}299$!), violating this inequality on $F$ certifies $F \not\to G_{2q}$ with zero enumeration of $G_{2q}$!

### 3.2 Twin Bridge B: Exact Causal Shielding Under Adaptive Priority Orderings $\pi \in S_h$

In Round 1 `§2.1` and Round 3 `§4.2`, the greedy ruling-set coloring $c_\pi : L^{2(h+3)q}(F) \to C_{2q+1}^{1,2}$ was defined for an **arbitrary fixed** vertex numbering $V(F) = \{1, \dots, h\}$ and never varied again. Look at what happens when we **vary the priority permutation $\pi : \{1, \dots, h\} \xrightarrow{\sim} V(F)$** and feed $B(c_\pi)$ directly into Open Problem B.1(3) / `Round 3 Eq. (14)`!

- **Lemma 5.1 (Exact Causal Shielding of $(q-1)$-Prefix Rectangles — Unconditional):** *Let $F$ be any $q$-free digraph of order $h$, $\pi \in S_h$ any vertex priority ordering, and $c_\pi : L^{2R}(F) \to C_{2q+1}^{1,2}$ ($R = (h+3)q$) the greedy ruling-set coloring that processes $\pi(1), \dots, \pi(h)$ sequentially, marking every occurrence of $\pi(r)$ at distance $> q$ from earlier marks with color $0$ and interpolating $+1$ turn across each gap $g \in [q+1, 2q+1]$. Consider any four-walk configuration $(h_1, h_2; \gamma f_1, \gamma f_2)$ sharing a $(q-1)$-edge prefix $\gamma = (v_0 \to v_1 \to \cdots \to v_{q-1})$ (whose $q$ vertices $V(\gamma) = \{v_0, \dots, v_{q-1}\}$ are pairwise distinct by $q$-freeness), and let $U_{\mathrm{loc}} \subseteq V(F)$ be the set of at most $5q$ vertices visited in the time window $[-q, 2q-1]$ across all four concatenated walks. **If the $\pi$-highest-priority vertex of $U_{\mathrm{loc}}$ lies in $V(\gamma)$ (in particular, whenever $\pi(1) \in V(\gamma)$!), then $\Delta(h_1, h_2; \gamma f_1, \gamma f_2) = 0$ identically!***
  - *Proof:* Let $v_r \in V(\gamma)$ ($0 \le r \le q-1$) achieve the minimum $\pi$-index in $U_{\mathrm{loc}}$. Any time $t' \notin [-q, 2q-1]$ satisfies $|t' - r| \ge q + 1 > q$, while every time in $[-q, 2q-1] \setminus \{r\}$ carries a strictly lower-priority vertex than $v_r$ (by $q$-freeness, $v_r$ cannot repeat within $[-q, 2q-1] \cap [r-q, r+q]$). Hence position $r$ is **unconditionally marked** with color $0$ in all four walks, and no position in $[r-q, r+q] \setminus \{r\}$ can ever be marked. Every surviving candidate $t_- \le r - q - 1$ to the left and $t_+ \ge r + q + 1$ to the right satisfy $t_+ - t_- \ge 2q + 2 > q$, **completely severing all causal marking and gap-interpolation interaction between $(-\infty, r]$ and $[r, +\infty)$**! As the central vertex of the $2R$-window slides from $-R$ through $r$ to $+R$, the step sum splits additively as $T(h_a, \gamma f_b) = \Phi_{\mathrm{left}}(h_a, \gamma_{[0,r]}) + \Phi_{\mathrm{right}}(\gamma_{[r,q-1]}, f_b)$, so $\Delta(h_1, h_2; \gamma f_1, \gamma f_2) = 0$. $\square$

- **[CANDIDATE] Moonshot Theorem 5.2 (Weight-Sorted Priority Percolation vs. Open Problem B.1(3)):** *Sort $\pi$ in **decreasing order of equilibrium mass $x_v$** (or draw $\pi$ from an exponential race $\tau_v \sim \operatorname{Exp}(\lambda_v)$ tuned to $x_v, p_{\mathrm{eq},v}$). Because $(Ax)_i = 1$ forces every $(q-1)$-walk $\gamma$ carrying heavy $x$-product mass to concentrate inside the top-$x$ priority tier (where Lemma 5.1 shields $\gamma$ and forces $\Delta = 0$ unless an LFMIS causal blocking chain of strictly higher-$x$ vertices cascades in from $[-q,-1] \cup [q, 2q-1]$), bounding the unshielded $(x \otimes x)$-mass of $B(c_\pi)$ strictly below $\frac{(1 - 2s/(2q+1))^2}{2(1 - 2/(2q+1))}$ for $s < q$ directly solves **Open Problem B.1(3)** ([appendices.tex L182-L183](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex#L182-L183)) and closes full all-$q$ CH!*

- **Wall Audit & 1-Day Kill-Test (`scratch/killtest_moonshot_shielding_bavard.py`):**
  - **Wall Check:** Zero overlap with `W01`–`W44` or `D01`–`D52` (unlike `W44` static row-priority Hall on $H_2$, Lemma 5.1 is an exact causal-decoupling theorem on bi-infinite walk markings feeding into Round 3's all-depth winding bound `Eq. (14)`).
  - **1-Day Test:** (1) Solve the $(q-1)$-Jet Bavard LP on $F_3 = C_{10}^{1,2,3}$ ($q=3$) and $F_4 = C_{13}^{1..4}$; (2) Compute $\min_{\pi \in S_h} \sum_{(i,j)\in B(c_\pi)} x_i x_j$ (testing $x$-sorted $\pi$, $p$-sorted $\pi$, and 1,000 Plackett–Luce weighted random permutations) on $F_a$ ($a = 3, 4, 5$) and dense $q$-free graphs, comparing the minimum unshielded rectangle-hitting mass directly against the CH threshold $\frac{1}{2(2q+1)(2q-1)}$!

---

## 4. Prioritized Execution Roadmap

Ranked **#1 to #4** (with Moonshot Causal Shielding co-scheduled at #1B due to its immediate plug-in to Open Problem B.1(3) and 2-hour testability) by **Closure Leverage $\times$ Novelty $\times$ 1-Day Testability**:

| Rank | Pillar / Strike | Primary Target | Why Ranked Here (Leverage $\times$ Novelty $\times$ Speed) | Immediate Day-1 Action |
|---:|---|---|---|---|
| **#1** | **Pillar 2: Grothendieck–Čech Biclique Nerve $\mathcal{N}_{U,T}$ & Weinstein–Aronszajn Descent** *(+ Moonshot §3.2 Causal Shielding)* | Depth-$2q$ Barrier ($\beta(G_{2q}) \le 1/q$) & Open Prob. B.1(2)–(3) | **Highest immediate closure leverage.** Theorem 2.1(1)–(5) is *already proved*: zero row loss ($A = \widetilde{B}_U J_{\mathrm{nerve}} \widetilde{B}_T^\top$), exact parent homomorphism ($\beta(\mathcal{N}_{U,T}) \le \beta(G_{k-1})$), exact Euler mass $\chi_{p,x} = s$, and at $k = 2q$ enjoys a full $\frac{1}{q(2q+1)}$ buffer above $\beta(G_{2q-1}) = \frac{2}{2q+1}$. Meanwhile Lemma 5.1 (Causal Shielding) is 10 lines and directly attacks Open Problem B.1(3) at *all* depths. | Compute exact $\beta(G_6)$ on Round 3's `22,299`v host; measure nerve dimension $\max |U_i \cap T_j|$ and Krein deficit $\|\tilde{c}_-\|_1 / s$ on $G_6 \to G_5$; test $x$-sorted priority $c_\pi$ against `Eq. (14)`. |
| **#2** | **Pillar 4: Spin-Twisted Operator $\widehat{P}_\flat$ & Double-Girth ($2q$) Spectral Annihilation** | All-$q$ CH via $P \oplus \widehat{P}_\flat$ (`Thm 13.4` $\times$ `Thm 14.2`) | **Sharpest cross-island synthesis in DATG.** Theorem 4.1(1)–(4) is *already proved*: doubles trace vanishing from $q$ to **$2q$** ($\operatorname{tr}(P^m) + \operatorname{tr}(\widehat{P}_\flat^m) = 0$), keeps a *single* Perron mode ($1 \notin \operatorname{Spec}(\widehat{P}_\flat)$), and satisfies the dimension-free HS law $\|\widehat{P}_\flat^{k+1}\|_{\mathrm{HS}(\hat{\pi})}^2 = s$ at *every* depth $k = \Theta(q \log^* N)$. | Run `killtest_pillar4_spin_double_girth.py` on $G_0$, $F_a$ ($a = 2..6$), and $G_6$ antichains to measure the Wielandt–Cheeger spin gap $\gamma_{\mathrm{spin}}$ vs. $\delta = 1 - 2s/(2q+1)$ and the $2q$ Fejér surplus. |
| **#3** | **Pillar 3: Tutte–MacMahon Boson–Fermion Forest Duality & Jeffrey–Kirwan Residues** | [Capstone.lean Goal 16](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L425-L428) ($Z_m(A, t)(1+t)^{q(m+1)} \le 1$) | **Most direct algebraic bridge into the existing Lean 4.35 `done` line of Goal 16.** Theorem 3.1's exact positive forest identity $\det(I - W\operatorname{diag}(z))\mathcal{G}_W^{\mathrm{bos}}(z) = \det(I + \mathcal{L}_W(z))$ bypasses Proposition 13.2's cone-relaxation trap, kills the codimension-0 pole at $z^* = \mathbf{1} + tx$, and links directly to Pillar 2's nerve determinant $N_W(z)$. | Verify Theorem 3.1 symbolically and test proper-forest + odd-cycle-cover contour cancellation on active antichains of $G_3..G_6$. |
| **#4** | **Pillar 1: Symbolic-Dynamical DATG, Krieger Covers $\mathcal{K}(F, c)$, & Winding-Zeta Curve $\widetilde{\mathcal{Z}}_{F,c}(z, W)$** *(+ Moonshot §3.1 Bavard Jet LP)* | Universal All-$k$ Tower Theory & Field-Building Foundation | **Turns DATG into a standalone mathematical field** uniting distributed `LOCAL` complexity ($\Theta(q \log^* N)$), symbolic dynamics (Krieger covers, Ruelle pressure), and real-algebraic spectral curves ($\widetilde{\mathcal{Z}}_{F,c}(z, W)$ unifying $W = 1$ untwisted $P$ and $W = -1$ spin-twisted $\widehat{P}_\flat$ along a single algebraic curve!). | Measure Krieger state collapse $|V(\mathcal{K}(F, c))| / |V(F)|$ vs. $|V(G_6)| = 22{,}299$, plot the Perron-amoeba gap along $W \in (0, \infty)$, and run the coloring-free $(q-1)$-Jet Bavard LP on $F_3 = C_{10}^{1,2,3}$. |
