# Wave 12 Slot 1A: Disproof of Unrestricted $\pi$-Weighted Sinkhorn (`Conj B6`, $q \ge 4$), Universal Fixed-Marginal No-Go, Exact Gibbs–Perron Repair (`Conj B6-PF`), Non-Abelian Cayley & $\delta^+ \ge 2$ All-$\beta$ Closures, and Non-Stationary / $k$-Periodic Variational Mixing

**Slot:** Wave 12 Slot 1A (XHigh Neon — Target 1, Angle A)  
**Target:** $\pi$-Weighted Sinkhorn Conjecture `Conj B6` ([`wave11_slot8_binary_resolvent_sinkhorn/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot8_binary_resolvent_sinkhorn/report.md), `V57`, `D57`) and $k$-Periodic Non-Stationary Variational Mixing ([`wave11_slot6_walk_hypergraph_pbk/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot6_walk_hypergraph_pbk/report.md), `V55`, `D55`; [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md))  
**Standalone Verification:** [verify_t1a_sinkhorn_nonstat.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t1a_sinkhorn_nonstat_time/verify_t1a_sinkhorn_nonstat.py) — verified under `python -u -B -W error` with `np.seterr(all="raise")` (**`EXIT=0`, `0` warnings, `13.54s`**).

---

## Executive Scorecard

| Item | Statement / Result | Status | Sharp Mathematical Outcome |
| :--- | :--- | :---: | :--- |
| **Thm 1A** | Refutation of Unrestricted $\pi$-Weighted `Conj B6` ($\Phi_{\mathrm{Sink}}(D, \pi; \beta) \ge B_{q, d}(\beta)$) for ALL $q \ge 4$ | **`[DISPROVED]`** | Explicit strongly connected $2k$-out-regular $\mathrm{QFree}(q)$ family $L_{q, k}$ ($n = 2(q+1)k$, $d = 2k$) with exact closed-form rational stationary law $p^{(k)}$. **Zero-float exact integer certificate** at $k = 4$ ($D = 26,244$, 82-bit strict margin) proves $H(\pi(L_{q, 4})) < \log(8q + 1) = B_{q, 8}(0)$ for **ALL $q \ge 5$** (`48v` at $q=5$: `-0.002163` at $\beta=0$, `-0.013016` at $\beta=0.2$). Full-matrix Sinkhorn disproves **$q = 4$** at $\beta = 0.4$ on **$L_{4, 7}$ (`70v`, `-0.000802`)** and $L_{4, 8}$ (`80v`, `-0.002917`). Exact continuum ODE yields $\Delta_* = 0.2190173 > \log(6/5)$ and $\lim_{m\to\infty} m D_{\mathrm{KL}} = \frac{1}{4}$ (pinpointing $q = 4$ as the exact phase boundary and explaining the $+\frac{1}{12m}$ buffer at $q = 3$). |
| **Thm 1B** | Universal Fixed-Marginal No-Go Theorem on $d$-Out-Regular Digraphs | **`[PROVED]`** | For every strongly connected $d$-out-regular digraph $D$ and every $x \in \Delta_n$ ($x > 0$), $c_1^{\mathrm{Osb}}(D, x) \le d$ with equality **iff $x = \pi$** (6-line Dirichlet-energy proof). Combined with Thm 1A, **NO $\beta$-independent marginal $x \in \Delta_n$** ($\mathrm{Unif}$, $\pi_{\mathrm{RW}}$, $\pi_{\mathrm{ME}}$, $A^{-1}\mathbf{1}/s$, $x^{\mathrm{Osb}}$, $\pi_{\mathrm{rev}}$, $\sqrt{\pi\odot\pi_{\mathrm{rev}}}$) can satisfy $\Phi_{\mathrm{Sink}}(D, x; \beta) \ge B_{q, d}(\beta)$ for all $\beta \ge 0$ on $L_{5, 4}$ or $L_{4, 8}$. |
| **Thm 1C** | Exact Gibbs–Perron Sinkhorn Variational Identity & Canonical Repair `Conj B6-PF` | **`[PROVED]`** | Proves $\Phi_{\mathrm{Sink}}^{\max}(D; \beta) := \max_{x \in \Delta_n} \Phi_{\mathrm{Sink}}(D, x; \beta) = \log\rho(K(\beta))$ ($K_{ij}(\beta) = e^{-\beta d_D(i, j)}$), uniquely attained at the $\beta$-interpolating Gibbs–Parry marginal $x^*(\beta) = a(\beta)\odot b(\beta)$, with exact KL remainder, Matrix Abel Summation $K(\beta) = (1 - e^{-\beta})\sum_{m \ge 0} e^{-m\beta} B_m$, exact thermodynamic conservation $\int_0^\infty \sum S^*_{ij} d_D\,d\beta = \log n$, and exact interpolation between **Literal All-$q$ `CH(q)`** ($\beta = 0$: $\rho(J) = n \ge qd + 1$) and **Stationary SNC** ($\beta \to \infty$, $O(e^{-2\beta})$ on $d$-out-regular digraphs). Survives **`20/20`** adversarial walls (`L_{q,k}`, `D42`, `W43 §§2–5`, `W34`, `W40`, `C_5[C_5]`, `F_3[F_3]`) + **`368`** irregular SA moves with **`0` violations**. |
| **Thm 2A** | All-$q$, All-$\beta$ Closure of **ALL Finite Cayley Digraphs (Abelian & Non-Abelian)** via Hamidoune Atoms | **`[PROVED]`** | Strictly generalizes Wave 11 Slot 8 Thm B4 from finite Abelian groups to **ALL finite groups $G$** (plus all $\kappa = d$ vertex-transitive digraphs): proves $|B_m^+(e)| \ge \min(m, q)\, d + 1$ ($\forall m \ge 0$) and $\Phi_{\mathrm{Sink}}(\mathrm{Cay}(G, S); \beta) = \Phi_{\mathrm{Sink}}^{\max} \ge B_{q, d}(\beta)$ ($\forall \beta \ge 0$) via Hamidoune atom subgroup + submodularity + non-Abelian pigeonhole coset filling ($A_H S_1 = H S_1$, no normality needed) + Lagrange divisibility ($r \ge qt + 1$) + Abel summation. Verified on **`4,880`** non-Abelian Cayley `QFree(2..4)` graphs across **11 groups** ($A_4, \mathrm{Dic}_{3,4,6}, D_7, \mathbb{Z}_7\rtimes\mathbb{Z}_3, S_4, \mathrm{Heis}_3, \mathbb{Z}_{13}\rtimes\mathbb{Z}_3, \mathbb{Z}_{11}\rtimes\mathbb{Z}_5, A_5$) + explicit Case-2 non-normal subgroup witness $H = \mathbb{Z}_5 \le \mathbb{Z}_{11}\rtimes\mathbb{Z}_5$ (`0` violations). |
| **Thm 2B** | Out-Clone Homomorphism Deficit Lemma & 100% Self-Contained All-$q$, All-$\beta$ `Conj B6-PF` Closure for **ALL $\delta^+(D) \ge 2$** | **`[PROVED]`** | Proves the 5-line **Out-Clone Homomorphism Lemma** ($|V(\widetilde{H})| = |V(H)| + \sum (d - d_H^+)_+$ with $\widetilde{H} \to H$ a digraph homomorphism) and uses it in a completely self-contained simultaneous induction to prove **BOTH** `CH(q)` for $d = 2$ ($|V| \ge 2q+1$) **AND** pointwise $|B_m^+(v)| \ge 2\min(m, q) + 1$ at **every** vertex $v$ of **every** arbitrarily irregular, non-Eulerian $\delta^+(D) \ge 2$ $\mathrm{QFree}(q)$ digraph (strictly generalizing `P42` and `P43` beyond $2$-regularity!). Collatz–Wielandt immediately closes **all-$\beta$ `Conj B6-PF`** ($\log\rho(K(\beta)) \ge B_{q, 2}(\beta)$). Verified on `494` MCMC $2$-reg & irregular $\delta^+ \ge 2$ graphs (`0` viols). Sharp $5\times 5$ matrix witness (`-0.102850`) proves row/col sum $\ge M$ does NOT alone force unweighted $\Phi_{\mathrm{Sink}}(K, \mathrm{Unif}) \ge \log M$. |
| **Thm 3A–3C** | Non-Stationary / $k$-Periodic & Reversed-Branching Variational Mixing ($H_\beta(T \mid X_0, X_T) \equiv 0$) | **`[PROVED]`** | Proves the exact **Non-Stationary Variational Master Formula** (**Thm 3A**), **$q$-Permutation-Transportable Closure** $K^{(m)} = P\sigma_2\cdots\sigma_m$ (**Thm 3B**, achieving exact `0.0000` ambiguity and zero KL remainder on ALL $C_n^{1..d}$ [$n \ge qd+1$], ALL `W19` graphs $C_5^{1,2}, C_7^{1,2}, C_9^{1,2}, C_{10}^{1,2,3}$, blowups $C_n^{1..d}[\overline{K}_r]$, and non-Abelian `Dic_3`), and **Irregular Reversed-Branching Closure** $K^{(m)} = P_{m-1}\cdots P_1 P$ (**Thm 3C**, putting full-entropy $P$ **last** to keep $H(X_m \mid X_0) \ge \log d_{\mathrm{geom}}(\pi)$ on arbitrarily irregular graphs; verified on a 15v non-Eulerian 15-TT witness with `H_T: 0.0558 -> 0.000000`). |
| **Prop 3D** | Exact TT-Base Equivalence & Permutation-Transport Obstruction | **`[OBSTRUCTED]`** | On $d$-regular $\mathrm{QFree}(2)$, $A\sigma \cap A = \emptyset \iff \sigma \subseteq A \setminus \operatorname{supp}(A^\top A)$ (non-TT-base 1-factor). Fails strictly whenever $\exists v$ violating $\mathrm{HallOut}(v)$ (`W40` $T_{11}^{\mathrm{obs}}$ has only `2 < 11` clean arcs; `W34` $W_4^{(3)}$ and `C15^{1,2,4,8}` also obstructed), proving single-permutation transport cannot close all regular graphs without branching or time-reversal. |
| **Open 1–2** | Unrestricted All-$q$ **`Conj B6-PF`** ($\log\rho(K(\beta)) \ge B_{q, d}(\beta)$) & Scoped $\pi$-Weighted `Conj B6` ($q \in \{2, 3\}$ and $d$-regular `QFree(q)`) | **`[OPEN]`** | **`0` violations** across all `4,880` non-Abelian Cayley graphs, `20/20` wall benchmarks, `494` $\delta^+ \ge 2$ graphs, and `368` irregular SA moves. Both imply Literal Unrestricted All-$q$ `CH(q)` ($\beta = 0$) and Stationary SNC ($\beta \to \infty$). |

---

## Part I: Stage 1 Disproof of Unrestricted `Conj B6`, Fixed-Marginal No-Go, and Exact Gibbs–Perron Repair

### 1.1 Exact Closed-Form Refutation of `Conj B6` for All $q \ge 4$ (`[DISPROVED]`)

Recall Wave 11 Slot 8's Conjecture B6 ([`wave11_slot8_binary_resolvent_sinkhorn/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot8_binary_resolvent_sinkhorn/report.md)): for every strongly connected $\mathrm{QFree}(q)$ digraph $D$ with $\delta^+(D) \ge d$ and simple random walk stationary distribution $\pi$ ($\pi^\top P = \pi^\top$), $\Phi_{\mathrm{Sink}}(D, \pi; \beta) \ge B_{q, d}(\beta) := \log\bigl(1 + d\sum_{m=1}^q e^{-m\beta}\bigr)$ for all $\beta \ge 0$. At $\beta = 0$, $\Phi_{\mathrm{Sink}}(D, \pi; 0) = H(\pi) = \log n - D_{\mathrm{KL}}(\pi \| \mathrm{Unif}_n)$, so any strongly connected $\mathrm{QFree}(q)$ digraph with $D_{\mathrm{KL}}(\pi \| \mathrm{Unif}_n) > \log\frac{n}{qd + 1}$ refutes `Conj B6` already at $\beta = 0$.

#### Construction of the $2k$-Out-Regular Layered Cascade $L_{q, k}$

For integers $q \ge 2$ and $k \ge 1$, set $h := q + 1$, $N := 2k$, and vertex set $V(L_{q, k}) := \mathbb{Z}_h \times \{0, 1, \dots, 2k - 1\}$ of order $n = 2(q + 1)k$. For every layer $a \in \mathbb{Z}_h$ and rank $i \in \{0, \dots, 2k - 1\}$, define the out-neighborhood of $(a, i)$ as:
- **Lower half ($0 \le i \le k - 1$):** arcs $(a, i) \to (a, j)$ and $(a, i) \to (a + 1, j)$ for every $j \in \{k, k + 1, \dots, 2k - 1\}$ ($2k$ arcs).
- **Upper half ($k \le i \le 2k - 1$):**
  - intra-layer and cross-layer arcs $(a, i) \to (a, j)$ and $(a, i) \to (a + 1, j)$ for every $j \in \{i + 1, \dots, 2k - 1\}$ ($2(2k - 1 - i)$ arcs), and
  - cross-layer arcs $(a, i) \to (a + 1, j)$ for every $j \in \{2k - 1 - i, \dots, i\}$ ($2i - 2k + 2$ arcs).

**Elementary structural properties:**
1. **$2k$-Out-Regularity:** Every vertex has out-degree exactly $d = 2k$ (for $i \ge k$: $2(2k - 1 - i) + (2i - 2k + 2) = 2k$).
2. **$\mathrm{QFree}(q)$:** Every intra-layer arc $(a, i) \to (a, j)$ strictly increases rank ($i < j$), so no directed cycle stays within a single layer. Every cross-layer arc advances the cyclic layer coordinate $a \in \mathbb{Z}_{q+1}$ by $+1$, so every directed cycle wraps around $\mathbb{Z}_{q+1}$ and has length $\ge q + 1$.
3. **Strong Connectivity:** From $(a, 2k - 1)$ all vertices of layer $a + 1$ are reachable in 1 step; from any $(a, i)$, rank $(2k - 1)$ in layer $a + 1$ is reachable in 1 step; iterating around $\mathbb{Z}_{q+1}$ reaches all vertices.

#### Theorem 1A (Exact Closed-Form Refutation of `Conj B6` for All $q \ge 4$) `[DISPROVED]`

1. **Exact Closed-Form Rational Stationary Distribution:** By $\mathbb{Z}_{q+1}$ rotational symmetry, the unique stationary distribution of the simple random walk on $L_{q, k}$ is $\pi(a, j) = \frac{1}{q + 1} p_j^{(k)}$, where
   $$p_j^{(k)} \;=\; \begin{cases} \dfrac{1}{k}\left(1 - \left(\dfrac{2k}{2k + 1}\right)^{\!j+1}\right), & 0 \le j \le k - 1, \\[10pt] \dfrac{2}{2k + 1}\left(\dfrac{2k}{2k + 1}\right)^{\!2k - 1 - j}, & k \le j \le 2k - 1. \end{cases} \tag{1.1}$$
2. **Zero-Float Exact Integer Refutation for ALL $q \ge 5$ at $\beta = 0$:** At $k = 4$ ($d = 8$, $n = 8(q + 1)$, minimal order $n = 48$ at $q = 5$), the exact rational probabilities $p_j^{(4)} = N_j / D$ have common denominator $D = 4 \cdot 9^4 = 26,244$ and numerators
   $$(N_0, \dots, N_7) \;=\; (729,\; 1377,\; 1953,\; 2465,\; 4096,\; 4608,\; 5184,\; 5832), \qquad \sum_{j=0}^7 N_j = 26244,$$
   satisfying the strict arbitrary-precision integer inequality (with an exact **82-bit** margin):
   $$6^D \cdot D^D \;<\; 41^D \cdot \prod_{j=0}^7 N_j^{N_j}. \tag{1.2}$$
   Taking logarithms and using $\frac{8(q+1)}{8q+1} = 1 + \frac{7}{8q+1} \le \frac{48}{41}$ for all $q \ge 5$ proves unconditionally:
   $$\Phi_{\mathrm{Sink}}(L_{q, 4}, \pi; 0) \;=\; H\bigl(\pi(L_{q, 4})\bigr) \;<\; \log(8q + 1) \;=\; B_{q, 8}(0) \qquad (\forall q \ge 5).$$
3. **Exact Continuum ODE Limit:** As $k \to \infty$ ($s = j / (2k) \in [0, 1]$), $2k\, p_{\lfloor 2ks \rfloor}^{(k)} \to p_\infty(s)$ solving $F'(s) = 1 + F(s)$ on $[\frac{1}{2}, 1]$ and $p_\infty(s) = 1 - F(1 - s)$ on $[0, \frac{1}{2}]$, namely
   $$p_\infty(s) \;=\; \begin{cases} 2(1 - e^{-s}), & s \in [0, \frac{1}{2}], \\ 2 e^{s - 1}, & s \in [\frac{1}{2}, 1], \end{cases} \qquad \Delta_* := \int_0^1 p_\infty(s)\log p_\infty(s)\,ds = 0.2190173... > 0.1823216... = \log\frac{6}{5}.$$
   More generally, for the $m$-jump generalization on $h = qm + 1$ layers, the continuous limit satisfies $p_m(s) = (1 + \frac{1}{m})e^{(s-1)/m}$ on $[\frac{1}{m+1}, 1]$ and $(m+1)(1 - e^{-s})$ on $[0, \frac{1}{m+1}]$, giving $\lim_{m\to\infty} m\, D_{\mathrm{KL}}(p_m \| \mathrm{Unif}) = \frac{1}{2} - \frac{1}{4} = \frac{1}{4}$ — matching $\log(1 + \frac{1}{qm}) \sim \frac{1}{qm}$ at the exact critical threshold $q = 4$ (while leaving a strict $+\frac{1}{12m}$ buffer at $q = 3$).
4. **Finite Refutation of $q = 4$ at $\beta = 0.4$:** Full-matrix Sinkhorn scaling on $L_{4, 7}$ ($70$v, $14$-out-regular, $\mathrm{QFree}(4)$) and $L_{4, 8}$ ($80$v, $16$-out-regular, $\mathrm{QFree}(4)$) gives strict violations at $\beta = 0.4$:
   $$\Phi_{\mathrm{Sink}}(L_{4, 7}, \pi; 0.4) - B_{4, 14}(0.4) \;=\; \mathbf{-0.000802} \;<\; 0, \qquad \Phi_{\mathrm{Sink}}(L_{4, 8}, \pi; 0.4) - B_{4, 16}(0.4) \;=\; \mathbf{-0.002917} \;<\; 0.$$
   *(At $q = 4$, $L_{4, 7}$ has $\Phi_\pi(0) - B_{4,14}(0) = +0.02273 > 0$, but its elevated average distance $-\Phi'_\pi(0) > -B'_{4, 14}(0)$ drives $\Phi_\pi(\beta) - B_{4, 14}(\beta)$ strictly negative for $\beta \in [0.35, 0.55]$.)*

*Proof of (1)–(2).* Let $F_j := \sum_{r=0}^j p_r^{(k)}$ with $F_{-1} := 0$. In the quotient Markov chain on $\{0, \dots, 2k-1\}$:
- For any $j \in \{k, \dots, 2k - 1\}$, every $i < j$ transitions to $j$ with probability $\frac{2}{2k}$ and every $i \ge j$ transitions to $j$ with probability $\frac{1}{2k}$, so the balance equation reads
  $$p_j = \frac{1}{2k}\left(2\sum_{i=0}^{j-1} p_i + \sum_{i=j}^{2k-1} p_i\right) = \frac{1}{2k}(1 + F_{j-1}) \implies 1 + F_j = \left(1 + \frac{1}{2k}\right)(1 + F_{j-1}).$$
  Solving backward from the terminal condition $1 + F_{2k - 1} = 2$ gives $1 + F_j = 2\bigl(\frac{2k}{2k+1}\bigr)^{2k - 1 - j}$ and $p_j = F_j - F_{j-1} = \frac{2}{2k+1}\bigl(\frac{2k}{2k+1}\bigr)^{2k - 1 - j}$ for all $k \le j \le 2k - 1$.
- For any $j \in \{0, \dots, k - 1\}$, ONLY states $i \in \{2k - 1 - j, \dots, 2k - 1\}$ transition to $j$ (each with probability $\frac{1}{2k}$), so
  $$p_j = \frac{1}{2k}\sum_{i = 2k - 1 - j}^{2k - 1} p_i = \frac{1}{2k}\bigl(1 - F_{2k - 2 - j}\bigr) = \frac{1}{2k}\left(2 - 2\left(\frac{2k}{2k+1}\right)^{\!j+1}\right) = \frac{1}{k}\left(1 - \left(\frac{2k}{2k+1}\right)^{\!j+1}\right).$$
- Summing $\sum_{j=0}^{k-1} p_j = 1 - \frac{1}{k}\sum_{r=1}^k (\frac{2k}{2k+1})^r = 1 - 2\bigl(1 - (\frac{2k}{2k+1})^k\bigr) = 2(\frac{2k}{2k+1})^k - 1 = F_{k-1}$ confirms exact normalization $\sum_{j=0}^{2k-1} p_j = 1$.
- For (2), $H(\pi(L_{q, 4})) - \log(8q + 1) = \log\frac{8(q+1)}{8q+1} - \sum_{j=0}^7 \frac{N_j}{D}\log\frac{8 N_j}{D} \le \log\frac{48}{41} - \sum_{j=0}^7 \frac{N_j}{D}\log\frac{8 N_j}{D} = \frac{1}{D}\log\frac{6^D D^D}{41^D \prod_{j=0}^7 N_j^{N_j}} < 0$ by `(1.2)`. $\blacksquare$

| Witness Graph | $n$ | $q$ | $d$ | $\beta = 0$ (`H(\pi) - log(qd+1)`) | $\beta = 0.2$ | $\beta = 0.4$ | $\beta = 2.0$ | Verdict |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| $L_{5, 4}$ | 48 | 5 | 8 | **`-0.002163`** | **`-0.013016`** | **`-0.010953`** | `+0.01181` | **DISPROVED ($\beta = 0$ & $\beta > 0$)** |
| $L_{5, 6}$ | 72 | 5 | 12 | **`-0.011560`** | **`-0.023033`** | **`-0.020534`** | `+0.01291` | **DISPROVED ($\beta = 0$ & $\beta > 0$)** |
| $L_{4, 7}$ | 70 | 4 | 14 | `+0.02273` | `+0.00462` | **`-0.000802`** | `+0.01302` | **DISPROVED ($\beta = 0.4$)** |
| $L_{4, 8}$ | 80 | 4 | 16 | `+0.02079` | `+0.00291` | **`-0.002917`** | `+0.01338` | **DISPROVED ($\beta = 0.4$)** |

---

### 1.2 Universal Fixed-Marginal No-Go Theorem (`[PROVED]`)

A natural question after Theorem 1A is whether replacing the simple-RW marginal $\pi$ by another canonical $\beta$-independent target marginal $x \in \Delta_n$ (e.g., max-entropy Parry $\pi_{\mathrm{ME}}$, Perron equalizer $x_0 = A^{-1}\mathbf{1}/s$, Osborne row-sum marginal $x^{\mathrm{Osb}}$, reverse-RW $\pi_{\mathrm{rev}}$, or geometric blend $\sqrt{\pi \odot \pi_{\mathrm{rev}}}$) salvages $\Phi_{\mathrm{Sink}}(D, x; \beta) \ge B_{q, d}(\beta)$. The next 6-line theorem rules out **every** $\beta$-independent marginal simultaneously.

#### Theorem 1B (Uniqueness of $\pi$ at Large $\beta$ & Universal Fixed-Marginal No-Go) `[PROVED — LEAN-READY]`

1. **Exact Large-$\beta$ Optimality of $\pi$:** Let $D = (V, A)$ be ANY strongly connected $d$-out-regular digraph with simple random walk $P = \frac{1}{d} A$ and stationary distribution $\pi$ ($\pi^\top P = \pi^\top$). Then for **every** strictly positive target marginal $x \in \Delta_n$,
   $$c_1^{\mathrm{Osb}}(D, x) \;:=\; \min_{\theta \in \mathbb{R}^n} \sum_{(i, j) \in A} \sqrt{x_i x_j}\, e^{\theta_i - \theta_j} \;\le\; d, \tag{1.3}$$
   with equality **if and only if $x = \pi$**.
2. **Universal Fixed-Marginal No-Go Corollary:** On $L_{5, 4}$ ($48$v, $\mathrm{QFree}(5)$) and $L_{4, 8}$ ($80$v, $\mathrm{QFree}(4)$), **NO $\beta$-independent target marginal $x \in \Delta_n$** satisfies $\Phi_{\mathrm{Sink}}(D, x; \beta) \ge B_{q, d}(\beta)$ for all $\beta \ge 0$:
   - if $x \ne \pi$, then $c_1^{\mathrm{Osb}}(D, x) < d$, so $\Phi_{\mathrm{Sink}}(D, x; \beta) < B_{q, d}(\beta)$ for all sufficiently large $\beta$;
   - if $x = \pi$, then $\Phi_{\mathrm{Sink}}(D, \pi; \beta) < B_{q, d}(\beta)$ at $\beta \in \{0, 0.2, 0.4\}$ ($L_{5, 4}$) and $\beta = 0.4$ ($L_{4, 8}$).

*Proof.* Set $y_i := \sqrt{x_i / \pi_i} > 0$, so $\sum_{i=1}^n \pi_i y_i^2 = \sum_{i=1}^n x_i = 1$. Evaluate the Osborne objective at the explicit test gauge $\theta_i := \frac{1}{2}\log \pi_i$:
$$\begin{aligned}
c_1^{\mathrm{Osb}}(D, x) \;\le\; \sum_{(i, j) \in A} \sqrt{x_i x_j}\,\sqrt{\frac{\pi_i}{\pi_j}} &= \sum_{(i, j) \in A} \pi_i\, y_i y_j \;=\; d \sum_{i, j = 1}^n \pi_i P_{ij}\, y_i y_j \\
&= \frac{d}{2}\sum_{i, j=1}^n \pi_i P_{ij}\bigl(y_i^2 + y_j^2 - (y_i - y_j)^2\bigr) \;=\; d - \frac{d}{2}\sum_{i, j=1}^n \pi_i P_{ij}(y_i - y_j)^2 \;\le\; d,
\end{aligned}$$
where $\sum_{i,j} \pi_i P_{ij} y_i^2 = \sum_i \pi_i y_i^2 = 1$ (row-stochasticity) and $\sum_{i,j} \pi_i P_{ij} y_j^2 = \sum_j \pi_j y_j^2 = 1$ (stationarity $\pi^\top P = \pi^\top$). Equality forces $y_i = y_j$ on every arc $(i, j) \in A$; since $D$ is strongly connected, $y$ is constant, hence $y \equiv 1$ and $x = \pi$. On any $d$-out-regular digraph, $A\mathbf{1} = d\mathbf{1}$, so $\pi_{\mathrm{ME}} = \pi$ and $x_0 = A^{-1}\mathbf{1}/s = \mathrm{Unif}_n$. $\blacksquare$

| Graph | `Unif` $\min$ ($c_1$) | `pi_RW` $\min$ ($c_1$) | `pi_ME` $\min$ ($c_1$) | `x_Osb` $\min$ ($c_1$) | `pi_rev` $\min$ ($c_1$) | `geo` $\min$ ($c_1$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `C7+clone_8v` ($d=2$) | **`-0.00173`** (`1.946`) | `+0.00009` (`2.000`) | `+0.00009` (`2.000`) | `+0.00005` (`1.997`*) | **`-0.00005`** (`1.992`) | `+0.00006` (`1.998`*) |
| $L_{5, 4}$ (`48v`, $d=8$) | **`-0.03696`** (`7.095`) | **`-0.01302`** (`8.000`) | **`-0.01302`** (`8.000`) | **`-0.00020`** (`7.939`) | **`-0.00419`** (`7.696`) | **`-0.00032`** (`7.934`) |
| $L_{4, 8}$ (`80v`, $d=16$) | **`-0.06918`** (`13.898`) | **`-0.00292`** (`16.000`) | **`-0.00292`** (`16.000`) | **`-0.00063`** (`15.855`) | **`-0.01059`** (`15.205`) | **`-0.00100`** (`15.836`) |

*(*On `C7+clone_8v`, `x_Osb` and `geo` also turn strictly negative for $\beta > 6$ because $c_1 < 2$, while on $L_{5, 4}$ and $L_{4, 8}$ all 6 marginals are already negative on $\beta \in [0, 4]$.)*

---

### 1.3 Exact Gibbs–Perron Sinkhorn Variational Identity & Canonical Repair `Conj B6-PF` (`[PROVED]`)

Theorem 1B forces the exact canonical repair: optimize the target marginal $x \in \Delta_n$ dynamically with $\beta$. Remarkably, the resulting free energy collapses **identically** to the log Perron–Frobenius spectral radius of the Gibbs distance kernel $K_{ij}(\beta) := e^{-\beta d_D(i, j)}$.

#### Theorem 1C (Exact Gibbs–Perron Sinkhorn Identity & Boundary Interpolation) `[PROVED — LEAN-READY]`

Let $D = (V, A)$ be any strongly connected digraph of order $n$ with shortest-path distance matrix $d_D$, and let $K_{ij}(\beta) := e^{-\beta d_D(i, j)} > 0$ ($\beta \ge 0$). Let $\rho(\beta) := \rho(K(\beta)) > 0$ be the Perron–Frobenius eigenvalue with unique (up to reciprocal scaling) positive eigenvectors $K(\beta) b(\beta) = \rho(\beta) b(\beta)$, $K(\beta)^\top a(\beta) = \rho(\beta) a(\beta)$ normalized by $a(\beta)^\top b(\beta) = 1$. Define the **Gibbs–Parry marginal** $x^*_i(\beta) := a_i(\beta) b_i(\beta) \in \Delta_n$, Markov kernel $Q^*_{ij}(\beta) := \frac{K_{ij}(\beta) b_j(\beta)}{\rho(\beta) b_i(\beta)}$, and coupling $S^*_{ij}(\beta) := x^*_i(\beta) Q^*_{ij}(\beta) = \frac{a_i(\beta) b_j(\beta) K_{ij}(\beta)}{\rho(\beta)}$. Then:

1. **Exact Variational & KL Identity:** For **every** $x \in \Delta_n$ ($x > 0$) and **every** row-stochastic Markov kernel $Q$ with stationary law $x^\top Q = x^\top$:
   $$\log\rho\bigl(K(\beta)\bigr) \;=\; \sum_{i=1}^n x_i H(Q_{i,\cdot}) - \beta \sum_{i, j=1}^n x_i Q_{ij}\, d_D(i, j) \;+\; \sum_{i=1}^n x_i\, D_{\mathrm{KL}}\bigl(Q_{i,\cdot} \,\big\|\, Q^*_{i,\cdot}(\beta)\bigr). \tag{1.4}$$
   Consequently,
   $$\Phi_{\mathrm{Sink}}^{\max}(D; \beta) \;:=\; \max_{x \in \Delta_n} \Phi_{\mathrm{Sink}}(D, x; \beta) \;=\; \max_{\substack{x \in \Delta_n,\; Q\mathbf{1}=\mathbf{1}\\ x^\top Q = x^\top}}\!\left[\sum_{i=1}^n x_i H(Q_{i,\cdot}) - \beta\sum_{i,j=1}^n x_i Q_{ij} d_D(i, j)\right] \;=\; \log\rho\bigl(K(\beta)\bigr), \tag{1.5}$$
   uniquely attained at $x = x^*(\beta)$, where $S^*(\beta)$ is the exact Sinkhorn scaling of $K(\beta)$ for $x^*(\beta)$ with constant diagonal ratio $S^*_{ii}(\beta)/x^*_i(\beta) = 1/\rho(\beta)$.
2. **Exact Matrix Abel Summation:** Setting $u := e^{-\beta} \in (0, 1]$ and $(B_m)_{ij} := \mathbf{1}_{d_D(i, j) \le m}$ ($m$-step closed out-ball adjacency matrix),
   $$K(\beta) \;=\; (1 - u)\sum_{m=0}^\infty u^m B_m \qquad\text{vs.}\qquad e^{B_{q, d}(\beta)} \;=\; 1 + d\sum_{m=1}^q u^m \;=\; (1 - u)\sum_{m=0}^\infty u^m\bigl(\min(m, q)\, d + 1\bigr). \tag{1.6}$$
3. **Exact Thermodynamic Conservation Law:** $\beta \mapsto \Phi_{\mathrm{Sink}}^{\max}(D; \beta)$ is real-analytic, strictly decreasing, and convex on $[0, \infty)$ with $-\frac{d}{d\beta}\Phi_{\mathrm{Sink}}^{\max}(D; \beta) = \sum_{i,j} S^*_{ij}(\beta) d_D(i, j)$ and
   $$\int_0^\infty \left(\sum_{i,j=1}^n S^*_{ij}(\beta)\, d_D(i, j)\right) d\beta \;=\; \log n. \tag{1.7}$$
4. **Exact Boundary Interpolation:**
   - **$\beta = 0$:** $K(0) = J$, $x^*(0) = \mathrm{Unif}_n$, and $\Phi_{\mathrm{Sink}}^{\max}(D; 0) = \log n \ge \log(qd + 1) \iff n \ge qd + 1$ (**Literal Unrestricted All-$q$ Caccetta–Häggkvist `CH(q)`**!).
   - **$\beta \to \infty$, $O(e^{-\beta})$:** $x^*(\beta) \to \pi_{\mathrm{ME}}$ (Parry measure) and $\rho(K(\beta)) = 1 + \rho(A) u + O(u^2)$ with $\rho(A) \ge \delta^+(D) \ge d$ unconditionally (curing Kill B1 and Theorem 1B!).
   - **$\beta \to \infty$, $O(e^{-2\beta})$ on $d$-out-regular $D$:** Since $A\mathbf{1} = d\mathbf{1}$ and $\pi^\top A = d\pi^\top$, first-order eigenvalue perturbation of $A + u N_2 + O(u^2)$ gives $\rho(K(\beta)) = 1 + d u + (\pi^\top N_2 \mathbf{1}) u^2 + O(u^3)$, so
     $$\Phi_{\mathrm{Sink}}^{\max}(D; \beta) - B_{q, d}(\beta) \;=\; \left(\sum_{i=1}^n \pi_i |N_2^+(i)| - d\right) e^{-2\beta} + O(e^{-3\beta}), \tag{1.8}$$
     retaining exact **Stationary Seymour Second Neighborhood** equivalence!

*Proof.* For (1), expand the RHS of `(1.4)` using $Q^*_{ij} = K_{ij} b_j / (\rho b_i)$ and $K_{ij} = e^{-\beta d_D(i, j)}$:
$$\begin{aligned}
\sum_{i,j} x_i Q_{ij} \log\frac{Q_{ij}}{Q^*_{ij}} &= \sum_{i,j} x_i Q_{ij}\log Q_{ij} + \beta\sum_{i,j} x_i Q_{ij} d_D(i, j) + \sum_{i,j} x_i Q_{ij}(\log b_i - \log b_j) + \log\rho \\
&= -\sum_i x_i H(Q_{i,\cdot}) + \beta\sum_{i,j} x_i Q_{ij} d_D(i, j) + 0 + \log\rho,
\end{aligned}$$
where $\sum_{i,j} x_i Q_{ij}(\log b_i - \log b_j) = \sum_i x_i \log b_i - \sum_j x_j \log b_j = 0$ by stationarity $x^\top Q = x^\top$. Rearranging yields `(1.4)`. Nonnegativity of $D_{\mathrm{KL}}$ gives $\Phi_{\mathrm{Sink}}(D, x; \beta) \le \log\rho(K(\beta))$ for all $x \in \Delta_n$, with equality at $x = x^*(\beta)$ and $Q = Q^*(\beta)$ because $S^* = \operatorname{diag}(x^*) Q^*$ satisfies $S^*\mathbf{1} = \frac{a\odot(Kb)}{\rho} = a\odot b = x^*$ and $(S^*)^\top\mathbf{1} = \frac{b\odot(K^\top a)}{\rho} = x^*$. Identity `(1.6)` is entrywise summation by parts on $K_{ij} = \sum_{m \ge 0} u^m (B_m - B_{m-1})_{ij}$. For `(1.7)`, differentiating $a^\top K b = \rho$ with $a^\top b = 1$ gives $\rho'(\beta) = a^\top K'(\beta) b = -\sum_{i,j} a_i b_j K_{ij} d_D(i, j) = -\rho\sum_{i,j} S^*_{ij} d_D(i, j)$, so $-\frac{d}{d\beta}\log\rho = \sum_{i,j} S^*_{ij} d_D(i, j)$; integrating over $[0, \infty)$ gives $\log\rho(0) - \log\rho(\infty) = \log n - \log 1 = \log n$. $\blacksquare$

**Repaired Conjecture `Conj B6-PF` (`[OPEN]`):** For every strongly connected $\mathrm{QFree}(q)$ digraph $D$ with $\delta^+(D) \ge d$ and every $\beta \ge 0$,
$$\Phi_{\mathrm{Sink}}^{\max}(D; \beta) \;=\; \log\rho\bigl(e^{-\beta d_D}\bigr) \;\ge\; B_{q, d}(\beta) \;=\; \log\left(1 + d\sum_{m=1}^q e^{-m\beta}\right) \;\Longleftrightarrow\; \rho\bigl(e^{-\beta d_D}\bigr) \;\ge\; 1 + d\sum_{m=1}^q e^{-m\beta}.$$

#### Complete Wall Benchmark & Irregular SA Audit (`verify_t1a_sinkhorn_nonstat.py` Section 2)

All **20 / 20** adversarial wall benchmarks (including all 4 `Conj B6` killers $L_{q, k}$, all `D42` `GM-PB(k)` killers, all `W43 §§2–5` regular & irregular atoms, `W34` $W_d^{(L)}$, `W40` $T_{11}^{\mathrm{obs}}$, and multiscale $C_5[C_5], C_7^{1,2}[C_7^{1,2}], F_3[F_3]$) plus **368** valid irregular SA moves across $q \in \{2, 3, 4\}$ passed `Conj B6-PF` with **`0` violations**:

| Benchmark Graph | $n$ | $q$ | $d$ | $\min_\beta(\Phi_\pi - B_{q, d})$ (`Conj B6`) | $\min_\beta(\log\rho(K) - B_{q, d})$ (`Conj B6-PF`) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| $L_{5, 4}$ (`Conj B6` killer) | 48 | 5 | 8 | **`-0.013016`** (KILLED) | **`+0.000592`** (CURED) |
| $L_{5, 6}$ (`Conj B6` killer) | 72 | 5 | 12 | **`-0.023033`** (KILLED) | **`+0.000871`** (CURED) |
| $L_{4, 7}$ (`Conj B6` killer) | 70 | 4 | 14 | **`-0.000802`** (KILLED) | **`+0.000999`** (CURED) |
| $L_{4, 8}$ (`Conj B6` killer) | 80 | 4 | 16 | **`-0.002917`** (KILLED) | **`+0.001119`** (CURED) |
| `Eul D21(2,13)` (`Kill B2`) | 52 | 6 | 8 | `+0.008455` | **`+0.008507`** |
| `Eul D21(2,11)` (`Kill B3`) | 44 | 5 | 8 | `+0.008455` | **`+0.008507`** |
| `D42` `stair(9,4,5,2,15)` | 135 | 7 | 14 | `+0.136127` | **`+0.138423`** |
| `D42` `stair(5,2,3,2,17)` | 85 | 8 | 8 | `+0.036061` | **`+0.036742`** |
| `D42` `D21(3,28)` | 84 | 9 | 7 | `+0.027240` | **`+0.028071`** |
| `W43 §2` `sharp(2,6,19,3)` | 122 | 2 | 25 | `+0.022728` | **`+0.023330`** |
| `W43 §3` `uncross(2,1,3,2,4)` | 40 | 2 | 13 | `+0.000115` | **`+0.000116`** |
| `W43 §4` `tiny(2,1,4,2)` | 44 | 2 | 4 | `+0.000701` | **`+0.000709`** |
| `W43 §5` `portal(2,2)` | 41 | 2 | 8 | `+0.134897` | **`+0.135764`** |
| `W34` $W_3^{(3)}, W_4^{(3)}, W_5^{(3)}$ | 15–27 | 2–4 | 3–5 | `+0.000034` to `+0.000078` | **`+0.000035` to `+0.000079`** |
| `W40` $T_{11}^{\mathrm{obs}}$, $C_5[C_5]$, $C_7^{1,2}[C_7^{1,2}]$, $F_3[F_3]$ | 11–100 | 2–4 | 5–33 | `0.000000` (exact tight) | **`0.000000`** (exact tight) |

---

## Part II: Stage 2 Deep Mathematical Proofs — New Unconditional All-$q$, All-$\beta$ Closures

### 2.1 All-$q$, All-$\beta$ Closure of ALL Finite Cayley Digraphs (Abelian & Non-Abelian) (`[PROVED]`)

Wave 11 Slot 8 Theorem B4 closed finite Abelian Cayley $\mathrm{QFree}(q)$ digraphs via Kneser's Addition Theorem. We now eliminate commutativity completely and extend all-$\beta$ Sinkhorn majorization to **every finite group $G$** (Abelian or non-Abelian) using Hamidoune atom submodularity (`P50`), non-Abelian pigeonhole coset filling, and Lagrange divisibility.

#### Theorem 2A (Non-Abelian Cayley Ball-Growth & All-$\beta$ Sinkhorn Closure) `[PROVED — LEAN-READY]`

Let $G$ be **ANY finite group** (Abelian or non-Abelian) and $S \subseteq G \setminus \{e\}$ ($|S| = d \ge 0$) such that $D = \mathrm{Cay}(G, S)$ (arcs $g \to g s$ for $s \in S$) belongs to $\mathrm{QFree}(q)$ ($q \ge 2$). Set $A := \{e\} \cup S$. Then:
1. **Universal All-$m$ Ball Growth:** For every integer $m \ge 0$,
   $$\bigl|B_m^+(e)\bigr| \;=\; |A^m| \;\ge\; \min(m, q)\, d + 1, \qquad\text{and}\qquad |\langle S \rangle| \;\ge\; q d + 1.$$
2. **All-$\beta$ Sinkhorn Majorization:** Whenever $\mathrm{Cay}(G, S)$ is strongly connected ($\langle S \rangle = G$), for **ALL** $\beta \ge 0$,
   $$\Phi_{\mathrm{Sink}}\bigl(\mathrm{Cay}(G, S); \beta\bigr) \;=\; \Phi_{\mathrm{Sink}}^{\max}\bigl(\mathrm{Cay}(G, S); \beta\bigr) \;=\; \log\!\left(\sum_{g \in G} e^{-\beta d_D(e, g)}\right) \;\ge\; B_{q, d}(\beta).$$
*(The exact same proof of Case 1 below also immediately closes every vertex-transitive $\mathrm{QFree}(q)$ digraph with vertex connectivity $\kappa(D) = d$.)*

*Proof.* We prove (1) by strong induction on $|G|$. The base case $d = 0$ is trivial ($|A^m| = 1 \le |G|$). Assume $d \ge 1$. Since $A^m \subseteq \langle S \rangle$ and $\mathrm{Cay}(\langle S \rangle, S)$ is automatically strongly connected (in a finite group every $s \in S$ has finite order $r \ge 2$, so $s^{-1} = s^{r-1} \in S^+$), replacing $G$ by $\langle S \rangle$ we may assume $\langle S \rangle = G$.

Define the out-boundary $f(X) := |X A \setminus X|$ for $X \subseteq G$, the fragment family $\mathcal{F}(D) := \{X \subseteq G : X \ne \emptyset,\; X A \ne G\}$, and connectivity $\kappa := \min_{X \in \mathcal{F}(D)} f(X)$ (note $\mathcal{F}(D) \ne \emptyset$ since $\{e\} \in \mathcal{F}(D)$: $|G| \ge 2d + 1 > d + 1 = |A|$ as $S \cap S^{-1} = \emptyset$). Since $f(\{e\}) = d$, we have $1 \le \kappa \le d$.

- **Case 1 ($\kappa = d$):** For every nonempty $X \subseteq G$, $|X A| = |X| + f(X) \ge \min(|G|, |X| + d)$. Since $D \in \mathrm{QFree}(q)$, $A^{q-1} \cap S^{-1} = \emptyset$ (otherwise $s^{-1} \in A^{q-1}$ yields $e = s^{-1} s \in A^{q-1} S$, a cycle of length $\le q$). Thus $A^m \subseteq A^{q-1} \subsetneq G$ for all $1 \le m \le q - 1$, so iterating $|A^m| \ge |A^{m-1}| + d$ gives $|A^m| \ge m d + 1$ for all $0 \le m \le q - 1$. Disjointness of $A^{q-1}$ and $S^{-1}$ yields $|G| \ge |A^{q-1}| + |S^{-1}| \ge ((q - 1)d + 1) + d = q d + 1$. For $m = q$, either $A^{q-1} A = G$ ($|A^q| = |G| \ge q d + 1$) or $A^{q-1} A \ne G$ ($|A^q| \ge |A^{q-1}| + d \ge q d + 1$). For $m > q$, $|A^m| \ge |A^q| \ge q d + 1$.

- **Case 2 ($\kappa \le d - 1$):**
  1. *Dual symmetry & minimal atom:* For any $X \in \mathcal{F}(D)$, the complement $X' := G \setminus X A \ne \emptyset$ satisfies $X' A^{-1} \setminus X' \subseteq X A \setminus X$ (if $g = x' a^{-1} \notin X'$ with $x' \in X', a \in A$, then $g \in X A$ while $g a = x' \notin X A \implies g \notin X$), so $X' \in \mathcal{F}(D^{\mathrm{rev}})$ with $f_{\mathrm{rev}}(X') \le f(X)$. Hence $\kappa(D^{\mathrm{rev}}) = \kappa(D) = \kappa$. Since $|(A^{-1})^m| = |(A^m)^{-1}| = |A^m|$ and $\mathrm{QFree}(q)$ is reversal-invariant, replacing $S$ by $S^{-1}$ if needed we may pick a fragment $H \in \mathcal{F}(D)$ achieving the **minimum cardinality** $|H|$ among all boundary-$\kappa$ fragments of both $D$ and $D^{\mathrm{rev}}$. In particular $|H| \le |G \setminus H A| = |G| - |H| - \kappa$, i.e. $2|H| + \kappa \le |G|$. By left-translation invariance of $\mathrm{Cay}(G, S)$, replace $H$ by $h_0^{-1} H$ ($h_0 \in H$) so that $e \in H$.
  2. *Submodularity $\implies H \le G$ is a proper subgroup:* Entrywise counting proves $f(X \cap Y) + f(X \cup Y) \le f(X) + f(Y)$ for all $X, Y \subseteq G$. For any $h \in H$, $h \in h H \cap H \ne \emptyset$. If $h H \ne H$, then $0 < |h H \cap H| < |H|$ and $(h H \cap H) A \subseteq H A \ne G$, so $f(h H \cap H) \ge \kappa + 1$ by minimality of $|H|$. By submodularity $f(h H \cup H) \le \kappa - 1$, while $|(h H \cup H) A| = |h H \cup H| + f(h H \cup H) \le (2|H| - 1) + (\kappa - 1) < 2|H| + \kappa \le |G|$, forcing $h H \cup H \in \mathcal{F}(D)$ with boundary $\le \kappa - 1$, contradiction! Thus $h H = H$ for all $h \in H$, so $H \le G$ is a subgroup with $2 \le |H| < |G|$ (since $f(\{e\}) = d > \kappa$).
  3. *Non-Abelian Pigeonhole Coset Filling ($H S_1 = A_H S_1 \subseteq A^2$):* Set $S_H := S \cap H$ ($d_0 := |S_H|$), $A_H := \{e\} \cup S_H \subseteq H$ ($|A_H| = d_0 + 1$), and $S_1 := S \setminus H$ ($|S_1| = d - d_0 \ge 1$ since $\langle S \rangle = G$). Because $H$ is a subgroup, $H A \setminus H = H S_1 = \bigsqcup_{i=1}^t H s_i$ is a disjoint union of $t \ge 1$ right cosets of $H$, so $\kappa = t|H|$. For every $i \in \{1, \dots, t\}$, using $\kappa \le d - 1$:
     $$|S_1 \cap H s_i| \;=\; |S_1| - \sum_{j \ne i} |S_1 \cap H s_j| \;\ge\; (d - d_0) - (t - 1)|H| \;=\; (d - \kappa) + |H| - d_0 \;\ge\; |H| - d_0 + 1.$$
     For any $h \in H$, the map $r \mapsto h s_i r^{-1}$ injects $S_1 \cap H s_i$ into $H$ (writing $r = h' s_i$ gives $h s_i r^{-1} = h (h')^{-1} \in H$, requiring **zero normality** of $H$!). Since $|A_H| + |h s_i (S_1 \cap H s_i)^{-1}| \ge (d_0 + 1) + (|H| - d_0 + 1) = |H| + 2 > |H|$, these two subsets of $H$ intersect: $\exists a \in A_H, r \in S_1 \cap H s_i$ with $a = h s_i r^{-1} \iff a r = h s_i$. Hence $H s_i = A_H (S_1 \cap H s_i)$ for all $i$, so
     $$H S_1 \;=\; A_H S_1 \;\subseteq\; A^2 \qquad\Longrightarrow\qquad H A \;=\; H \cup H S_1 \;\subseteq\; H \cup A^2. \tag{2.1}$$
  4. *Inductive growth of $Y_m := H \cup A^m$ & Lagrange divisibility:* By the induction hypothesis on the strictly smaller group $H$ ($|H| < |G|$, $\mathrm{Cay}(H, S_H) \in \mathrm{QFree}(q)$),
     $$|A^m \cap H| \;\ge\; |A_H^m| \;\ge\; \min(m, q)\, d_0 + 1 \quad (\forall m \ge 0), \qquad\text{and}\qquad |H| \;\ge\; q d_0 + 1.$$
     For every $m \ge 2$, `(2.1)` implies $Y_{m-1} A = H A \cup A^m \subseteq (H \cup A^2) \cup A^m = Y_m$. For $1 \le m \le q - 1$, $Y_m \cap S_1^{-1} = \emptyset$ (as $A^m \cap S^{-1} = \emptyset$ by $\mathrm{QFree}(q)$ and $H \cap S_1^{-1} = \emptyset$ as $H \le G$), so $Y_m \ne G$ and $Y_{k-1} A \ne G$ for $2 \le k \le q - 1$. By definition of $\kappa$, $|Y_k| - |Y_{k-1}| \ge f(Y_{k-1}) \ge \kappa$, so telescoping from $|Y_1 \setminus H| = |S_1| = d - d_0$ gives for all $1 \le m \le q - 1$:
     $$|A^m \setminus H| = |Y_m \setminus H| \ge (d - d_0) + (m - 1)\kappa \ge m(d - d_0) \implies |A^m| = |A^m \cap H| + |A^m \setminus H| \ge m d + 1$$
     (using $\kappa = t|H| \ge |S_1| = d - d_0$). Now write $|G| = r |H|$ ($r \in \mathbb{Z}_{\ge 2}$) by Lagrange's theorem. Since $Y_{q-1}$ and $S_1^{-1}$ are disjoint,
     $$r|H| = |G| \ge |Y_{q-1}| + |S_1^{-1}| \ge |H| + (q - 2)t|H| + 2(d - d_0).$$
     Since $t|H| = \kappa \le d - 1$ and $|H| \ge q d_0 + 1$ ($q \ge 2$),
     $$2(d - d_0) - (2t - 1)|H| \ge 2(t|H| + 1 - d_0) - (2t - 1)|H| = |H| - 2d_0 + 2 \ge (q - 2)d_0 + 3 > 0.$$
     Hence $r|H| > q t |H| \implies r > q t \implies r \ge q t + 1$, yielding $|G| \ge q t|H| + |H| \ge q(d - d_0) + (q d_0 + 1) = q d + 1$ and $|G| - |H| = (r - 1)|H| \ge q t|H| = q \kappa \ge q(d - d_0)$. Finally, at $m = q$: if $Y_{q-1} A = G$ then $Y_q = G$ so $|A^q \setminus H| = |G| - |H| \ge q(d - d_0)$; if $Y_{q-1} A \ne G$ then $|A^q \setminus H| = |Y_q \setminus H| \ge (d - d_0) + (q - 1)\kappa \ge q(d - d_0)$. In both cases $|A^q| = |A^q \cap H| + |A^q \setminus H| \ge (q d_0 + 1) + q(d - d_0) = q d + 1$.

For (2), vertex-transitivity forces $\pi = \mathrm{Unif}_G$ and $S_{gg}(\beta) = (\sum_{x \in G} e^{-\beta d_D(e, x)})^{-1}$, so Abel summation `(1.6)` gives
$$e^{\Phi_{\mathrm{Sink}}(\mathrm{Cay}(G, S); \beta)} - e^{B_{q, d}(\beta)} \;=\; (1 - e^{-\beta})\sum_{m=1}^\infty \Bigl(|B_m^+(e)| - \bigl(\min(m, q)\, d + 1\bigr)\Bigr) e^{-m\beta} \;\ge\; 0. \qquad \blacksquare$$

**Verification Census (`verify_t1a_sinkhorn_nonstat.py` Section 3):** **`4,880 / 4,880`** non-Abelian Cayley $\mathrm{QFree}(2..4)$ digraphs across 11 groups (`A_4`, `Dic_3`, `D_7`, `Dic_4`, `Z_7|xZ_3`, `S_4`, `Dic_6`, `Heis_3`, `Z_13|xZ_3`, `Z_11|xZ_5`, `A_5`) satisfy $|B_m^+(e)| \ge \min(m, q)d + 1$ and $\Phi_{\mathrm{Sink}} \ge B_{q, d}(\beta)$ with **`0` violations**. In particular, our Case-2 witness on $\mathbb{Z}_{11} \rtimes \mathbb{Z}_5$ ($n = 55$) with **non-normal** subgroup $H = \mathbb{Z}_5$, $S_H = \{(0,1), (0,2)\}$ ($d_0 = 2$), and strict partial right coset $S_1 \subsetneq H(1,0)$ ($|S_1| = 4 < 5$, $d = 6$, $\kappa = 5 < d$) verifies exact pigeonhole filling $A_H S_1 = H S_1$ ($5 = 5$), $r = 11 \ge 2(1) + 1$, and $|B_2^+(e)| = 31 \ge 13$.

---

### 2.2 Out-Clone Homomorphism Lemma & 100% Self-Contained All-$\beta$ `Conj B6-PF` Closure for ALL $\delta^+(D) \ge 2$ (`[PROVED]`)

We next prove an unconditional, completely self-contained all-$q$, all-$\beta$ closure of `Conj B6-PF` for **every** arbitrarily irregular, non-Eulerian strongly connected $\mathrm{QFree}(q)$ digraph with $\delta^+(D) \ge 2$ — strictly generalizing both `P42` ($\Delta^+ \le 2$, capped at $q + 1$) and `P43` ($2$-regular only).

#### Lemma 2.1 (General Out-Clone Homomorphism Deficit Lemma) `[PROVED — LEAN-READY]`

Let $H = (V, A)$ be any finite digraph in $\mathrm{QFree}(m)$ ($m \ge 1$) with $\delta^+(H) \ge 1$, and fix any target out-degree $d \ge 2$. Define the out-degree deficit $\Delta_d(H) := \sum_{u \in V} \max(0, d - d_H^+(u))$. Then there exists a digraph $\widetilde{H}$ and a digraph homomorphism $\phi : \widetilde{H} \to H$ such that:
$$|V(\widetilde{H})| \;=\; |V(H)| + \Delta_d(H), \qquad \delta^+(\widetilde{H}) \;\ge\; d, \qquad \widetilde{H} \in \mathrm{QFree}(m).$$

*Proof (5 lines).* For each $u \in V$, pick one fixed out-neighbor $y_u \in O_H(u)$ (exists since $\delta^+(H) \ge 1$) and adjoin $r_u := \max(0, d - d_H^+(u))$ fresh vertices $u^{(1)}, \dots, u^{(r_u)}$ to $V$ (total order $|V| + \Delta_d(H)$). Define $\phi(u) := u$ on $V$ and $\phi(u^{(t)}) := y_u$ on clones. Include in $\widetilde{H}$: (i) all original arcs of $H$; (ii) arcs $u \to u^{(t)}$ for $1 \le t \le r_u$; and (iii) for each clone $u^{(t)}$, arcs $u^{(t)} \to z$ for every $z \in O_{\widetilde{H}}(y_u)$ (defined after step (ii), so $O_{\widetilde{H}}(y_u) = O_H(y_u) \cup \{y_u^{(1)}, \dots, y_u^{(r_{y_u})}\}$ has size $\ge d$). Then every $u \in V$ has out-degree $d_H^+(u) + r_u \ge d$ and every clone $u^{(t)}$ has out-degree $d_{\widetilde{H}}^+(y_u) \ge d$, so $\delta^+(\widetilde{H}) \ge d$. Every arc $(a \to b)$ of $\widetilde{H}$ maps under $\phi$ to an arc of $H$: type (i) maps to $u \to v$; type (ii) maps to $u \to y_u$; type (iii) maps to $y_u \to \phi(z) \in O_H(y_u)$ (both when $z \in O_H(y_u)$ and when $z = y_u^{(s)}$ since $\phi(y_u^{(s)}) = y_{y_u} \in O_H(y_u)$). Since a digraph homomorphism maps any directed cycle of length $\le m$ in $\widetilde{H}$ to a closed directed walk of length $\le m$ in $H$, $\widetilde{H} \in \mathrm{QFree}(m)$. $\blacksquare$

#### Theorem 2B (Self-Contained All-$q$ Pointwise Ball Growth & All-$\beta$ `Conj B6-PF` Closure for ALL $\delta^+(D) \ge 2$) `[PROVED — LEAN-READY]`

Let $D = (V, A)$ be **ANY** finite nonempty $\mathrm{QFree}(q)$ digraph ($q \ge 1$) with $\delta^+(D) \ge 2$ (arbitrarily irregular and non-Eulerian).
1. **Universal Pointwise All-$m$ Ball Growth & `CH(q)` for $d = 2$:** $|V(D)| \ge 2q + 1$, and for **every** vertex $v \in V$ and **every** $m \ge 0$,
   $$\bigl|B_m^+(v)\bigr| \;\ge\; 2\min(m, q) + 1.$$
2. **All-$\beta$ Row-Sum Dominance & `Conj B6-PF` Closure:** Whenever $D$ is strongly connected, for **every** $v \in V$ and **every** $\beta \ge 0$,
   $$\sum_{w \in V} e^{-\beta d_D(v, w)} \;\ge\; 1 + 2\sum_{m=1}^q e^{-m\beta} \;=\; e^{B_{q, 2}(\beta)},$$
   and hence by Collatz–Wielandt,
   $$\Phi_{\mathrm{Sink}}^{\max}(D; \beta) \;=\; \log\rho\bigl(K(\beta)\bigr) \;\ge\; B_{q, 2}(\beta) \qquad (\forall \beta \ge 0).$$

*Proof (100% Self-Contained Simultaneous Induction on $m$).* Define $P(m)$ ($m \ge 1$): for every finite nonempty $D \in \mathrm{QFree}(m)$ with $\delta^+(D) \ge 2$, (a) $|V(D)| \ge 2m + 1$ and (b) $|B_t^+(v)| \ge 2t + 1$ for all $v \in V$ and $0 \le t \le m$.

- **Base $m = 1$:** No loops gives $|B_1^+(v)| = 1 + d_D^+(v) \ge 3$, hence $|V| \ge 3$.
- **Base $m = 2$:** Fix $v \in V$. If $|B_1^+(v)| \ge 5$, $|B_2^+(v)| \ge 5$. If $|B_1^+(v)| = 4$ ($|O_D(v)| = 3$), the oriented graph $D[O_D(v)]$ has $\le \binom{3}{2} = 3$ arcs, so some $w \in O_D(v)$ has $\le 1$ out-arc inside $O_D(v)$ (and $0$ to $v$), forcing $|N_2^+(v)| \ge 1$ and $|B_2^+(v)| \ge 5$. If $|B_1^+(v)| = 3$ ($|O_D(v)| = 2$), some $w \in O_D(v)$ has $0$ out-arcs in $\{v\} \cup O_D(v)$, forcing $|N_2^+(v)| \ge 2$ and $|B_2^+(v)| \ge 5$. Thus $|V| \ge |B_2^+(v)| \ge 5$.
- **Inductive Step ($m \ge 3$, assuming $P(m')$ for all $1 \le m' < m$):**
  - *Step 1 ($P(m)$(a)):* Suppose for contradiction there exists a nonempty $D \in \mathrm{QFree}(m)$ with $\delta^+(D) \ge 2$ and $|V(D)| \le 2m$, and choose $D$ of **minimum order** $|V(D)|$. Then $D$ is strongly connected (any proper sink SCC would be smaller). Since $D \in \mathrm{QFree}(m - 1)$, $P(m - 1)$ gives $|V(D)| \ge 2m - 1 \ge 5$ and $|B_t^+(v)| \ge 2t + 1$ for all $v$ and $0 \le t \le m - 1$.
    - **Subcase $\kappa(D) \ge 2$:** Every vertex $w$ has $d_D^-(w) \ge 2$ (if $|I_D(w)| \le 1$, then $X := V \setminus (\{w\} \cup I_D(w))$ is nonempty with $\partial^+(X) \subseteq I_D(w)$ and $w \notin X \cup \partial^+(X)$, contradicting $\kappa(D) \ge 2$). Picking any $v$, $B_{m-1}^+(v)$ and $I_D(v)$ are disjoint by $\mathrm{QFree}(m)$, so $|V(D)| \ge |B_{m-1}^+(v)| + |I_D(v)| \ge (2m - 1) + 2 = 2m + 1$, contradiction!
    - **Subcase $\kappa(D) = 1$:** Pick nonempty $X \subsetneq V$ with $\partial^+(X) = \{c\}$ ($c \notin X$) and $Y := V \setminus (X \cup \{c\}) \ne \emptyset$. Every $u \in X$ has $d_{D[X]}^+(u) \ge d_D^+(u) - 1 \ge 1$, so $D[X]$ contains a directed cycle and $|X| \ge m + 1$. Set $r := d_D(c, X) = \min_{x \in X} d_D(c, x) \ge 1$ (finite by strong connectivity). If $r \ge m$, then $B_{m-1}^+(c)$ is disjoint from $X$, giving $|V| \ge (2m - 1) + (m + 1) = 3m > 2m$, contradiction. Thus $1 \le r \le m - 1$.
      - *If $2 \le r \le m - 1$:* Set $S_r := N_r^+(c) \cap X \ne \emptyset$ and form $H'$ on $X \cup \{c\}$ by adding arcs $c \to x$ for all $x \in S_r$ to $D[X \cup \{c\}]$. Every cycle of $H'$ using $c$ replaces a single added arc $c \to x$ by a shortest $D$-path of length $r$, lifting to a closed $D$-walk of length $|C'| - 1 + r \ge m + 1$; hence $H' \in \mathrm{QFree}(m')$ with $m' := m + 1 - r \in \{2, \dots, m - 1\}$, $d_{H'}^+(u) \ge 2$ on $X$, and $d_{H'}^+(c) = |S_r|$.
        - If $|S_r| \ge 2$: $\delta^+(H') \ge 2$, so $P(m')$(a) gives $|X| + 1 \ge 2m' + 1 = 2m - 2r + 3 \implies |X| \ge 2m - 2r + 2$. Meanwhile $B_{r-1}^+(c) \subseteq V \setminus X$ gives $|V \setminus X| \ge 2r - 1$ by $P(m - 1)$(b), so $|V| \ge 2m + 1$, contradiction!
        - If $|S_r| = 1$ ($S_r = \{x_0\}$): $\Delta_2(H') = 1$, so Lemma 2.1 + $P(m')$(a) gives $|X| + 2 \ge 2m' + 1 \implies |X| \ge 2m - 2r + 1$. Meanwhile $B_r^+(c) \cap X = \{x_0\}$ and $P(m - 1)$(b) give $|V \setminus X| \ge |B_r^+(c) \setminus \{x_0\}| \ge (2r + 1) - 1 = 2r$, so $|V| \ge 2m + 1$, contradiction!
      - *If $r = 1$:* If $|O_D(c) \cap X| \ge 2$, then $X \cup \{c\}$ is out-closed with $\delta^+ \ge 2$ and $|X \cup \{c\}| < |V|$, contradicting minimality of $|V|$. Otherwise $O_D(c) \cap X = \{x_0\}$.
        - If $|Y| \ge 2$: $H_1 := D[X \cup \{c\}] \in \mathrm{QFree}(m)$ has $\Delta_2(H_1) = 1$, so Lemma 2.1 produces $\widetilde{H_1} \in \mathrm{QFree}(m)$ with $\delta^+ \ge 2$ and $|V(\widetilde{H_1})| = |X| + 2 = |V| + 1 - |Y| \le |V| - 1 < |V|$, contradicting minimality of $|V|$!
        - If $|Y| = 1$ ($Y = \{y_1\}$): since $d_D^+(c) \ge 2$ and $\partial^+(X) = \{c\}$, we have $c \to y_1$, $I_D(y_1) = \{c\}$, and $I_D(c) \subseteq X$ (no 2-cycle $y_1 \to c$). If $|I_D(c)| = 1$, then $H_X := D[X] \in \mathrm{QFree}(m)$ has $\Delta_2(H_X) \le 1$, so Lemma 2.1 gives $|V(\widetilde{H_X})| \le |X| + 1 = |V| - 1 < |V|$, contradicting minimality of $|V|$! If $|I_D(c)| \ge 2$, pick distinct $s_1, s_2 \in I_D(c) \subseteq X$; then $c, y_1, s_1, s_2$ are 4 distinct vertices outside $B_{m-2}^+(x_0)$ (by $\mathrm{QFree}(m)$ and $I_D(y_1) = \{c\}$), so $P(m - 1)$(b) yields $|V| \ge |B_{m-2}^+(x_0)| + 4 \ge (2m - 3) + 4 = 2m + 1$, contradiction!
  - *Step 2 ($P(m)$(b)):* For $t \le m - 1$, $P(m - 1)$(b) applies directly. For $t = m$, suppose $|B_m^+(v)| \le 2m$. Since $|B_{m-1}^+(v)| \ge 2m - 1$, $|N_m^+(v)| \le 1$. If $|N_m^+(v)| = 0$, $B_{m-1}^+(v)$ is out-closed with $\delta^+ \ge 2$ and size $\le 2m$, contradicting Step 1. If $N_m^+(v) = \{z\}$, then $|B_{m-1}^+(v)| = 2m - 1$, and $H := D[B_{m-1}^+(v) \setminus \{v\}] \in \mathrm{QFree}(m)$ has $|V(H)| = 2m - 2$, $\delta^+(H) \ge 1$ (no arc to $v$ by $\mathrm{QFree}(m)$, at most one to $z$), and every vertex of $B_{m-2}^+(v) \setminus \{v\}$ (size $\ge 2m - 4$) has no arc to $z$, hence $d_H^+(u) \ge 2$. Thus $\Delta_2(H) \le (2m - 2) - (2m - 4) = 2$, so Lemma 2.1 produces $\widetilde{H} \in \mathrm{QFree}(m)$ with $\delta^+(\widetilde{H}) \ge 2$ and $|V(\widetilde{H})| \le 2m$, contradicting Step 1!

For (2), entrywise Abel summation on row $v$ of $K(\beta)$ gives $\sum_{w \in V} e^{-\beta d_D(v, w)} = (1 - e^{-\beta})\sum_{m=0}^\infty e^{-m\beta} |B_m^+(v)| \ge (1 - e^{-\beta})\sum_{m=0}^\infty e^{-m\beta}(2\min(m, q) + 1) = e^{B_{q, 2}(\beta)}$, and Collatz–Wielandt yields $\rho(K(\beta)) \ge \min_v (K(\beta)\mathbf{1})_v \ge e^{B_{q, 2}(\beta)}$. $\blacksquare$

**Sharpness & Matrix Obstruction (`verify_t1a_sinkhorn_nonstat.py` Section 4):**
1. Theorem 2B is **degree-sharp**: at $d = 3$, `W34`/`W42` ($W_3^{(L)}$) already violates pointwise $|B_2^+(v)| \ge 7$ (`6 < 7`).
2. Moreover, row- and column-sum dominance $\min_i (K\mathbf{1})_i, \min_j (K^\top\mathbf{1})_j \ge M$ does **NOT** automatically imply unweighted $\Phi_{\mathrm{Sink}}(K, \mathrm{Unif}) \ge \log M$: the explicit $5 \times 5$ matrix $K_5 = \mathbf{1}_{B_5} + 10^{-4}\mathbf{1}_{1-B_5}$ with source block $\{0, 3\} \to \{4\} \to$ sink block $\{1, 2\}$ has all row/column sums $\ge 2.0003$, yet traps diagonal mass $S_{44} = 0.9422 \to 1$ and yields $\Phi_{\mathrm{Sink}}(K_5, \mathrm{Unif}) - \log M = \mathbf{-0.102850 < 0}$! Thus switching to $\Phi_{\mathrm{Sink}}^{\max} = \log\rho(K(\beta))$ (`Conj B6-PF`) is structurally essential for turning pointwise row-sum bounds into all-$\beta$ Sinkhorn closures.

---

### 2.3 Non-Stationary / $k$-Periodic & Reversed-Branching Variational Mixing (`[PROVED]` & `[OBSTRUCTED]`)

Wave 11 Slot 6 Theorem 3B (`D55`) proved that *all* shift-stationary processes of arbitrary (even infinite) memory incur strictly positive shortcut loss on $C_5^{1,2}$ and $C_7^{1,2}$, while **$k$-periodic time-inhomogeneous walks** recover exact zero loss. We now lift this phenomenon directly into the exact Sinkhorn variational principle `(B1.2)` / `(1.5)`.

#### Theorem 3A (Non-Stationary / $k$-Periodic Variational Master Formula) `[PROVED — LEAN-READY]`

Let $D = (V, A)$ be a strongly connected $\mathrm{QFree}(q)$ digraph with target marginal $x \in \Delta_n$ ($x > 0$), and let $K^{(0)} := I, K^{(1)}, \dots, K^{(q)}$ be **any** $q + 1$ row-stochastic Markov kernels satisfying:
1. $x^\top K^{(m)} = x^\top$ for $m = 0, 1, \dots, q$, and
2. $\operatorname{supp}(K^{(m)}) \subseteq B_m^+(D)$ (i.e., $K^{(m)}_{ij} > 0 \implies d_D(i, j) \le m$).

For any $d_{\mathrm{eff}} > 0$ and $\beta \ge 0$, set $Z := 1 + d_{\mathrm{eff}}\sum_{m=1}^q e^{-m\beta} = e^{B_{q, d_{\mathrm{eff}}}(\beta)}$, $c_0 := 1/Z$, $c_m := d_{\mathrm{eff}} e^{-m\beta}/Z$, and $Q_{\mathrm{inhom}}(\beta) := \sum_{m=0}^q c_m K^{(m)}$. Let $X_0 \sim x$, $T \sim c$ independent of $X_0$, and $X_T \mid (X_0 = i, T = m) \sim K^{(m)}_{i,\cdot}$. Then:
$$\Phi_{\mathrm{Sink}}^{\max}(D; \beta) \;\ge\; \Phi_{\mathrm{Sink}}(D, x; \beta) \;\ge\; B_{q, d_{\mathrm{eff}}}(\beta) \;+\; \sum_{m=1}^q c_m\Bigl(H(X_m \mid X_0) - \log d_{\mathrm{eff}}\Bigr) \;-\; H_\beta^{\mathrm{inhom}}(T \mid X_0, X_T). \tag{3.1}$$

*Proof.* Since $x^\top Q_{\mathrm{inhom}}(\beta) = x^\top$ and $\mathbb{E}[d_D(X_0, X_T)] \le \sum_{m=1}^q m c_m$, plug $Q_{\mathrm{inhom}}(\beta)$ into `(B1.2)` and `(1.5)` and apply the Shannon chain rule $H(X_T \mid X_0) = H(c) + \sum_{m=1}^q c_m H(X_m \mid X_0) - H_\beta^{\mathrm{inhom}}(T \mid X_0, X_T)$ together with $H(c) + \sum_{m=1}^q c_m(\log d_{\mathrm{eff}} - m\beta) = \log Z = B_{q, d_{\mathrm{eff}}}(\beta)$. $\blacksquare$

#### Theorem 3B ($q$-Permutation-Transportable Regular Closure) `[PROVED — LEAN-READY]`

Let $D = (V, A)$ be a $d$-regular $\mathrm{QFree}(q)$ digraph ($P = \frac{1}{d} A$, $x = \pi = \mathrm{Unif}_n$). Call $D$ **$q$-permutation-transportable** if there exist 1-factors (permutation matrices) $\sigma_2, \dots, \sigma_q \subseteq A$ such that setting $\tau_1 := I$ and $\tau_m := \sigma_2 \sigma_3 \cdots \sigma_m$ ($2 \le m \le q$), the $q + 1$ matrices $I, A, A\tau_2, \dots, A\tau_q$ have **pairwise disjoint supports**. Then:
1. Setting $K^{(m)} := P \tau_m$ gives $H(X_m \mid X_0) = \log d$ identically (zero entropy loss despite zero-entropy deterministic steps $\sigma_2, \dots, \sigma_q$!) and $H_\beta^{\mathrm{inhom}}(T \mid X_0, X_T) \equiv 0$, proving unconditionally for **ALL** $\beta \ge 0$:
   $$\Phi_{\mathrm{Sink}}(D; \beta) \;\ge\; B_{q, d}(\beta).$$
2. **Dense Circulants, `W19` Families, Blowups, & Non-Abelian `Dic_3`:** Every dense circulant $C_n^{1..d}$ ($n \ge qd + 1$, including all `W19` graphs $C_5^{1,2}, C_7^{1,2}, C_9^{1,2}, C_{10}^{1,2,3}, C_{13}^{1..4}$) and every independent-set blowup $C_n^{1..d}[\overline{K}_r]$ is $q$-permutation-transportable via the constant shift $\sigma_2 = \dots = \sigma_q = (+d)$, achieving **exact zero KL remainder** ($D_{\mathrm{KL}} \equiv 0$) whenever $n = qd + 1$! Likewise, non-Abelian $\mathrm{Cay}(\mathrm{Dic}_3, \{a, x, ax\})$ ($12$v, $3$-reg, $\mathrm{QFree}(3)$) is $3$-permutation-transportable with $H_\beta^{\mathrm{inhom}}(T \mid X_0, X_T) \equiv 0$.

#### Theorem 3C (Irregular Reversed-Branching Clean-Circulation Closure) `[PROVED — LEAN-READY]`

Let $D = (V, A)$ be **ANY** strongly connected $\mathrm{QFree}(q)$ digraph (arbitrarily irregular and non-Eulerian!) with simple random walk $P$, stationary distribution $\pi$, and $d_{\mathrm{geom}}(\pi) := \exp(\sum_i \pi_i \log d^+(i)) \ge \delta^+(D) \ge d$. Suppose there exist $\pi$-preserving Markov kernels $P_1, \dots, P_{q-1}$ supported on $A$ ($\pi^\top P_t = \pi^\top$, arbitrarily sparse or even deterministic) such that the **reversed-branching** composite kernels (placing the full-entropy walk $P$ **LAST**!)
$$K^{(0)} := I, \qquad K^{(1)} := P, \qquad K^{(m)} := P_{m-1} P_{m-2} \cdots P_1 \cdot P \qquad (2 \le m \le q)$$
have pairwise disjoint supports. Then:
1. For every $1 \le m \le q$, conditioning on $X_{m-1}$ and stationarity $\pi^\top P_t = \pi^\top$ guarantee
   $$H(X_m \mid X_0) \;\ge\; H(X_m \mid X_0, X_{m-1}) \;=\; H(X_m \mid X_{m-1}) \;=\; \sum_{u=1}^n \pi_u H(P_{u,\cdot}) \;=\; \log d_{\mathrm{geom}}(\pi)!$$
2. Consequently $H_\beta^{\mathrm{inhom}}(T \mid X_0, X_T) \equiv 0$ and Theorem 3A yields for **ALL** $\beta \ge 0$:
   $$\Phi_{\mathrm{Sink}}^{\max}(D; \beta) \;\ge\; \Phi_{\mathrm{Sink}}(D, \pi; \beta) \;\ge\; B_{q, d_{\mathrm{geom}}(\pi)}(\beta) \;\ge\; B_{q, d}(\beta).$$
3. **Explicit $q = 2$ Criterion:** At $q = 2$, $I, P, P_1 P$ are pairwise disjoint **if and only if** $\operatorname{supp}(P_1) \subseteq A_{\mathrm{clean}}^{\mathrm{head}} := \{(u, v) \in A : (A A^\top)_{uv} = 0\}$ (arcs not forming the first leg of any transitive triangle). Thus **every** irregular non-Eulerian $\mathrm{QFree}(2)$ digraph whose clean-head subgraph $A_{\mathrm{clean}}^{\mathrm{head}}$ supports a $\pi$-circulation ($\exists F \ge 0$ on $A_{\mathrm{clean}}^{\mathrm{head}}$ with $F\mathbf{1} = F^\top\mathbf{1} = \pi$) is closed unconditionally for all $\beta \ge 0$!

#### Proposition 3D (Exact TT-Base Characterization & Permutation-Transport Obstruction) `[OBSTRUCTED]`

On any $d$-regular $\mathrm{QFree}(2)$ digraph $D = (V, A)$, a permutation $\sigma \subseteq A$ makes $I, A, A\sigma$ pairwise disjoint **if and only if** $\operatorname{supp}(\sigma) \subseteq A_{\mathrm{clean}}^{\mathrm{base}} := \{(u, v) \in A : (A^\top A)_{uv} = 0\}$ (arcs not forming the second leg of any transitive triangle). In particular, $2$-permutation-transportability forces $\mathrm{HallOut}(v)$ at **every** vertex $v \in V$, and therefore **fails strictly** on `W40` $T_{11}^{\mathrm{obs}}$ ($|A_{\mathrm{clean}}^{\mathrm{base}}| = 2 < 11$), `W34` $W_4^{(3)}$, and `C15^{1,2,4,8}`.

| Digraph ($\beta = 1.0$) | $q$ | $d$ | Shift-Stat $H_1(T \mid X_0, X_T)$ | Shift-Stat $\mathrm{val} - B_{q, d}$ | **Non-Stat $H_1^{\mathrm{inhom}}$** | **Non-Stat $\mathrm{val} - B_{q, d}$** | Regime |
| :--- | :-: | :-: | :---: | :---: | :---: | :---: | :--- |
| $C_5^{1,2}$ (`W19`/`D55`) | 2 | 2 | `0.0938` | **`-0.01328`** | **`0.0000`** | **`+0.00000`** | **Thm 3B (EXACT)** |
| $C_7^{1,2}$ (`W19`/`D55`) | 3 | 2 | `0.1421` | **`-0.01515`** | **`0.0000`** | **`+0.00000`** | **Thm 3B (EXACT)** |
| $C_9^{1,2}$ (`W19`) | 4 | 2 | `0.1640` | **`-0.01424`** | **`0.0000`** | **`+0.00000`** | **Thm 3B (EXACT)** |
| $C_{10}^{1,2,3}$ ($F_3$) | 3 | 3 | `0.2188` | **`-0.02904`** | **`0.0000`** | **`+0.00000`** | **Thm 3B (EXACT)** |
| $C_7^{1,2}[\overline{K}_2]$ | 3 | 4 | `0.1863` | **`-0.01987`** | **`0.0000`** | **`+0.00000`** | **Thm 3B (EXACT)** |
| $\mathrm{Dic}_3$ (non-Abelian) | 3 | 3 | `0.2112` | `+0.05080` | **`0.0000`** | **`+0.01872`** | **Thm 3B (ZERO AMB)** |
| 15v irreg non-Eul (15 TTs) | 2 | 2 | `0.0558` | — | **`0.0000`** | **`\ge B_{2, d_{\mathrm{geom}}}`** | **Thm 3C (REV-BRANCH)** |
| `C15^{1,2,4,8}` | 3 | 4 | `0.2712` | `+0.04248` | `0.1310` | `-0.05376` | **Prop 3D (OBSTRUCTED)** |
| `W34` $W_4^{(3)}$ | 3 | 4 | `0.1974` | `-0.01505` | `0.1081` | `-0.05208` | **Prop 3D (OBSTRUCTED)** |
| `W40` $T_{11}^{\mathrm{obs}}$ | 2 | 5 | `0.2125` | `-0.03520` | `0.0833` | `-0.04483` | **Prop 3D (OBSTRUCTED)** |

---

## Part III: Surviving Open Frontier (`[OPEN]`)

After Stage 1 disproves unrestricted $\pi$-weighted `Conj B6` for all $q \ge 4$ (Theorem 1A) and rules out all $\beta$-independent marginals (Theorem 1B), two clean conjectures survive with **`0` violations** across all benchmarks, non-Abelian Cayley sweeps, and aggressive SA:

1. **Primary Surviving Target — Unrestricted All-$q$ Gibbs–Perron Sinkhorn (`Conj B6-PF`):**
   $$\rho\bigl(e^{-\beta d_D}\bigr) \;\ge\; 1 + d\sum_{m=1}^q e^{-m\beta} \qquad (\forall D \in \mathrm{QFree}(q)\text{ SC with }\delta^+(D) \ge d,\;\; \forall \beta \ge 0).$$
   Unconditionally closed for: **all finite Cayley digraphs (Abelian & non-Abelian)** (Thm 2A), **all arbitrarily irregular $\delta^+(D) \ge 2$ digraphs** (Thm 2B), **all diameter-2 oriented digraphs / irregular tournaments** & **all $q$-shortcut-free digraphs** (Wave 11 Slot 8 Thm B5), and **all $q$-permutation-transportable & reversed-branching clean-circulation digraphs** (Thms 3B–3C).
2. **Scoped $\pi$-Weighted `Conj B6` (`[OPEN]`):**
   - **All $d$-regular $\mathrm{QFree}(q)$ digraphs** ($\pi = \mathrm{Unif}_n$, where $\Phi_{\mathrm{Sink}}(D, \mathrm{Unif}; \beta) \le \log\rho(K(\beta))$ with equality on vertex-transitive digraphs);
   - **Low-girth $\pi$-weighted `Conj B6` at $q \in \{2, 3\}$** (note at $q = 2$, $\beta = 0$ is proved unconditionally by Slot 8 Thm B5(2); at $q = 3$, the layered cascade retains a strict $+\frac{1}{12m}$ buffer and SA found `0` violations).

---

## Part IV: Lean-Ready Formalization Blueprint

*(Read-only specification — zero `.lean` files were edited.)*

Target module: `LeanCH/DATG/SinkhornGibbsPerronDATG.lean` (extending `SinkhornMetricDATG.lean` from Wave 11 Slot 8 and importing `P50` Hamidoune submodularity primitives):
1. **`theorem osborne_outregular_unique_max_pi`** (Theorem 1B): 15-line Finset algebra using `pi_i P_ij y_i y_j = (1/2) pi_i P_ij (y_i^2 + y_j^2 - (y_i - y_j)^2)` and strong connectivity.
2. **`theorem gibbs_perron_variational_kl`** (Theorem 1C): Pure finite-sum KL identity (`Real.log_le_sub_one_of_pos` / Gibbs' inequality) + gauge cancellation `∑ i, ∑ j, x i * Q i j * (log (b i) - log (b j)) = 0` + Collatz–Wielandt lower bound `min_i (K 1)_i ≤ ρ(K)`.
3. **`theorem nonabelian_cayley_ball_growth_hamidoune`** & **`theorem nonabelian_cayley_sinkhorn_majorization`** (Theorem 2A): Strong induction on `Fintype.card G` using `Subgroup.card_subgroup_dvd_card` (Lagrange's theorem), `Finset.inter_nonempty` (pigeonhole coset filling `A_H * S_1 = H * S_1`), submodularity of `outBoundary`, and `Finset.sum_by_parts`.
4. **`theorem out_clone_homomorphism_deficit`** & **`theorem delta_two_allQ_pointwise_ball_growth`** & **`theorem delta_two_allQ_gibbs_perron_closure`** (Lemma 2.1 + Theorem 2B): Pure finite-type (`Fin n ⊕ Σ u, Fin (d - d^+(u))`) digraph homomorphism + simultaneous strong induction on `m` + Collatz–Wielandt.
5. **`theorem nonstationary_variational_master`**, **`theorem perm_transportable_sinkhorn_closure`**, & **`theorem reversed_branching_clean_head_closure`** (Theorems 3A–3C): Direct substitutions of $Q_{\mathrm{inhom}}(\beta)$ into `sinkhorn_primal_dual_kl` + conditioning reduces Shannon entropy.
6. **`theorem layered_cascade_L_q4_refutes_pi_b6_all_q_ge_5`** (Theorem 1A): Exact rational stationarity check by `decide` / `norm_num` on the 8-state quotient + exact integer inequality `6^26244 * 26244^26244 < 41^26244 * ∏ N_j^N_j` (or a rational lower bound on `log` via 3-term Taylor series!).

---

## Part V: Complete Wall & Disproof Audit (`W01`–`W51`, `D01`–`D57`)

| Ledger ID | Relation to Wave 12 Slot 1A Findings |
| :--- | :--- |
| **`V57` / `D57` / `Conj B6`** (Wave 11 Slot 8 $\pi$-weighted Sinkhorn) | **Directly resolved:** Unrestricted $\pi$-weighted `Conj B6` is **`[DISPROVED]` for all $q \ge 4$** (Thm 1A: $48$v at $q=5, \beta=0$ + zero-float integer cert for all $q \ge 5$; $70$v at $q=4, \beta=0.4$), and Thm 1B proves **NO** $\beta$-independent marginal works. **Canonical repair:** `Conj B6-PF` ($\log\rho(e^{-\beta d_D}) \ge B_{q, d}(\beta)$, Thm 1C) cures 100% of kills while preserving exact `CH(q)` and Stationary SNC boundaries. |
| **`V55` / `D55` / `W19`** (Wave 11 Slot 6 shift-stationary Cesàro–Shannon wall & $k$-periodic repair) | **Lifted to all-$\beta$ Sinkhorn:** Theorems 3A–3C prove that $k$-periodic Hall-permutation transport ($K^{(m)} = P\sigma_2\cdots\sigma_m$) and irregular reversed-branching ($K^{(m)} = P_{m-1}\cdots P_1 P$) completely eliminate `W19`/`D55`'s shortcut ambiguity ($H_\beta(T \mid X_0, X_T) = 0$) on all `W19` graphs ($C_5^{1,2}, C_7^{1,2}, C_9^{1,2}, C_{10}^{1,2,3}$), non-Abelian `Dic_3`, and irregular TT-rich graphs. |
| **`D42` / `W34` / `W40` / `W42` / `W43`** (`GM-PB(k)` killers, $W_d^{(L)}$, $T_{11}^{\mathrm{obs}}$, `W43 §§2–5`) | All `D42`, `W34`, `W40`, and `W43 §§2–5` benchmarks pass **`Conj B6-PF`** with `0` violations. Meanwhile, Prop 3D connects `W34`/`W40` directly to the exact limit of single-permutation transport ($\mathrm{HallOut}(v)$ fails on $T_{11}^{\mathrm{obs}}$ and $W_4^{(3)}$, forcing branching or time-reversal $P^*$), and `W42` ($|B_2^+| = 6 < 7$ on $W_3^{(L)}$) confirms exact degree-sharpness of Theorem 2B at $d = 2$. |
| **`P42` / `P43` / `P50`** (Hamidoune vertex-transitive/non-Abelian `B-Hall`, $\Delta^+ \le 2$, 2-regular `PB(k)`) | Theorem 2A extends Hamidoune atom submodularity (`P50`) to exact all-$m$ ball growth $|B_m^+(e)| \ge \min(m,q)d+1$ and all-$\beta$ Sinkhorn majorization for **ALL finite non-Abelian Cayley `QFree(q)` digraphs**. Theorem 2B strictly generalizes both `P42` ($\Delta^+ \le 2$, capped at $q+1$) and `P43` ($2$-regular only) to **pointwise $|B_m^+(v)| \ge 2\min(m, q) + 1$** and all-$\beta$ `Conj B6-PF` closure on **ALL arbitrarily irregular $\delta^+(D) \ge 2$ digraphs**. |
| **`W01`–`W33`, `W35`–`W39`, `W41`, `W44`–`W51`, `D01`–`D56`** | None of the fractional/spectral/moment-cone/host-tower/single-atom walls block `Conj B6-PF`: `Conj B6-PF` operates strictly on shortest-path distance matrices $d_D$ and Perron–Frobenius spectral radii $\rho(e^{-\beta d_D})$ (escaping `W51`/`D13`/`D16` spectral/fractional barriers and `W43` single-root atom losses via global Perron–Frobenius eigenaveraging). |
