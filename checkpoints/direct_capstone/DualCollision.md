# Dual price collisions and their limits

**Update.** [CrossTwenty](CrossTwenty.md) disproves both A and B on
the same 20-vertex circulant, even with strict first-band inequalities.
The original 43-graph sweep below records the scope of the earlier
tests. The counterexample uses unequal shifted row margins. It does
not refute the first-failure test or the three-cycle bound.

**Follow-up.** [CrossPivot](CrossPivot.md) gives an exact order-16
prime obstruction to extending the 19 canonical tests in section 4
to a fixed choice of forward weights. Changing the equalizer repairs
the obstruction. Both A and B pass that example. The suffix assertion
in section 1 and the implications of A and B for cutoff three are now
formalized in Lean.

This note records a systematic falsification sweep of the dual combinatorial
collision program around [TransportLimit](DirectCH/TransportLimit.lean),
[TransportThreshold](DirectCH/TransportThreshold.lean),
[TransportFloor](DirectCH/TransportFloor.lean),
[TransportFlow](DirectCH/TransportFlow.lean),
[CrossCuts](CrossCuts.md), and [CrossCover](CrossCover.md).
No Lean files are modified. Every counterexample and bound below was computed
on Colab with exact MILP (`scipy.optimize.milp`), exact s-t min-cut cutting
planes (`networkx` + `highs`), and high-precision conic programming (`CLARABEL`).

## 0. Summary

Eight tempting intermediate lemmas along the dual collision route are
**falsified** with explicit counterexamples. Two remarkably clean universal
conjectures at $q=3$ **survived every adversarial test** across 43 graphs
(including sparse $3$-free `ShortReturnComplete` circulants, irregular sparse
mutations, `BLOCK`, all 10 `CASES`/`NO_MOVE` controls, and non-prime blowups).

| # | Proposed lemma / route | Status | Exact obstruction or floor |
|---|---|---|---|
| 1 | Pure threshold-1 cheap-arc collision ($w(X_i) > \frac{3O_i(I_i-O_i)}{O_i-w_i} \implies \exists l,\, w(B_l) \ge s_l$) | **Falsified** | `CASE4_n17`: $\gamma_1=0.5233$ (2-sided $0.9030$); `CASE7_n16`: $0.6439$; `NOMOVE1_n13`: $0.7945$. Even optimal $(h^*,g^*)$ has $\max_l w(B_l)/s_l < 1$ on 6/10 controls. |
| 2 | Fixed global endpoint distributions ($\alpha=\beta\in\{sw,1,s,1/s,(I-O)_+\}$ or $(sp,sw)$) | **Falsified** | Every one drops below $1$ on 7–10 of the 10 controls. |
| 3 | Single-arc collision (`1arc_con ≥ 1`, `1arc_amg ≥ 1`, or `1arc_con_flr ≥ 1`) on `Prime + SeparatedHeads + ShortReturnComplete` graphs | **Falsified** | 44-vertex disjoint-wave prime surgery of $C_4[\text{CASE3}_{11}]$: `1arc_con = 0.8735`, `1arc_amg = 0.8658`, `1arc_con_flr = 0.9387 < 1` (global $\rho = 1.0630$ uses 7 left and 6 right vertices across all 4 blocks). |
| 4 | Dropping `first_band_cut` (`3-free + ShortReturnComplete + s > 0` alone) | **Falsified** | $C_{10}(1,2,3)$ with $w$ supported on induced $C_5=\{1,3,5,7,9\}$ gives $\rho=0.8432 < 1$; `CASE4_n17` gives $\rho=0.9297 < 1$. |
| 5 | `first_band_cut` alone (without `price_floor`) $\implies \rho_{\mathrm{AMGM}} \ge 1$ at $q=3$ | **Falsified** | `CASE3_n11` inside its `FBC` polytope gives $\rho_{\mathrm{AMGM}}=0.9941 < 1$ (while $\rho_{\mathrm{conic}}=1.1996$ and $\rho_{\mathrm{AMGM,flr}}=1.3313$). |
| 6 | Linear AM-GM ($h_t+g_t \ge 2$, even per-band scaled $h_t/c_t + c_t g_t \ge 2$) at $q \ge 4$ | **Falsified** | $q=4,5,6$ substituted cycles: unscaled AM-GM $=0.9990, 0.9994, 0.9996$; per-band scaled $=0.9990, 0.9985, 0.9961$; conic $\rho = 1.0016, 1.0005, 1.0003 > 1$. |
| 7 | `CrossCover` pure price reductions ($0 \le a \le w$, $d \ge 0$) under `FBC` on **prime** graphs | **Falsified** (general `FBC` $w$) | On prime `CASE4_n17`, 1/15 extreme points of its `FBC` polytope fails reductions in both directions (unrestricted $a\ge 0$ still passes 15/15). On canonical $w=(I+3A)^{-1}\mathbf 1$, 19/19 prime graphs tested still pass reductions. |
| 8 | Unrestricted `CrossCover` ($a \ge 0, d \ge 0$) under `FBC` without `Prime` / equalizer | **Falsified** | On non-prime `BLOCK` ($n=14$), 9/15 `FBC` extreme points fail reductions and 4/15 fail even unrestricted `CrossCover` in both directions ($\min=-0.001996$). |
| **A** | **Survivor A (linear at $q=3$):** `3-free + ShortReturnComplete + first_band_cut + price_floor` $\implies \rho_{\mathrm{AMGM}} \ge 1$ | **Refuted** | [Order 20](CrossTwenty.md). The original sweep found no counterexamples in 43 graphs. |
| **B** | **Survivor B (conic at $q=3$, no `price_floor`):** `3-free + ShortReturnComplete + first_band_cut` $\implies \rho_{\mathrm{conic}} \ge 1$ | **Refuted** | [Order 20](CrossTwenty.md). The original sweep found no counterexamples in 43 graphs. |

---

## 1. Two free sharpenings already implicit in `DirectCH`

An arbitrary reciprocal pair $(h,g)$ witnessing `Joint.radius < 1` does not
automatically satisfy `price_floor`. However, at $q=3$ on a completed first
failure (`ShiftFirst D 3`, `ShortReturnComplete D 3`, canonical weights
$w = \text{weights } D\ 3 > 0$ with $w_i + 3O_i = W + 1$ and $s_i = 2O_i - I_i$),
the explicit cut-rate prices $(h^{\mathrm{cut}}, g^{\mathrm{cut}})$ produced by
`SquarePrice.prices` ([SquarePrice.lean](DirectCH/SquarePrice.lean)) already
satisfy **all** of the following simultaneously:

1. **Free $-1$ budget margin with guaranteed `price_floor`:**
   By `Prices.cap`, `reciprocal`, `row_sum`, and `price_floor`
   ([TransportFloor.lean](DirectCH/TransportFloor.lean)):
   $$
   \sum_{j:i\to j} w_j h^{\mathrm{cut}}_{ij} \le w(\mathrm{holes}(i)) = s_i - 1, \qquad
   \sum_{k:k\to l} w_k g^{\mathrm{cut}}_{kl} \le s_l - 1, \qquad
   h^{\mathrm{cut}}_{ij} g^{\mathrm{cut}}_{kl} \ge 1, \qquad
   h^{\mathrm{cut}}_{ij} \ge L_i := \frac{2O_i + w_i}{3O_i}.
   $$
   Setting $X_i = \{j \in N^+(i) : h^{\mathrm{cut}}_{ij} < 1\}$, whenever
   $I_i + 1 > O_i$ (in particular even at $I_i = O_i$), we automatically get
   $O_i > w_i$ and the strengthened cheap-set lower bound
   $$
   w(X_i) \ge \frac{3O_i(I_i - O_i + 1)}{O_i - w_i}.
   $$

2. **Two-sided `SquareRate` suffix window on $X_i$:**
   Because `SquareRate.rates` ([SquareRate.lean](DirectCH/SquareRate.lean)) peels
   maximum-marginal-rate subsets of a submodular coverage cost, the assigned rates
   are non-increasing. Hence $X_i$ is a suffix of the decomposition, so combining
   `Rates.total` with `first_band_cut` gives
   $$
   \frac{w_i + 2w(X_i)}{3} \le w\bigl(N^+(X_i) \setminus N^+(i)\bigr)
   = \sum_{j \in X_i} w_j h^{\mathrm{cut}}_{ij} < w(X_i).
   $$

---

## 2. Falsifications of single-threshold and single-arc collisions

### 2.1 Pure threshold-1 cheap-arc collision fails on 3 of 10 benchmark controls

On the 10 prime irregular controls (`CASES[0..7]` and `NO_MOVE[0..1]` from
[check_transport_reversal.py](check_transport_reversal.py)), we solved the exact
MILP minimizing $\gamma_1 := \max_l w(B_l)/s_l$ over all binary choices
$\{X_i \subseteq N^+(i)\}$ satisfying $w(X_i) \ge \frac{3O_i(I_i-O_i)}{O_i-w_i}$
for every $i$ with $I_i > O_i$, together with the two-sided variant $\gamma_1^{\mathrm{2s}}$
(also requiring $Y_l \subseteq N^-(l)$ disjoint from $X_i$ across $4$-cycles with
$w(Y_l) \ge 2(I_l - O_l)$).

| Control | $n$ | $\rho$ | $\rho_{\mathrm{flr}}$ | $\gamma_1$ (1-sided) | $\gamma_1^{\mathrm{2s}}$ (2-sided) | $\max_l w(B_l)/s_l$ at $(h^*,g^*)$ |
|---|---:|---:|---:|---:|---:|---:|
| `CASE0_n12` | 12 | 1.28014 | 1.28014 | $\infty$ ($L_iO_i \ge s_i$) | $\infty$ | **0.6056** |
| `CASE1_n11` | 11 | 1.32400 | 1.32400 | $\infty$ | $\infty$ | 1.2065 |
| `CASE2_n16` | 16 | 1.51480 | 1.51480 | $\infty$ | $\infty$ | **0.7403** |
| `CASE3_n11` | 11 | 1.19497 | 1.19574 | $\infty$ | $\infty$ | 1.0064 |
| `CASE4_n17` | 17 | 1.06124 | 1.06124 | **0.52333** | **0.90301** | **0.6695** |
| `CASE5_n15` | 15 | 1.27683 | 1.27683 | 1.46262 | $\infty$ | 1.0568 |
| `CASE6_n12` | 12 | 1.26696 | 1.26696 | $\infty$ | $\infty$ | 1.0083 |
| `CASE7_n16` | 16 | 1.05298 | 1.05298 | **0.64394** | **0.85925** | **0.9360** |
| `NOMOVE0_n17` | 17 | 1.40778 | 1.40778 | $\infty$ | $\infty$ | **0.7939** |
| `NOMOVE1_n13` | 13 | 1.14239 | 1.14239 | **0.79452** | **0.96109** | **0.8519** |

**Diagnosis:** On near-balanced graphs, optimal dual prices hover tightly around
$1$ (e.g., $h^* \in [0.85, 1.35]$, $g^* \in [0.82, 1.51]$ on `CASE4_n17`).
Binary thresholding at $\tau=1$ discards vertices with $I_i \le O_i$ (the optimal
left witness on `CASE7_n16` is vertex 5, which has $I_5 - O_5 = -0.0088 < 0$),
discards the `SquareRate` suffix bound $w(N^+(X_i)\setminus N^+(i)) < w(X_i)$
(every $X_i$ in the $\gamma_1$ counterexamples had expansion ratio in $[1.0, 3.9]$),
and throws away the reciprocal constraints from arcs with $h_{ij} \ge 1$.

### 2.2 Fixed global endpoint weightings fail; single-arc collision fails on prime graphs

On all 10 benchmark controls, every simple fixed global endpoint distribution
($a=b=sw$, $a=b=\mathbf 1$, $a=b=s$, $a=sp, b=sw$, $a=b=1/s$, $a=b=(I-O)_+$)
scored strictly below $1$ on 7–10 of the 10 graphs.

Conversely, on all 10 benchmark prime controls (and 8 mined prime irregular graphs
on $n \le 17$), even a **single-arc** AM-GM test (`1arc_amg`: only one left vertex
$i$ and one right vertex $l$ with $l \to i$ active) exceeded $1$ (`1.037`–`1.288`).
On the non-prime repeated block $C_4[\text{CASE3}_{11}]$ ($n=44$), single-arc
collision dropped to `0.83049 < 1`.

To test whether `Prime` and `SeparatedHeads` salvage the single-arc bound, we
applied a **3-free, `ShortReturnComplete`-preserving disjoint-wave diagonal surgery**
to $C_4[F]$ (blocks $B_0, B_1, B_2, B_3$):
- Wave 1 picks $(u_1 \in B_0, w_1 \in B_2)$ and a nontrivial partition
  $B_1 = P_1 \sqcup Q_1$, deletes $u_1 \to P_1$ and $Q_1 \to w_1$, and adds
  $w_1 \to u_1$. Every deleted arc retains a $2$-path return ($p \to w_1 \to u_1$
  or $w_1 \to u_1 \to q$), and $u_1 \to x \to w_1$ is eliminated, preserving
  $3$-freeness and `ShortReturnComplete`.
- Wave 2 picks disjoint $(u_2 \in B_2, w_2 \in B_0)$ and $B_3 = P_2 \sqcup Q_2$,
  deletes $u_2 \to P_2$ and $Q_2 \to w_2$, and adds $w_2 \to u_2$.

Applying Wave 1 $= (u_1=0, w_1=5, P_1=\{0\})$ and Wave 2 $= (u_2=8, w_2=9, P_2=\{0\})$
to $C_4[\text{CASE3}_{11}]$ produces a **44-vertex counterexample** satisfying:
- $3$-free, `ShortReturnComplete`, `Prime`, `SeparatedHeads D`, `SeparatedHeads (revAdj D)`,
- strictly positive canonical equalizer $w = (I + 3A)^{-1}\mathbf 1 > 0$
  ($\min w = 0.000472$, $\sum w = 1.05760$, $\min s = 0.28528$),
- **yet every single-arc test fails:**
  - `1arc_con = 0.873516` (best pair $(39,3)$),
  - `1arc_amg = 0.865750`,
  - `1arc_con_flr = 0.938654` (even with `price_floor`, best pair $(15,31)$),
- while global $\rho_{\mathrm{conic}} = 1.062992$ and $\rho_{\mathrm{AMGM}} = 1.048877$,
  with optimal primal support spread across **7 left vertices**
  (`{0, 3, 7, 16, 26, 31, 38}`) and **6 right vertices**
  (`{4, 5, 20, 25, 30, 42}`) spanning all four blocks.

Thus neither global uniform averaging nor single-arc localization can prove
$\rho \ge 1$ on prime `ShiftFirst` graphs.

---

## 3. Role of `first_band_cut`, `price_floor`, and the $q \ge 4$ nonlinearity gap

1. **Without `first_band_cut`, $\rho < 1$ already occurs on $C_{10}(1,2,3)$.**
   Using alternating minimization between SOCP for $(h,g)$ and bisection LP for
   $w > 0$ (subject only to $s = 2O - I > 0$) across 33 $3$-free `ShortReturnComplete`
   graphs, 5 graphs achieved $\rho_{\mathrm{conic}} < 1$ and 8 achieved
   $\rho_{\mathrm{AMGM}} < 1$:
   - $C_{10}(1,2,3)$: $\rho_{\mathrm{conic}} = 0.84319$, $\rho_{\mathrm{AMGM}} = 0.78503$,
     attained by concentrating $w$ onto the induced $5$-cycle $\{1,3,5,7,9\}$
     (which has zero $4$-cycles), violating `first_band_cut` by $-0.4438$.
   - `CASE4_n17`: $\rho_{\mathrm{conic}} = 0.92967$, $\rho_{\mathrm{AMGM}} = 0.56640$,
     violating `first_band_cut` by $-0.5844$.

2. **Without `price_floor`, `first_band_cut` alone fails AM-GM at $q=3$.**
   On `CASE3_n11`, the `first_band_cut` polytope $\{w > 0 : \sum w = 1, s > 0, \text{FBC}\}$
   is wide (max coordinate span $0.3486$, mean $0.2831$). At
   $w = [0.0517, 0.0545, 0.1005, 0.2252, 0.0600, 0.0347, 0.1478, 0.1738, 0.0001, 0.0395, 0.1122]$,
   `first_band_cut` holds everywhere yet $\rho_{\mathrm{AMGM}} = 0.994103 < 1$.
   At that same weight, $\rho_{\mathrm{conic}} = 1.199576$ and adding `price_floor`
   lifts $\rho_{\mathrm{AMGM,flr}}$ to $1.331273$.

3. **At $q \ge 4$, linear AM-GM fails even with per-band scaling.**
   On the $q=4,5,6$ substituted cycles $C_{q+1}[C_{3q-1}(1,3), K_1^q]$ from
   [check_transport_limit.py](check_transport_limit.py):

   | $q$ | $n$ | Conic $\rho$ | AM-GM ($h_t+g_t \ge 2$) | AM-GM + `price_floor` | Per-band scaled ($h_t/c_t + c_t g_t \ge 2$) |
   |---:|---:|---:|---:|---:|---:|
   | 4 | 15 | 1.001609 | **0.999030** | **0.999030** | **0.998982** ($c_t=[0.989, 0.989]$) |
   | 5 | 19 | 1.000512 | **0.999379** | **0.999379** | **0.998523** ($c_t=[0.988, 0.986, 0.986]$) |
   | 6 | 23 | 1.000263 | **0.999584** | **0.999584** | **0.996065** ($c_t=[0.997, 0.986, 0.989, 0.986]$) |

   Thus any all-$q$ proof using reciprocal prices must keep the nonlinear
   constraint $h_t g_t \ge 1$ (or non-uniform thresholds within each band).

---

## 4. Sharpness tests on `CrossCover` (`2873b6f`, `d3505fa`)

[CrossCover.md](CrossCover.md) showed that on the non-prime order-14 control
`BLOCK` (module $M=\{0,7,\dots,13\}$), pure price reductions $0 \le a \le w$ with
column overloads $d \ge 0$ fail in both directions while unrestricted $a \ge 0$
succeeds (`+1806`), leaving open what happens on prime graphs and under weaker
weight hypotheses.

Using exact s-t min-cut cutting planes for the `CrossCover` LP in both
orientations:

- **Canonical weights $w = (I+3A)^{-1}\mathbf 1$ on prime graphs (19 tested):**
  All 10 benchmark controls, `C4[C4]_P16`, the 44-vertex prime `C4[CASE3]_P44`
  (where `CrossCover` already closes via $3F \le 2G$: $F=0.00023, G=0.00393$),
  and 7 prime `SeparatedHeads` perturbations of `BLOCK`/`CASE4_n17` **all passed**
  even under pure price reductions $0 \le a \le w$ (`0/19` fails in either
  reductions or unrestricted covers).
- **General `FBC`-feasible weights (15 random extreme points of the `FBC` polytope):**
  - Prime `CASE4_n17`: `1/15` fails pure reductions $0 \le a \le w$ in **both**
    directions, while unrestricted $a \ge 0$ passes `15/15` ($\min = +0.004767$).
  - Non-prime `BLOCK`: `9/15` fail pure reductions in both directions, and
    **`4/15` fail even unrestricted `CrossCover` ($a \ge 0, d \ge 0$) in both directions**
    ($\min = -0.001996$).
  - Prime `CASE3_n11`: `0/15` fail reductions or unrestricted covers.

**Diagnosis:** Because `CrossCover` freezes the outer endpoint weights to $w$
(rather than allowing independent $(a,b)$ as in `Joint.radius`), `first_band_cut`
alone cannot prove `literal_CH_of_cross_covers` ([CrossCollision.lean](DirectCH/CrossCollision.lean)):
a universal proof on `CrossCover` must use either `Prime`/`lost_heads` (to rule
out `BLOCK`'s module obstruction) or the canonical equalizer identity
$w_i + 3O_i = W + 1$, and must allow price increases $a_j > w_j$ unless canonical
weights prevent the `CASE4_n17` reduction failure.

---

## 5. Original formulations of the two refuted conjectures at $q = 3$

In the original sweep both formulations below
remained **$\ge 1.000000$ on the 43 tested graphs**, including `BLOCK` (where
unrestricted `CrossCover` failed on 4/15 `FBC` vertices), all 16 sparse $3$-free
`ShortReturnComplete` circulants with $d \le n/3$ (where `first_band_cut` has
large slack, e.g. $C_8(1,3)$, $C_{11}(1,2,4)$, $C_{12}(1,3,5)$, $C_{14}(1,2,3,5)$,
$C_{15}(1,2,4,6)$), and 12 irregular sparse `FBC`-feasible mutations:

- **Survivor A (linear / combinatorial):**
  For every $3$-free `ShortReturnComplete D 3` digraph and every weight $w > 0$
  with $s = 2O - I > 0$ satisfying `first_band_cut`,
  $$
  \rho_{\mathrm{AMGM,flr}}(D,w) := \inf\Bigl\{\max_{i,l}\Bigl(\frac{\sum_{j:i\to j} w_j h_{ij}}{s_i},\,
  \frac{\sum_{k:k\to l} w_k g_{kl}}{s_l}\Bigr) :
  h_{ij} \ge \frac{2O_i + w_i}{3O_i},\; g_{kl} \ge 0,\;
  h_{ij} + g_{kl} \ge 2 \text{ on } 4\text{-cycles}\Bigr\} \ge 1.
  $$
  Empirical minima: `1.000000` on tight circulants and $C_4[C_4,K_1^3]$; `1.000186`
  on $C_8(1,3)$; `1.000343` on $C_{12}(1,3,5)$; `1.028946` on `BLOCK`;
  $\ge 1.0192$ on all 10 `CASES`/`NO_MOVE`; $\ge 1.0436$ on all 12 irregular sparse
  mutations.

- **Survivor B (conic, no `price_floor`):**
  Same hypotheses without $h_{ij} \ge L_i$, replacing $h_{ij} + g_{kl} \ge 2$ by
  $h_{ij} g_{kl} \ge 1$: $\rho_{\mathrm{conic}}(D, w) \ge 1$.
  Empirical minima: `1.000000` on tight circulants and $C_4[C_4,K_1^3]$;
  `1.000007` on $C_8(5,7)$; `1.034567` on `BLOCK`; $\ge 1.0324$ on all irregular
  controls and mutations.

### Layer-cake combinatorial form of Survivor A

Integrating $X_i(u) := \{j \in N^+(i) : h_{ij} < u\}$ and its opposite set
$B_l(u) := \{k \in N^-(l) : \exists i, j,\ l \to i \to j \to k \to l,\ j \in X_i(u)\}$
over $u \in (0, 2)$ removes the threshold-1 loss without introducing nonlinearity:
from $h_{ij} + g_{kl} \ge 2$, $\sum_{j:i\to j} w_j h_{ij} < s_i$, and
$\sum_{k:k\to l} w_k g_{kl} < s_l$,
$$
\int_{L_i}^{2} w\bigl(X_i(u)\bigr)\,du > 2O_i - s_i = I_i \quad (\forall i \in V),
\qquad
\int_0^2 w\bigl(B_l(u)\bigr)\,du < s_l = 2O_l - I_l \quad (\forall l \in V),
$$
with $X_i(u) = \emptyset$ for $u \le L_i = \frac{2O_i + w_i}{3O_i}$.
The implication from this test to the three-cycle bound is formalized
in [CrossThree](DirectCH/CrossThree.lean). The order-20 example
prevents discharging its unrestricted premise.
