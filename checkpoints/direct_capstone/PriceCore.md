# Continuous-price layer-cake credit, the 4-free cheap core, and non-Eulerian `CH(3)`

**CH(3) remains open.** [PriceCore](DirectCH/PriceCore.lean) bridges the
two-weight coverage prices of [EchoLiteral](DirectCH/EchoLiteral.lean)
with the multi-residual contraction of
[MultiResidualBCCT](DirectCH/MultiResidualBCCT.lean).

## Two-weight `EC / CE` layer-cake credit

Let $D$ be 3-free with positive endpoint weights $w$ and intermediate
weights $v$, forward coverage prices $h_{ij} > 0$ on $O_i$, reverse
prices $g_{ji}$ on $I_j$ (targeting square diagonals $F$), and quotes
$p_{ik} = \max_{i\to j\to k} 1/h_{ij}$. For every vertex $i$ and every
threshold $\tau > 0$, [`ec_layerCake_credit`](DirectCH/PriceCore.lean)
proves
$$
  \sum_{\substack{j\in O_i\\ h_{ij}>\tau}}
    v_j\left(\frac{h_{ij}}{\tau}-1\right)\max(0,\tau-g_{ji})
  \;\le\;
  \sum_{\substack{k\in Z_i\\ p_{ik}<1/\tau}}
    w_k\left(\frac{1}{\tau}-p_{ik}\right)\max(0,\tau-p_{ki}).
$$
Peeling each distinct level $L > \tau$ via `Rates.suffix` and
`Rates.dominated` gives exact level coverage $L\,v(S) \le w(U_L \cap N^+(S))$
on $U_L = \{k \in Z_i : p_{ik} = 1/L\}$. On every $j \in T_L$ and
$k \in U_L$ with $j \to k$, `SquarePrice.reciprocal` bounds
$p_{ki} \le g_{ji}$, and `transfer` transfers $\max(0,\tau-g_{ji})$ to
$\max(0,\tau-p_{ki})$. Summing at $\tau = 1$ yields
[`ec_credit_global`](DirectCH/PriceCore.lean), crediting every `EC` arc
($h_{ij} > 1 > g_{ji}$) directly into the $(p_{ik} < 1, p_{ki} < 1)$
positive quadrant of `EchoMixed`.

As an immediate 4-line corollary, [`both_quote_gt_one_forces_ce`](DirectCH/PriceCore.lean)
shows that any nonedge $(i,k)$ with both $p_{ik} > 1$ and $p_{ki} > 1$
forces both witness arcs to be `CE` arcs ($h < 1 < g$).

## The universal 4-free cheap core

Define the cheap core $D_{<1} = \{i \to j \in A(D) : h_{ij} g_{ji} < 1\}$.
Around every directed 4-cycle $a \to b \to c \to d \to a$, applying
`SquarePrice.reciprocal` to opposite arc pairs gives
$(h_{ab} g_{ba})(h_{cd} g_{dc}) = (h_{ab} g_{dc})(h_{cd} g_{ba}) \ge 1$.
Hence [`cheapCore_fourFree`](DirectCH/PriceCore.lean) proves $D_{<1}$ is
unconditionally 4-free, and
[`cheapCore_threeFold_seymour`](DirectCH/PriceCore.lean) applies
`MultiResidualBCCT` ($k = 3$) directly to $D_{<1}$ for every nonnegative
weighting $\mu$:
$$
  \exists x,\qquad 3\,\mu\bigl(N^+_{D_{<1}}(x)\bigr) \le \mu\bigl(R_{\le 3}^{D_{<1}}(x)\bigr).
$$
The same opposite-arc bound yields
[`cheap_twoStep_disjoint_backHigh`](DirectCH/PriceCore.lean): on every
directed 4-cycle $i \to j \to k \to l \to i$, $h_{jk} < \tau$ forces
$g_{il} > 1/\tau$.

## Eulerian and equitable 2-block non-Eulerian `CH(3)`

Applying `MultiResidualBCCT` ($k = 2$, weighted Seymour's Second
Neighborhood Conjecture) to a 3-free digraph $D$ gives
[`weighted_snc_threeFree`](DirectCH/PriceCore.lean): for every $\mu \ge 0$,
some vertex satisfies $2\mu(O_v) + \mu(I_v) + \mu_v \le \sum_x \mu_x$.

* [`weighted_CH3_of_eulerian`](DirectCH/PriceCore.lean) and
  [`literal_CH3_of_eulerian`](DirectCH/PriceCore.lean) immediately close
  weighted and literal `CH(3)` whenever $d^+(v) \le d^-(v)$ at every
  vertex.
* [`weighted_CH3_of_equitable_twoBlock`](DirectCH/PriceCore.lean) extends
  this to every equitable non-Eulerian 2-block partition $V = S \sqcup S^c$:
  weighted `SNC` on $D[S]$ and $D[S^c]$ forces $P_{00}, P_{11} < 1/3$,
  making the $2 \times 2$ block `SNC` matrix $J - 2P - P^\top$ a Z-matrix
  with nonpositive determinant whenever $3r \ge W$, producing positive
  block multipliers contradicting `weighted_snc_threeFree`.

## Harmonic-mean split admissibility

On a minimal shifted failure `ShiftFirst D 3` with equalizers
$u = \text{forward}(D^\top)$ and $w = \text{forward}(D)$, the harmonic
mean $H_i = 2u_i w_i / (u_i + w_i)$ defines signed changes
$x = u - H$, $y = w - H$ whose plus side $(2u^2/(u+w), 2w^2/(u+w))$ and
single-weight minus side $(H, H)$ are unconditionally positive
([`harmonic_laws_exist`](DirectCH/PriceCore.lean)). This annihilates
period-$1/3$ sawtooth null-modes on $C_\infty$ identically and reduces
literal `CH(3)` to [`HarmonicThrough`](DirectCH/PriceCore.lean)
([`literal_CH3_of_harmonic_split`](DirectCH/PriceCore.lean)).
