# Directed squares, residuals and the cost of the two diagonals

**Literal theorem.** Let $G$ be loopless on $n>0$ vertices, with
minimum outdegree at least $r>0$ and $n\le3r$. For every directed
square $a\to b\to c\to d\to a$, require $B$ to meet **both**
$\{a,c\}$ and $\{b,d\}$. If
$$
                         8|B|^2\le n^2 ,
$$
then $G$ contains a directed cycle of length at most $\lceil n/r\rceil$.
The two intersections need not use the same choices from square to
square. Merely meeting every square once is a weaker hypothesis.

[DiagonalLiteral](DirectCH/DiagonalLiteral.lean) also proves the result
if a fractional vertex cover of the diagonal graph has total weight
at most $207n/614$. Give each vertex a number in $[0,1]$ and require
the two numbers on each diagonal to sum to at least one. Neither
theorem needs an indegree or regularity assumption.

**CH(3) remains open.** Below are two different estimates for the
same square diagonals. The degree theorem uses two prices along a
path. The residual argument also applies to the stronger three-fold
Seymour question and to larger cutoffs. Its cost depends on which
directions need restoring.

## Pricing the square diagonals

Let $D$ be 3-free. Write $A$ for its arcs, $E$ for ordered distinct
nonadjacent pairs and $F\subseteq E$ for those pairs having a two-step
path **in both directions**. The latter pairs are precisely the square
diagonals. Use nonnegative vertex weights $w$, total $W$, and let
$r$ be a lower bound on the outgoing weights. Take $t\ge0$ with
$2t^2\le1$. Choose discounts $0\le z_i\le tw_i$, and write
$v_i=tw_i-z_i$, $Z=\sum_i z_i$. Require
$$
             v_i v_j\le z_iw_j+w_i z_j\qquad ((i,j)\in F).
$$

[DiagonalInduction](DirectCH/DiagonalInduction.lean) proves
$$
   \boxed{(2+2t)Wr+\sum_iw_i^2\le W^2+2(W-r)Z.}                 \tag{1}
$$

To prove it, apply (1) inductively inside each nonempty
$S\subseteq O_i$. Some $j\in S$ has outgoing weight in $S$ at most
$(1-t)w(S)+z(S)$. Indeed $2(1+t)(1-t)\ge1$ and the assertion follows
from (1) with the internal minimum. Zero mass is immediate.
Exits from $j$ outside $S$ are in $O_i\setminus S$ or in $B_i(S)$,
the nonneighbors of $i$ reached from $S$. Thus
$$
                  v(S)\le w(B_i(S))+w(O_i)-r .
$$

Write $m_{xy}(L)=\sum_{ij\in L}x_i y_j$, with $m_x=m_{xx}$.
In the [two-price path inequality](DirectCH/PathTags.lean) the first
mask can be $E$ and the opposite mask can be $F$, since each conflict
is a directed square. Therefore
$$
       2m_{wv}(A)\le m_w(E)+m_v(F)+2(m_w(A)-Wr).
$$
The discount condition gives $m_v(F)\le2m_{zw}(E)$. The two terms
involving $z$ combine as
$$
 m_{wz}(A)+m_{zw}(E)
 =\sum_j z_j(W-w_j-w(O_j))\le (W-r)Z .
$$
Substitute $m_w(E)=W^2-2m_w(A)-\sum w_i^2$ and $m_w(A)\ge Wr$ to
obtain (1). [DiagonalPrices](DirectCH/DiagonalPrices.lean) checks the
calculation.

### Consequences at $3r\ge W>0$

Equation (1) implies $(2t-1)W<4Z$. The strict inequality uses
$\sum w_i^2>0$.

* Take $t=1/\sqrt2$ and $z_i=(1-t)w_i$ on a diagonal cover $B$,
  zero elsewhere. A pair with exactly one end in $B$ has price
  product $t(2t-1)w_iw_j=(1-t)w_iw_j$. Two ends in $B$ also pass.
  Thus $w(B)>W/\sqrt8$.
* For a fractional cover $f$ take $t=707/1000$ and
  $z_i=(307/1000)f_iw_i$. On a diagonal the two coefficients of
  $w_i,w_j$ in $v_i,v_j$ sum to at most $1107/1000$, so their product
  is at most $(1107/2000)^2<307/1000$. This gives
  $614\sum_i f_iw_i>207W$.

[DiagonalCover](DirectCH/DiagonalCover.lean) proves both weighted
statements. With no directed squares, $z=0$ works at $t=1/\sqrt2$,
giving $(2+\sqrt2)Wr+\sum w_i^2\le W^2$ unconditionally.

## Keeping the signs in the Duplex inequality

[DiagonalProduct](DirectCH/DiagonalProduct.lean) is a second estimate
with the same masks. Use positive $w,v$ as endpoint and intermediate
prices. For the forward coverage prices $h_{ij}$ of the
[Duplex argument](DuplexDegree.md), use demand $v_j$ and target
weights $w_k$. Set $p_{ik}=\max_{i\to j\to k}1/h_{ij}$, or zero
if the path set is empty. If all $h_{ij}\ge1/2$ on arcs, then
$$
 2m_{wv}(A)+\sum_{ik\in E} w_iw_k(1-p_{ik})(1-p_{ki})
                 \le m_w(E)+m_v(F).                           \tag{2}
$$
Here $p_{ik}$ can exceed one. The transfer only needs
$2-p_{ki}\ge0$. Each opposite arc uses the reverse price computed
on $F$, which still satisfies the reciprocal bound since the two
arcs and two transitions form a square.

For $v=w$ and constant outgoing weight $r$, the ordinary child
estimate gives the required lower bound on $h$. If $3r\ge W$,
[DiagonalSigned](DirectCH/DiagonalSigned.lean) obtains
$$
 \sum_{ik\in E} w_iw_k(1-p_{ik})(1-p_{ki})
          +m_w(E\setminus F)+2\sum_iw_i^2\le0 .                \tag{3}
$$
Thus the negative products must pay even for the missing pairs
outside $F$. The remaining obstacle on this route is to rule out
that much imbalance between the two directions.

## The residual argument

Let $\Gamma$ denote closed outgoing expansion, so $\Gamma^j X$
includes $X$. Put
$$
 \Psi_k(X)=\sum_{j=1}^{k-1}|\Gamma^j X\setminus X|,\quad
 R_i(x)=\bigcap_{w:\,x\in\Gamma^i\{w\}}H_w .
$$
The strict-drop problem asks whether
$\Psi_k(\Gamma X)<\Psi_k(X)$ can hold for every nonempty proper $X$.
The previous proof required the reflexive oriented extension $H$ to
contain all walks through length $k-1$. This conflicts with square
diagonals at $k=3$.

### Dropping one layer from the extension

[MultiResidualBCCT](DirectCH/MultiResidualBCCT.lean) now proves
`multiResidual_bcct_radius`. For $k\ge3$ it suffices that $H$ contain
walks through length $k-2$ and be saturated for $\Psi_k$. Saturation
means adding any set of entries to one row without creating an
opposite pair cannot decrease its potential. The same bound holds,
$$
       \sum_{i=1}^{k-1}\sum_x\Psi_k(R_i(x))
                \le (k-1)\sum_x\Psi_k(H_x).                   \tag{4}
$$
The last residual need not contain its root. The key observation is
that if $b\in R_i(x)$ reaches $x$ within $i$ steps, then $b=x$.
Otherwise take the first step $b\to z$ on a shortest such path.
The residual gives $H(z,b)$ whereas $H$ contains $b\to z$.
This prevents a collision of the two images in the tournament proof.
A missing self entry in the last residual cannot appear in any of its
boundaries either, since the boundary radii are at most $k-1$.
The saturation and submodularity argument then goes through unchanged.

### Restoring directions

Prescribe a reflexive oriented relation $P$ containing all walks
through length $k-2$. Minimize $\sum_x\Psi_k(H_x)$ over oriented
extensions of $P$. For each $i$ the expanded rows
$A_i(x)=\Gamma^i R_i(x)$ are oriented, but they can lose entries of
$P$. Restore all of $P$ and delete the opposite entries. Each deleted
entry has a distinct newly added reverse entry. The sum of row sizes
cannot decrease. Thus the increase in total potential is at most
$$
        C_i=\sum_x\sum_{j=1}^{k-1}
              |\Gamma^j P_x\setminus\Gamma^j A_i(x)|.
$$
Under strict drop, each nonempty $R_i(x)$ saves at least $i$ units.
Indeed $x$ has a parent, by applying strict drop to $V\setminus\{x\}$.
That parent cannot lie in $\Gamma^{i-1}R_i(x)$ by the shortest-path
observation and the absence of short cycles. Minimality, (4) and
the restoration bound now give
$$
    \boxed{\sum_{i=1}^{k-1}i\,|\{x:R_i(x)\ne\varnothing\}|
                            \le\sum_{i=1}^{k-1} C_i.}           \tag{5}
$$
See [DiagonalRows](DirectCH/DiagonalRows.lean),
[DiagonalRaw](DirectCH/DiagonalRaw.lean) and
[DiagonalOptimum](DirectCH/DiagonalOptimum.lean). The result assumes
at least two vertices and no closed walks through length $k-1$.

### A test using only balls and a diagonal cover

For a $(2k-3)$-free graph choose $B$ meeting every pair joined in
both directions by walks of length $k-1$. Prescribe all walks through
length $k-2$ and all length-$(k-1)$ walks ending outside $B$.
This gives an oriented $P$. A row $x$ of layer $i$ is unaffected
unless some walk of length **exactly** $k-1-i$ leads from $x$ into $B$.
Indeed, split a walk of length at most $k-1$ after all but its last
$i$ steps, or at the root for shorter walks. The splitting vertex lies
in the residual unless a required last-layer entry is missing. This
can only happen for a longest walk with its splitting vertex in $B$.
[DiagonalMask](DirectCH/DiagonalMask.lean) and
[DiagonalCharge](DirectCH/DiagonalCharge.lean) give the general cost.

At three write $L_j(x)=\Gamma^j\{x\}$. For $i=1$ the raw row already
contains $L_1(x)$, so the two missing layer sizes together are at
most $|L_4(x)\setminus L_2(x)|$. At $i=2$ the raw row may be empty,
which also loses two units of saving. Thus (5) forces
$$
 3n\le
   \sum_{x:O_x\cap B\ne\varnothing}|L_4(x)\setminus L_2(x)|
   +\sum_{x\in B}\big(|L_3(x)|+|L_4(x)|+2\big).                \tag{6}
$$
Each parent in the first sum is counted only once. This is
`square_bound` in [DiagonalThree](DirectCH/DiagonalThree.lean).

A strict violation of (6) on the input alone rules out strict drop
on that input. To obtain three-fold Seymour, use the following
stronger test. In **every** 3-free subgraph of order at least two
and minimum outdegree at least two, allow any choice of $B$ violating
(6), evaluating the balls in that subgraph. Both vertices and arcs
may be removed. [AllQFoldSeymour](DirectCH/AllQFoldSeymour.lean)
localizes the minimality reduction to subgraphs, and
[DiagonalCore](DirectCH/DiagonalCore.lean) proves that the test gives
some $x$ with at least $3|O_x|$ other vertices reachable within three
steps. This test is separate from the single-cover degree theorem at
the start of this note.
