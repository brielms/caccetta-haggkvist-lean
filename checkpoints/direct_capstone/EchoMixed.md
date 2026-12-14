# Pricing the two directions of a nonedge independently

**CH(3) remains open.** [EchoLiteral](DirectCH/EchoLiteral.lean)
gives two sufficient tests. For the direct test let $G$ be loopless
on $n>0$ vertices with minimum outdegree at least $r>0$ and $n\le3r$.
With the score defined below, a single choice of prices satisfying
$$
                       S(\mathbf1,\mathbf1;x,y)>-2n
$$
gives a directed cycle of length at most $\lceil n/r\rceil$.
The test uses both price assignments on the original graph. The
second test only needs to work in one orientation of a smallest
completed shifted failure. There the two central weights can differ.

## An exact row identity

Write $A$ for the adjacency matrix, $O_i$ for row $i$, $E$ for the
matrix of distinct nonadjacent pairs, and $Z_i$ for its row $i$.
Let $F\le E$ select pairs with two-step walks in both directions.
Use positive endpoint weights $u$ and intermediate weights $w$.
Compute [coverage prices](DirectCH/SquareRate.lean) $h_{ij}$ on
$j\in O_i$ using demand $w$ and the cost
$$
      c_i(T)=u\left(Z_i\cap\bigcup_{j\in T}O_j\right).
$$
Require positive prices on arcs. In [EchoFirst](DirectCH/EchoFirst.lean)
this follows for **every** positive assignment on a first shifted
failure. A zero rate would give an arc $i\to j$ with
$O_j\subseteq O_i\setminus\{j\}$, contradicting the equalizer equations.

For $k\in Z_i$ let $p_{ik}=\max_{i\to j\to k}1/h_{ij}$, with
empty maximum zero. [EchoMass](DirectCH/EchoMass.lean) proves
$$
                   \sum_{k\in Z_i}u_kp_{ik}=w(O_i).               \tag{1}
$$
The price decomposition attains the coverage cost on strict
sublevel sets. Group targets by the cheapest first arc reaching
them. At each price level the newly covered endpoint mass equals
that price times the intermediate mass entering at that level.
Multiplying by the reciprocal gives (1).

If $f_k\le g_j$ along every path in this row ending in $Z_i$, then
[EchoTest](DirectCH/EchoTest.lean) gives
$$
                 \sum_{k\in Z_i}u_kp_{ik}f_k
                      \le\sum_{j\in O_i}w_j g_j .
$$
Subtract both functions from a common upper bound, use the
nonnegative transfer and cancel the constant by (1). This works for
signed functions and removes the earlier $h\ge1/2$ requirement.

## Independent assignments

Set $R(u,w)_{ik}=u_k(1-p_{ik})$ on $E$ and zero elsewhere.
Use a second assignment $(b,a)$ with prices $p'$. In a 3-free graph
the square reciprocal bound controls $p'_{ki}$ by the reverse price
on $j\to i$ in the reversed graph, using $F$ as the target set.
Testing each row against $p'_{ki}$ and summing yields
$$
      \sum_{ik\in E} b_i u_k p_{ik}p'_{ki}\le w^\top F a.
$$
Expanding the product and using (1) twice gives
[EchoMixed](DirectCH/EchoMixed.lean)'s four-vector comparison
$$
 \operatorname{tr}(R(u,w)R(b,a))+b^\top Aw+u^\top Aa
                 \le b^\top Eu+w^\top Fa.                         \tag{2}
$$

For signed changes $x,y$ with $u\pm x,w\pm y$ strictly positive put
$$
 S(u,w;x,y)=\operatorname{tr}(R(u+x,w+y)R(u-x,w-y))
                    +x^\top Ex+y^\top Ey-2x^\top Ay .
$$
Using $F\le E$ in (2), [EchoBalance](DirectCH/EchoBalance.lean)
cancels the linear changes to obtain
$$
             S(u,w;x,y)\le u^\top Eu+w^\top Ew-2u^\top Aw.         \tag{3}
$$
When $u=w$ and $3Aw\ge (\sum_i w_i)\mathbf1$, the right side
is at most $-2\sum_i w_i^2$. Taking $w=\mathbf1$ proves the direct
test by contradiction.

## What remains at a minimal failure

On a smallest shifted failure, complete the graph and use the row
sums $w$ and column sums $u$ of $(I+3A-J)^{-1}$. They have the same
total $W>0$ and satisfy
$$
             w+3Aw=u+3A^\top u=(W+1)\mathbf1.
$$
Thus (3) and the [inverse identity](DirectCH/SquareInverse.lean) give
$$
             S(u,w;x,y)+\tfrac13\|u-w\|^2\le -2W<0.               \tag{4}
$$
This holds for every admissible split, in both orientations.
To finish via `literal_CH3_of_split_prices` one must construct a
split in at least one orientation for which the left side of (4)
is nonnegative. `SplitThrough` is an open hypothesis.

## Two exact sign changes

[check_echo.py](check_echo.py) checks prime, maximal 3-free graphs,
the price witnesses, (1), the score bounds and the signs using exact
arithmetic. Index the bit rows from zero. Let $T_{ij}(w)$ transfer
$9/10$ of the smaller of $w_i,w_j$ from $j$ to $i$. The symbol
denotes the signed change alone. In both examples the changes have
zero total.

* On the nine-vertex control $S(w,w;0,0)<0$ in both orientations.
  Taking $x=y=T_{5,8}(w)$ in the displayed orientation makes
  $S(w,w;x,y)>0$. Also $S(u,w;0,0)>0$.
* On the twelve-vertex control $S(u,w;0,0)<0$ in both orientations.
  The smallest mixed price is $578/1567<1/2$. The discrepancy term
  already pays for this negative value. Even without that term,
  $x=0$ and $y=T_{4,7}(w)+T_{11,1}(w)$ give $S(u,w;x,y)>0$
  in the displayed orientation.

These controls use $w+3Aw=u+3A^\top u=c\mathbf1$ with $W>c$.
They show why the choice of weights matters. Neither is a shifted
failure. Indeed (3) with the discrepancy added has upper bound
$2W(W-c)$ here. Allowing one demand vector to tend to zero can
approach that upper bound, so unrestricted split success on such
controls alone supplies little evidence for the missing step.
