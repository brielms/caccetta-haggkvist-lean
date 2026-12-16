# A common transport matrix at cutoff three

**CH(3) remains open.** The missing step in
`literal_CH3_of_transport` is a matrix construction on completed prime
3-free graphs **with positive flat laws and separated heads in both
orientations**. The comparison permits a different positive scale on
each graph. Dropping the extra hypotheses gives a false premise even
allowing arbitrary scales and reversal. See the 128-vertex example below.

## The two opposing inequalities

Let $A$ have tails indexing rows, $H=I+3A-J$, and $B$ be row stochastic
and nonnegative. Row $i$ of $B$ can use $i$ or a successor of $i$.
For a real $k>0$ put
$$
 M_k(B)=-k\big[(I+B)H+H^\top(I+B^\top)\big]-(I-B)(I-B)^\top.
$$
The test `Scaled D B k` asks for $\langle M_k(B),G\rangle\ge0$ for
every Gram matrix $G$ that is entrywise nonnegative. A decomposition
$M_k=P+N$, $P$ positive semidefinite and $N$ entrywise nonnegative,
suffices. In vector formulas $v$ has a row for each vertex,
$G=vv^\top$, and $r=B^\top v$ is the array of arrivals.

[GramClash](DirectCH/GramClash.lean) proves the scalar consequence
$$
  2k(w+B^\top w)^\top H w+\|B^\top w-w\|^2\le0
  \qquad(w\ge0).
$$
A first shifted failure has $w=H^{-1}\mathbf1>0$ and $W=\sum w_i$.
The *same expression* is then
$$
                  4kW+\|B^\top w-w\|^2\ge4kW>0.
$$
This contradiction needs just one orientation of the completed prime
graph. At positive equality $Hw=0$, `Scaled.stationary` gives
$B^\top w=w$. Applying the comparison to $aw+d$ for arbitrarily large
$a$ gives $w^\top H d\le0$ for every signed $d$. Taking both signs
of the coordinate directions gives $H^\top w=0$ in `Scaled.eulerian`.

A flat law is a positive $w$ with $Hw$ constant. The sign of the
constant is unrestricted. Each orientation of a first failure has
one, using the row or column sums of the inverse. `FlatLaw.escape`
shows that an arc $i\to j$ requires a successor of $j$ missed by
$i$. Otherwise $w(O_i)\ge w_j+w(O_j)$, contradicting equal loads.
On a completed graph this gives incomparable outgoing neighborhoods,
since a nonedge has a return path of length two in either direction.
The other requirement, `SeparatedHeads`, says that every proper
nonsingleton has an outside vertex pointing to some but not all of it.
It follows from the [minimality argument](DirectCH/TransportPrime.lean).

## How much penalty is needed

The coefficient of the squared movement after dividing by $k$ is
$1/k$. On every admissible vector family [GramKernel](DirectCH/GramKernel.lean)
proves
$$
  2k\,\Phi_3(v,W)\ \ge\
   k(2-k)\|Hv\|_F^2+\|B^\top v-v+kHv\|_F^2,
   \qquad W=\sum_i v_i .
$$
Here the slice on the left is `vectorNormUsq 3 D v`. This follows by
expanding squares, with the difference exactly $\langle M_k(B),G\rangle$.
Thus $k\le2$ gives the ordinary SPN bound on the slice. All positive
$k$ work for the first-failure contradiction, including $k>2$.

## A dual pricing problem at scale one

Let $E=J-I-A-A^\top$ count ordered nonedges, put $L=\langle J,G\rangle$,
and let $x_j$ be arbitrary signed vectors of the same dimension as $v_i$.
The test `Transport.Test` on a 3-free graph is the inequality
$$
  2\sum_i z_i \le L+3\langle E,G\rangle+\sum_j\|x_j\|^2,\qquad
  z_i\le\langle v_i,x_j+3(Av)_j\rangle
  \quad(j=i\text{ or }i\to j).
$$
The price of $j$ is shared by all rows selecting it. For $x=v$ and
$v$ a nonnegative scalar column this recovers the local
[Average inequality](LoadPrices.md).

`quadratic_iff` proves equivalence to a **single** $B$ as above with
$$
 \langle J+3E-BB^\top-3(BA+A^\top B^\top),G\rangle\ge0
$$
on all the Gram tests. This is $M_1(B)$ by expansion. To see the
order of the quantifiers, concatenate any finite list of tests, scaling
both vector families by the square roots of their coefficients. Pick
one minimizing row choice on this joint test. Finite minimax and
compactness give a distribution on choice functions working on all
tests simultaneously. Its row marginals give $B$. Completing squares
sets $x=B^\top v$ and eliminates the free prices.

## How the recursive estimate works

On a subset $S$, take any partition into proper source groups $P_a$,
and let $b=\sum_a\|\sum_{i\in P_a}v_i\|^2$. Pick sets $E_i$ of distinct
nonneighbors of $i$ outside its group. No successor of $i$ in that same
group may point to $E_i$. Write
$$
 Y=3\sum_i\sum_{j\in E_i}G_{ij},\qquad
 Z=3\langle E,G\rangle,\qquad X=\sum_i\|x_i\|^2 .
$$
All matrices and sums here are restricted to $S$. Applying the dual
inequality on each source group and accounting for external successors
in [GramLoads](DirectCH/GramLoads.lean) gives
$$
              2\sum_i z_i\le 3L-2b+X+Z-2Y.
$$

Independently, let $f(i)$ be $i$ or a successor, set
$u_j=\sum_{i:f(i)=j}v_i$ and $D_f=3\sum_i\langle v_i,(Av)_{f(i)}\rangle$.
One application of the price bound in each row gives
$$
  2\sum_i z_i\le \sum_j\|u_j\|^2+X+2D_f-\sum_j\|u_j-x_j\|^2.
$$
Take one third of the first bound and two thirds of the second. The
remaining sufficient condition, `Repair`, is
$$
 \sum_j\|u_j\|^2+2D_f\le b+Z+Y+\sum_j\|u_j-x_j\|^2.
$$
The partition, the charged pairs and the choices may depend on both
vector families. [GramTargets](DirectCH/GramTargets.lean) also handles
a common chosen sink without using the original graph as a child.

When each nonempty outgoing neighborhood has an internal sink, take
such a sink for $f(i)$ and take $i$ at vertices with no exits.
Use the fibers of $f$ for the groups and put $E_i=O_{f(i)}$. Then
$\sum\|u_j\|^2=b$ and $D_f=Y\le Z$. Three-freeness and the sink
choice give both exclusions. [GramPressure](DirectCH/GramPressure.lean)
proves the full vector inequality on graphs with acyclic outgoing
neighborhoods by repeating this argument on induced sets. More generally
`test_of_repairs` needs a repair only on induced sets having an outgoing
neighborhood without a sink. The obstruction below shows that such
repairs cannot cover all 3-free graphs at scale one.

## Exact controls

[The Colab checker](check_gram_transport.py) uses integer arithmetic,
including the [27-vertex data](gram_transport_27.json). These finite
checks are separate from the Lean theorems.

* The [nine-vertex example](DiagonalCuts.md) has a common kernel of
  denominator 128 at $k=1$. The checker subtracts an entrywise
  nonnegative correction and verifies all nine leading principal minors
  are positive. This graph and [ten additional controls](gram_transport_cases.json)
  of orders 11 to 17 pass the scale-one test with rational certificates.
  The checker also verifies completion, both separated-head conditions
  and positive flat laws in both directions for all eleven graphs.
* On the six-vertex graph with row masks $(14,4,8,16,34,7)$, allowing
  the Gram entries on arcs to be negative breaks the scale-one test.
  Three integer coordinates give demand $536412$ against $536287$.
  This addresses the stronger transport test with nonedge-only signs.
  The [original slice question](SliceNonedgeSPN.md) remains open.
* On the [prime graph of order 27](check_selector27.py), **even with
  all Gram entries nonnegative**, the scale-one demand exceeds the
  budget by $4091818$ forward and $4814026$ in reverse. The checker
  verifies that the graph is 3-free, completed and prime. The displayed
  deficits use separate integer vector families in the two orientations.
* On that same graph the reverse direction admits $k=2$ and the forward
  direction admits $k=4$. The data store $B=b/d$ and the nonnegative
  correction $N=c/d$. The checker verifies positive definiteness of
  $d^2(M_k(B)-kN)$ by all 27 leading principal minors in each direction.
  The reverse certificate therefore gives the slice inequality as well.
  Neither orientation admits a positive flat law. The checker solves
  $(I+3A)w=\mathbf1$ in each direction and finds a negative coordinate.

## A prime obstruction for every positive scale

The [exact checker](check_gram_double.py) constructs a 128-vertex
completed, strongly connected, prime 3-free digraph with 5,325 arcs.
In each direction a Gram matrix with nonnegative entries excludes
**every** $k>0$. This is an obstruction to a common transport law.
It does not refute CH or the scalar Average inequality.

`Scaled.diagonal` proves the relevant necessary inequality. Write
$C=HG$. Dropping the nonnegative squared movement gives
$$
 \sum_i\left(C_{ii}+\min_{j\in\{i\}\cup O_i}C_{ji}\right)\le0.
$$
Indeed the minimum is at most the average under row $i$ of $B$.

Start with the 64 words of length three over $\mathbb Z/4$. At the
first differing position put an arc if the second word advances by
one. This is the threefold lexicographic product of directed four-cycles.
Each row has 21 successors. For the Gram matrix use a constant 256
and add three terms of amplitudes $9,48,256$. The term at a position
is zero unless the two words agree at every earlier position. Otherwise
it is the amplitude times the cosine of the difference in quarter turns.
A constant coordinate and a pair of orthogonal coordinates for each
prefix realize these entries, with three copies of the middle pair.

The constant is killed by $H$. On the diagonal the three terms of
$HG$ contribute $144,192,256$, totaling 592. For $i\to j$ the terms
of $C_{ji}$ before the first difference are unchanged, the one at
the difference is multiplied by $-3$, and all later ones vanish.
Each possible position gives $-432$. The same calculation holds for
the reversed graph. The lower bound on the sum is therefore
$64(592-432)=10240$.

To preserve this obstruction while breaking modules, take two copies
$F,R$ of the product with cross incidence matrices $U:F\to R$ and
$V:R\to F$. Start with the deterministic subset of $A$ specified
in the checker. Fill the opposite direction with every legal arc,
then refill the original direction by the same rule. In Boolean
arithmetic the opposite direction to $U$ is the transpose of the
complement of $U\lor AU\lor UA$. The checker verifies freeness,
maximality, strong connectivity, and that each pair generates the
whole graph under adjoining distinguishers. The same check with
just incoming or just outgoing incidences verifies both separated-head
conditions. Thus the flat laws make a substantive difference here.

The resulting matrices satisfy $U\le A\le V$. Extend the Gram vectors
by zero on $R$. Every extra choice for a source in $F$ projects to an
old successor, and costs at least as much because $V\ge A$ and $G$
is nonnegative. Reverse the graph and support the vectors on $R$ for
the other direction. Both sums still equal 10240. But each $R_i$
points to $F_i$ and to every successor of $F_i$. This violates
`FlatLaw.escape`. The construction shows why the flat-law hypothesis
in the current reduction matters.
