# A singularity below one and simultaneous row tests

**CH(3) remains open.** This strengthens the [skew interpolation](SkewThree.md).
Both new conditional roots are in [RowThree](DirectCH/RowThree.lean).
All the tests below concern finite 3-free graphs.

Write $A$ for adjacency and $E$ for the symmetric nonedge matrix with zero diagonal.
Set
$$
H=I+3A-J,\quad F=A-E,\quad K=A-A^\top,\quad M_s=H-sK=(1-s)H+sF.
$$
Call a parameter live if $M_s z>0$ for some $z>0$.
The new joint LP on a digraph $D$ asks for
$$
p\ge0,\qquad \sum_i p_i=1,\qquad Hp\le0,\qquad Fp\le0.
$$
Equivalently, at every vertex $i$ the outgoing mass is at most both
$(1-p_i)/3$ and the mass of its nonneighbors. Reversing the graph
asks for the corresponding bounds on incoming mass.

## What a counterexample would force

In addition to `Skew.Crossing` and the unbounded ratio from the
previous note, **the same completed graph** must have a singular
parameter $0\le s<1$ with distinct probability vectors
$M_s u=0$ and $v^\top M_s=0$. Write
$\Delta=v^\top A u-u^\top A v$.

* Either $0<s<1$, $H$ is invertible and $\Delta\ge0$,
* or $\Delta\le0$ and there are $s<r<t\le1$ with $M_r$ invertible
  and $M_t$ singular. In this case $s=0$ is allowed and forces
  both $u$ and $v$ to have full support.

The two alternatives use different sides of the live set. The
second requires **two distinct singularities**. A lone root at one,
even with large kernels, can never suffice.

For $0<s<1$ both of the following LPs must be infeasible.

1. The joint LP on the reverse of the graph induced by the support of $u$.
2. The joint LP on the graph induced by the support of $v$.

The support tests can use a strict subset of the vertices. They do
not follow just by restricting a strict global witness. The new proof
uses the geometry of its support and a cut across its boundary.

`literal_CH3_of_row_choice` thus needs a certificate only on graphs
surviving the old and new singularity tests. There it suffices to give
a joint probability in either orientation, or the old graph-dependent
bound on the energy ratio. No construction for all survivors is known.

## Why the endpoint can be avoided

Take the minimum order over all live parameters as in [SkewFirst](DirectCH/SkewFirst.lean).
If zero is live, the graph is also a first shifted failure.
[ContactZeros](DirectCH/ContactZeros.lean) excludes every nonzero
nonnegative weak Seymour law on it. In particular the upper singular
pair from [SkewLimit](DirectCH/SkewLimit.lean) cannot be at one.

If zero is not live, take the closure of the normalized positive
equalizer triples $(r,x,y)$ with common value $e>0$,
$M_r x=e\mathbf1$ and $y^\top M_r=e\mathbf1^\top$.
Minimize the parameter in this compact set. At its minimum $s$ the
value is zero. Otherwise order minimality gives strict positivity
and continuity allows a further step to the left. For the limiting
left kernel vector $v$ and every strict triple,
$$
0<e=v^\top M_r x=-(r-s)v^\top Kx.
$$
Passing to the limit yields $\Delta\le0$.
[RowLower](DirectCH/RowLower.lean) and [RowWitness](DirectCH/RowWitness.lean)
do this without differentiating the game value or assuming simple roots.

## How one support certificate gives a contradiction

Take the right law $u$ and $T=\operatorname{supp} u$. Suppose a joint
price $p$ exists on the reverse of $D[T]$, at $0<s<1$.
Pairing its inequalities with $u|_T>0$ forces equality in both.
This gives a common null vector for the entire restricted pencil.
No coordinate of $p$ can vanish. Subtracting a zero coordinate's
row from the shifted equations would exhibit a nonzero kernel of
$I+3B$ with $B$ integral, impossible by reduction modulo three.

The [contact classification](DirectCH/ContactRegular.lean) gives a
tree of tight intervals on $T$. [RowTree](DirectCH/RowTree.lean)
proves that a vector of constant interpolated load on such a tree
has equal incoming and outgoing loads at each vertex, even for signed
weights. In an interval split let $f(a)$ be the mass in the window of
$d$ preceding cells and $b$ the cyclic shift `start`. The three exterior
window masses are $f(a),f(ba),f(b^2a)$. Induction on the cells gives
$$
(2-s)(f(b^2a)-f(ba))+(1-s)(f(ba)-f(a))=\text{constant}.
$$
Taking the largest and smallest consecutive differences forces them
equal, since $2-s>1-s\ge0$. Hence every window has the same mass.

[RowBalance](DirectCH/RowBalance.lean) then obtains the simultaneous
Seymour cut law on $T$ with $u$ itself on both sides, using uniqueness
of the shifted equalizer. At any vertex $i$ of the original graph,
write $O,I,Z$ for outgoing, incoming and missing mass under $u$.
If $I>O$, the null equation gives
$$Z=O-(1-s)(I-O)<O<I.$$
The closed outgoing neighborhood and the incoming neighborhood
restricted to $T$ have no arc from the former to the latter.
Both outweigh the remaining mass $Z$, contrary to the cut law.
Thus $O\ge I$ at **every** vertex, including vertices outside $T$.
For every $0\le r\le1$,
$$
(M_r^\top u)_i=-(3-r-s)(O-I)\le0,
$$
contradicting any live parameter. This is
`no_child_price` in [RowCollision](DirectCH/RowCollision.lean).
Apply it to the reverse graph for the second support.

## Independent choices of rows

[JointRows](DirectCH/JointRows.lean) proves the following equivalence
for **any two real square matrices** $A_0,A_1$ on a finite set.

* At every nonzero $x\ge0$ there is an $i$ with $x_i>0$ and
  $(A_0 x)_i,(A_1 x)_i\le0$.
* On every nonempty principal restriction there is a probability
  $p$ with $A_0p,A_1p\le0$ on that restriction.

For the forward implication, minimax reduces the claim to testing
nonnegative combinations of the two rows at each vertex. If the
resulting matrix has positive column sums, restrict to a smallest
set with positively weighted column sums. A probability giving
nonpositive column scores on this set could be subtracted, after
scaling, until at least one coefficient vanishes. Thus minimax gives
positive row scores there, a contradiction. Conversely subtract a
scaled common certificate from a smallest violating support. This
preserves the strict inequalities already chosen and shrinks the support.

Specialize to $H,F$. Minimize order over failures of this same-vertex
test, then minimize the set $S$ of rows using $H$ instead of $F$
by cardinality. [RowChoice](DirectCH/RowChoice.lean) and
[RowSwitch](DirectCH/RowSwitch.lean) show that the matrix $B$ of
chosen rows is invertible with $B^{-1}\ge0$. Moreover
$$
\varnothing\ne S\ne V,\qquad
(FB^{-1})_{ij}\le0\quad(i\in S,\ j\in V).
$$
A positive entry would allow replacing that shifted row by a
Seymour row after adding a large multiple of column $j$. Skew
cancellation forces a row outside $S$ with the opposite preference.
All proper induced graphs have joint certificates in both directions
by [RowChildren](DirectCH/RowChildren.lean).

`literal_CH3_of_row_switch` uses this independent minimization.
It would be enough to construct a joint certificate on any such
core. This second minimization may yield a different graph from
the scalar interpolation argument.

## Checks

[check_row_three.py](check_row_three.py) uses Colab to find candidate
probabilities and verifies them with exact rational arithmetic on
the 28 previous controls in both orientations. On the eight-vertex
endpoint control it also verifies both orientations of all 255
nonempty principal restrictions. The three old endpoint controls
admit their right null vector itself as a joint certificate.
The checker also includes a prime, strongly connected, completed
3-free graph on 27 vertices. For $C$ formed by stacking $H$ above $F$,
it verifies both a probability $p$ and a dual probability $y$ with
$\max(Cp)=\min(C^\top y)$. The exact optima are $-1/25$ in one
orientation and $-2/2687$ in the other. Both LPs are feasible.
These finite tests leave the universal construction open.
