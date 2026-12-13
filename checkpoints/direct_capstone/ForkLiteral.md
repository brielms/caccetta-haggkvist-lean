# Independent triples and common successors

Let $D$ be a loopless directed graph on $n>0$ vertices, every
outdegree at least $r>0$, with $n\le 3r$. Two distinct vertices
are nonadjacent if there is no arc in either direction.

**Theorem.** If every outdegree equals $r$ and there is no independent
set of size four, then $D$ has a directed cycle of length at most
$\lceil n/r\rceil$. There is no indegree assumption in this case.

[The literal theorems](DirectCH/ForkLiteral.lean) include these extensions.

* With independence number at most three, variable outdegrees $d_x$
  also work provided $3r+d_x+3+2e_x\ge 2n$ at each vertex with
  $d_x>r$, where $e_x$ denotes indegree.
* For constant outdegree it suffices that every independent triple
  extend to at most one independent four-set. The later
  [fractional count](QuarterThree.md) removes the acyclicity
  assumption used in the proof below.
* The quantitative tests below allow more four-sets. A test on an
  out-regular spanning subgraph must use the nonadjacencies of that
  same subgraph. Removing arcs can increase the independence number.

Full CH(3) is still open here. The remaining regular case must have
many extendible independent triples. The argument uses a pair of
the triple to pay for it whenever possible.

## The count before any assignment

Assume $D$ is 3-free. Use **ordered** pairs and triples. For nonadjacent
$x,y$ write $U_{xy}=Z_x\cap Z_y$ for their common nonneighbors,
where $Z_x$ excludes $x$ itself. Put $h_{xy}=|O_x\cap O_y|$ for
the number of common successors. Define
$$
 T=\sum_{x,y\text{ nonadjacent}}|U_{xy}|,\qquad
 F=\sum_{x,y\text{ nonadjacent}}h_{xy}.
$$
Then $T/6$ counts independent three-sets, and $F/2$ counts choices
of an unordered nonadjacent pair and one common successor.
[ForkIdentity](DirectCH/ForkIdentity.lean) verifies the local count
on every orientation of three vertices without a short cycle.
[ForkCount](DirectCH/ForkCount.lean) sums it to obtain
$$
 T-3F=n(n-1)(n-2)-6(n-2)\sum_x d_x
      +3\sum_x\big(d_x(d_x-1)+2d_xe_x\big).
$$
Equivalently, use inclusion-exclusion for independent triples and
subtract the count of nonadjacent pairs of parents. Every transitive
triangle cancels.

For $d_x=r$ this becomes
$$
             T-3F=n(3r-n+1)(3r-n+2)=:B .
$$
At $n=3r$ there are exactly $n/3$ more independent three-sets than
unordered pairs with a specified common successor.

## Assigning triples

Fix any independent triple $x,y,z$. For the pair $x,y$ consider
$$
 L_{xy}(z)=U_{xy}\setminus O_z,\qquad
 g=|Z_x\cap Z_y\cap Z_z|.
$$
The three cyclic versions of $L$ lie outside $O_x\cup O_y\cup O_z$.
Their pairwise intersections and their triple intersection all
coincide with the set counted by $g$. Inclusion-exclusion gives
$$
 \sum_{\rm cyc}|L_{xy}(z)|
 \le n-d_x-d_y-d_z +\sum_{\rm cyc} h_{xy}
    -|O_x\cap O_y\cap O_z|+2g.                 \tag{1}
$$

First suppose there are no independent four-sets. Then $g=0$ and
each $U_{xy}$ is a tournament. It is transitive by 3-freeness.
In its order the values $|L_{xy}(z)|$ take the distinct values
$1,\ldots,|U_{xy}|$. By (1), some pair has
$|L_{xy}(z)|\le h_{xy}$. Assign the triple to any such pair.
At most $h_{xy}$ triples can be assigned to it. Thus $T\le3F$,
contradicting the regular count.

## Missing pairs inside a common nonneighborhood

For general graphs [ForkCharge](DirectCH/ForkCharge.lean) uses the
price $|L_{xy}(z)|+cg$, with $c=1$ in general and $c=0$ if
all the pools $U_{xy}$ are acyclic. For any integer capacity $b$,
at most $b$ vertices of $U_{xy}$ can have price at most $b$.

Indeed, let $S$ be the set of such vertices. If nonempty, weighted
Seymour on $S$ with unit weights gives a $z\in S$ with
$|O_z\cap S|\le|Z_z\cap S|$. In the acyclic case take a sink.
In either case
$$
 |S|\le |S\setminus O_z|+c|S\cap Z_z|\le |L_{xy}(z)|+cg\le b .
$$

One may reserve $w_{xy}\ge0$ integer slots at each ordered pair,
so the capacity is $(h_{xy}-w_{xy})_+$. If none of the three
cyclic pairs can pay, each price plus its reserve exceeds the
number of common successors by at least one. Thus (1) gives
[ForkFourth](DirectCH/ForkFourth.lean)'s bound
$$
 d_x+d_y+d_z+3+|O_x\cap O_y\cap O_z|
 \le n+(2+3c)g+w_{xy}+w_{yz}+w_{zx}.
$$
With no reserves and $c=0$, the triple needs at least two
extensions. Consequently in the regular case at least $B$ ordered
triples must have two or more extensions whenever all $U_{xy}$
are acyclic.

## Reserving common targets in opposite orders

Take an arbitrary linear order and put
$w_{xy}=d_x-r+\mathbf1_{x<y}$. There are at most two ascents
around a cyclic triple. Hence even with these reserves, any unpaid
triple must have $g\ge1$. Repeat with the opposite order.
Write $R$ for the number of ordered independent triples with at least
one extension, and $J$ for the number of ordered nonadjacent pairs
with $h_{xy}>0$. For constant outdegree
[ForkOrders](DirectCH/ForkOrders.lean) gives
$$
                      2R\ge 2B+3J .
$$

For arbitrary outdegrees put
$$
 \begin{aligned}
 C&=\sum_{x,y\text{ nonadjacent}}
   \big(\min(h_{xy},d_x-r)+\min(h_{xy},d_x-r+1)\big),\\
 L&=\sum_x (d_x-r)(2n-3r-d_x-3-2e_x)_+ .
 \end{aligned}
$$
The two orderings give $2T+3C\le2R+6F$.
[ForkLoss](DirectCH/ForkLoss.lean) uses the exact degree formula
to obtain $T-3F\ge B-3L$, hence
$$
                     2R+6L\ge2B+3C .
$$
A strict violation proves the literal cycle conclusion on the
original graph. In particular if the stated indegree condition holds
on all surplus rows then $L=0$, so some independent four-set is
unavoidable in a 3-free counterexample.
