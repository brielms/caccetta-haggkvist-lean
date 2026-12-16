# Paying for a two-step deficit across vertices

**CH(3) is open in this argument.** This note distinguishes three ways
to select a distribution. Only the middle requirement below is the
proposed general target.

[SharedPayment.lean](DirectCH/SharedPayment.lean) proves the weighted
criterion and its minimax converse. [PaymentBlocks.lean](DirectCH/PaymentBlocks.lean)
proves the margin bound under substitution. [PaymentPeriod.lean](DirectCH/PaymentPeriod.lean)
constructs a common distribution on every original
[period-four graph](PeriodFour.md), including all the stationary
counterexamples. The prime lift and the combined example below remain
paper arguments.

* Requiring a separate budget at every vertex fails.
* A single total budget works on the examples below. It composes
  under substitution and survives deletion of a matching per join.
* Restricting the distribution to mixtures of stationary local levels
  fails, even for prices arbitrarily close to the counting price.

Both failures and the positive certificate hold on the **same** infinite
family, including prime graphs with $n/r\to3$ from above. These are
paper proofs. [The exact checker](check_shared_payment.py) supplies
the seed and checks its properties and five instances of the formulas.

## The coefficient needed for CH

Write $A$ for adjacency, $B$ for exact second-neighborhood adjacency
(exclude the starting vertex and all direct successors), $G=B-A$,
and $D=(A^\top-A)\mathbf1$. Take a nonempty 3-free graph of constant
outdegree $r>0$. For any probability vector $\gamma$ write
$N(\gamma)=\sum_j(-(G^\top\gamma)_j)_+$. The shared budget is
$$
                   \gamma^\top D\ \ge\ N(\gamma).                    \tag{1}
$$
The factor one suffices. In fact the difference of the two sides is
$\min_{0\le x\le1}\gamma^\top(D+Gx)$, by choosing the endpoints
separately. At $x=\mathbf1$ each row is
$d_i^-+|N^{++}(i)|-2r\le n-1-3r$. Thus (1) implies $n>3r$.
[The previous test](StationaryFlux.md) used a factor of two to pay
for $0\le x\le2$. Its examples did not require testing the necessity
of the restriction on $\gamma$.

The weighted version replaces $\mathbf1$ by $w\ge0$ in both $D$
and the upper bound on $x$. The margin is then
$$
 m(\gamma,w)=\sum_j w_j\left[(K\gamma)_j+\min(0,(G^\top\gamma)_j)\right],
 \qquad K=A-A^\top.
$$
The theorem `iff_prices` says that a distribution with
nonnegative margin exists exactly when **each** price has some
nonnegative row. Indeed, use the corners of the price box as columns
in finite minimax. Every mixture of corners evaluates the original
matrix at its mean price, and one corner realizes the minimum against
any fixed distribution. The theorem `weighted` then gives
$w_i+3(Aw)_i\le\sum_j w_j$ at some vertex.

A stronger, pointwise budget would require
$$
        ((A-A^\top)\gamma)_j\ge (-(G^\top\gamma)_j)_+
                     \qquad\text{for each }j.                        \tag{2}
$$
Summing gives (1). Equivalently this asks the same $\gamma$ to work
for every $w\ge0$ with $D$ replaced by $(A^\top-A)w$ and $0\le x\le w$.
In particular, setting $K=A-A^\top$, (2) implies
$$
        K\gamma\ge0,\qquad \gamma+3A^\top\gamma\le\mathbf1.           \tag{3}
$$
Indeed $K\gamma+G^\top\gamma\ge0$ and $B\le J-I-A-A^\top$.
For the other restriction, a local level consists of the predecessors
of one head above a stationary threshold, with ties intact. If one
price makes every nonempty local level sum negative, then no nonzero
nonnegative combination of their indicators can satisfy (1).

## Two ways to build and transport a certificate

For a probability $\gamma$, call $\gamma^\top D-N(\gamma)$ its margin.

**Substitution.** More generally, take any oriented outer graph.
Give piece $i$ weights $w^i$ of total $W_i$ and a probability
$\gamma_i$. For complete joins according to the outer graph,
the product law $\gamma(i,v)=\pi_i\gamma_i(v)$ satisfies
$$
 m_{\rm full}(\gamma,w)\ \ge\
 m_{\rm outer}(\pi,W)+\sum_i\pi_i\,m_i(\gamma_i,w^i).
$$
Each column receives the outer contribution plus the internal
contribution times $\pi_i$. Taking the negative part after addition
can only reduce the cost. This comparison allows some negative
internal margins. For the period-four family, equal total mass per
slot makes both outer columns vanish individually. In particular
the same distribution has mean score zero even for signed prices,
while every stationary law on that family fails Target C for $t\ge2$.

For the construction below use a 3-free outer graph with $K\pi=G^\top\pi=0$ for a
probability $\pi$, and replace each vertex $i$ by any nonempty 3-free
graph $F_i$. Use complete joins on the outer arcs. For distributions
$\gamma_i$ on the pieces, the distribution giving each vertex $v$ of
$F_i$ mass $\pi_i\gamma_i(v)$ has margin exactly the $\pi$-average
of the internal margins. For out- and second-neighborhood counts,
every other piece contributes either the whole piece or nothing.
No external two-step return into a piece is possible. Consequently
the external term of $G^\top\gamma$ vanishes at every column and
the weighted external indegree imbalance sums to zero, even when
the sizes differ. This applies to $C_{3a+1}(1,\ldots,a)$ with
uniform $\pi$ and to a single vertex with no arcs.

**Prime lift.** For a strong 3-free base of positive constant outdegree
$r$, use the [matching deletion construction](LevelLimits.md#optional-prime-extension)
of fiber size $s=3k+1$, $k\ge1$. On fiber-constant prices the new
operators are
$$
 A'=(s-1)A+kI,\quad B'=sB+A+kI,\quad
 G'=(s-2)G+2B,\quad D'=(s-1)D.                                      \tag{4}
$$
A missed successor is now reached via an internal step. Any original
two-step target can use an intermediate index different from both
endpoint indices. Thus a probability spread equally in each fiber
has margin at least $(s-1)(\gamma^\top D-N(\gamma))+N(\gamma)$.
Here each original column contributes $s$ equal entries, each scaled
by $1/s$. In particular (1) survives.

**How much generality is lost by going to high density?** None for (1)
if the approach to three is allowed on either side. Fix any $\epsilon>0$.
If (1) fails on an out-regular 3-free graph $F$ of order $m$ and degree
$r>0$, finite minimax gives a single $0\le x\le1$ such that every entry
of $D+Gx$ is at most $-\eta$ for some $\eta>0$. Substitute identical
copies of $F$ at every vertex of $C_{3a+1}(1,\ldots,a)$. Repeating $x$
gives exactly the same score at each copy because the exterior
contributions cancel. This graph is strong, of degree $R=ma+r$ and
order $m(3a+1)$. Its indegree deviations have not changed.

Its stationary values scaled to mean one are uniformly close to one
as $a$ grows. The total in each piece is $m$ by stationarity on the
outer cycle. The value at $i$ in that product satisfies $Rp_i=ma+(A_F^\top p)_i$, so
$ma/R\le p_i\le(ma+m)/R$. Now apply (4) with $s$ sufficiently large
after fixing $a$. The repeated price has score at most
$-s\eta+2R+\|D\|_\infty<0$ and the stationary values are unchanged
after scaling to mean one. The degree becomes $(s-1)R+k$. By choosing
$a$ and then $s$ large enough, all three quantities
$|n'/r'-3|$, $\max_i|d_i^-/r'-1|$, and $\max_i|p_i-1|$ are less
than $\epsilon$ on this prime graph. This transfers a **strict
failure** of (1), with the same price range, into the near-regular
dense regime.

## Descent and the remaining inequality

[PaymentWindow](DirectCH/PaymentWindow.lean) and
[PaymentFirst](DirectCH/PaymentFirst.lean) keep the degree window
$$
       3(Aw)_i\le t < 3(Aw)_i+w_i \quad\text{for every }i.           \tag{5}
$$
The unit weights and $t=3r$ are available after trimming to outdegree
$r$. A failure of literal CH(3) would therefore give a failure of
the shared bound in this window. The converse is not claimed.

Here is why the window survives a module contraction. For a block
with external outgoing mass $e_i$, each internal row satisfies (5)
at threshold $t_i=t-3e_i$. If the block fails the shared bound, keep
just that smaller graph. Otherwise `weighted` gives an internal row
with $w_v+3(A_iw)_v\le W_i$, the whole block mass. At that row
$t_i<W_i$. Also $t_i\ge0$ by the lower inequality in (5). Thus
the quotient satisfies (5) with weights $W_i$ and threshold $t$.
If every block pays, the margin inequality above forces the quotient
to fail. For a nontrivial module, taking it as one block and all
remaining vertices as singletons strictly decreases the order in
both branches.

A closed set keeps all outgoing paths and so keeps (5). Restoring
its exterior can only increase the indegree part of each retained
row. Hence a failure descends to every nonempty successor-closed
restriction. A least failure is strongly connected.

In particular, `of_not_CH3` followed by `prime_obstruction` would give
a nonempty **prime strongly connected** 3-free graph with positive
weights satisfying (5) and a single $0\le x\le w$ such that
$$
      (Bx)_i+(A^\top w)_i < (Ax)_i+(Aw)_i \quad\text{for every }i.
$$
Every smaller 3-free graph pays at every weight in its own window.
It remains open whether this system is possible. In the smaller
graph the original unit weights need not survive, and a general
price $x$ need not equal $w$.

## Contact and the shifted equality case

[PaymentContact.lean](DirectCH/PaymentContact.lean) proves the following
stronger result for graphs admitting a positive weak law. Assume there
is a strictly positive $z$ with $z(O_i)\ge z(Z_i)$ at every vertex,
where $Z_i$ is the set of distinct nonneighbors. Then a single
probability $p$ satisfies
$$
          G^\top p=0,\qquad Kp\ge0,\qquad
          (Kp)_j=0\ \Longleftrightarrow\ p_j>0 .
$$
Consequently $p^\top((A^\top-A)w+Gx)$ is nonnegative for every
$w\ge0$ and every **signed** price $x$. It is independent of $x$.
The weights $z$ witnessing the hypothesis need not equal either
$w$ or $x$.

The proof uses the [contact classification](ContactClosure.md) through
`Contact.coupled_reverse` and `Contact.coupled_cap`. They give
$p(I_j)=p(Z_j)$ and $p_j+3p(I_j)\le1$, with equality exactly on the
support. The four-way partition now gives the assertion about $Kp$.
For $G$ one must check actual reachability. The coupled expansion on
$I_j$ bounds its mass by the mass of outside parents of $I_j$. These
are second predecessors of $j$, and every second predecessor is a
nonneighbor by 3-freeness. Both inclusions are exact in mass. No
maximality assumption is used.

[ShiftContact.lean](DirectCH/ShiftContact.lean) rules out the **entire**
hypothesis of the support-size argument in
[Q3FarkasSeymourCore](DirectCH/Q3FarkasSeymourCore.lean).
This is an application of the existing [zero-weight contact
theorem](ContactZeros.md) to `ShiftCore`. In this separate setting
$w_i+3w(O_i)=W+1$ everywhere. The proper-set condition supplies
`Contact.Below` for every nonzero $z\ge0$. If $z(O_i)\ge z(Z_i)$
everywhere, `Contact.small_row_nonnegative` gives
$w_j+3w(O_j)\le W$ at some $j$, a contradiction.

For $z=w$ the identity
$$
 w(O_i)-w(Z_i)=1+w(I_i)-w(O_i)
$$
therefore gives $w(I_i)-w(O_i)<-1$ at some vertex. This conclusion
is strict for every order. More generally, completion gives $B_i=Z_i$,
so every nonzero $z\ge0$ satisfies $(Gz)_i>0$ somewhere. Finite minimax
gives one probability $p$ with $G^\top p>0$ in every column.
The strict distribution does not itself pay (1). Indeed
$p^\top(A^\top-A)w=-1-w^\top G^\top p<-1$ at the shifted equalizer.
The general case with a deficit larger than one remains open.

## A 36-vertex seed

Use the graph in `seed` of the checker. The first 15 vertices consist
of a hub 0, two directed five-cycles, and four intermediate vertices.
The hub points to all five vertices of the first cycle, all vertices
of the second point to the hub, and the two cycles are joined by the
paths in the checker. Each of 21 further vertices receives from two
or three core vertices and points to five core vertices. There are
no arcs among the added vertices. The checker verifies strong
connectivity, 3-freeness, outdegree five, indegree ten at 0 and
indegree at most nine elsewhere.

The only probability satisfying $Kp\ge0$ is uniform on the first 15.
Indeed that probability $p_0$ has $Kp_0=0$ there and $Kp_0>0$ elsewhere.
For any other solution, $0\le p^\top Kp_0=-p_0^\top Kp\le0$.
Thus $p$ is supported on the core and $Kp$ vanishes on it. The
15-by-15 skew matrix has rank 14 by exact elimination. At the hub,
$p_0(0)+3(A^\top p_0)_0=16/15$, so (3) fails. But the point mass
at the hub satisfies (1) exactly. Its indegree surplus and its total
negative part are both five.

## Putting the two obstructions on the same graph

Let $u\ge0$ be even, $L=3u+1$, $M=36L-5$, $t=4M$, and $N=12t+4$.
For $u>0$ substitute the seed throughout $C_L(1,\ldots,u)$ to form
$F$. For $u=0$ use the seed itself. Then $F$ has order $M+5$ and
degree $36u+5$. The substitution rule gives it a certificate of
margin zero by giving equal mass to the hubs.

Use $C_N(1,\ldots,4t+1)$ for the outer graph, with slot types
$0,1,2,3$ repeated cyclically. Sizes and internal outdegrees are
$$
 z=(M+5,M,M-5,M),\qquad d=(36u+5,36u+10,36u+5,36u).
$$
One slot of type 0 contains $F$. Each remaining slot is a cyclic
interval graph of the indicated size and degree. All internal
degrees are strictly less than a third of the corresponding size.
The graph is strong and 3-free. Its degree and order are
$$
 R=4tM+M+5+36u,\qquad n=(3t+1)4M=3R+16 .
$$
Uniform probabilities in the ordinary slots have margin zero, since
both internal layers have the same in- and outdegrees. Giving equal
total mass to every slot and using the hub distribution inside $F$
therefore proves (1). The total indegree contribution and the total
negative part are both $5/N$.

### Why no pointwise budget works

In any substitution the slot totals of a solution of $Kp\ge0$ solve
the same skew inequalities on the outer graph. For a positive slot,
average the vertex inequalities with the conditional law there.
The internal skew term vanishes. For an empty slot just take any
vertex inequality. On a regular cyclic interval graph the resulting
inequalities are equalities by summation. Hence every occupied
piece also satisfies its internal skew inequalities.

For a cyclic graph of degree $a$ these equalities give
$y_{i+a}-y_i=y_{i-1}-y_{i-1-a}$ by subtracting successive rows.
On $L=3u+1$ with $u$ even, $\gcd(u+1,L)=\gcd(u,L)=1$, so the
difference is constant, then zero, and the totals are uniform.
Consequently in $F$ the conditional value of $p_j+3(A^\top p)_j$
at any hub equals $1+1/(15L)$.

On the outer graph $\gcd(4t+2,N)=2$ and $\gcd(4t+1,N)=1$.
The difference is constant on each parity, so $y_{i+2}-y_i$ is
constant along step $4t+1$ and hence zero. Write $g,h$ for the even
and odd slot masses, $g+h=2/N$. At the exceptional even slot the
maximum of $p_j+3(A^\top p)_j$ exceeds or equals
$1+h-g+g/(15L)$. In any type 1 slot the maximum is at least
$1+g-h$, by averaging over the internal tight interval graph. The
bounds also hold on empty slots by direct exterior counts. At least
one maximum is at least $1+1/(30LN)$, by separating $g\ge1/N$
from $g<1/N$. Thus (3) fails.

### Why stationary local levels fail for prices arbitrarily close to one

Set the slot prices to
$$
 x=((M-15)/(M+5),\ (M-5)/M,\ 1,\ (M-20)/M).
$$
All are in $[1-20/M,1]$. With indices modulo four the external score
at type $i$ is
$$
 z_{i-1}-z_{i+1}+z_{i+2}x_{i+2}-z_{i+1}x_{i+1}.
$$
The four scores are $(0,-5,5,0)$. Ordinary internal scores vanish.
In $F$ the repeated constant price cancels all contributions outside
the 36-vertex seed of each vertex. Its internal correction has
absolute value at most 50.

Every nonempty stationary upper level contains all type 1 vertices.
Indeed, the projection to the slots is an irreducible walk invariant
under translation by four. The stationary mean per vertex in a slot
depends only on its type. In an ordinary slot the values are constant.
For means $h_i$ normalized to weighted mean one the equations are
$$
  (4tM+z_{i+1})h_i=4tM+z_{i-1}h_{i-1}.
$$
A maximum must occur at type 1 and a minimum at type 3. The other two
types have equal incoming and outgoing slot mass and strictly average
all types. Put $Q=(4t+1)M$. The largest individual value in $F$ is at
most $Qh_0/(Q-5)$ by the incoming equation and maximum internal
indegree $d_0+5$. But
$(Q-5)h_1=4tM+(M+5)h_0>4tM+Mh_3=Qh_0$.

At each head the previous $4t+1$ slots contain $t$ whole groups of
four. In each such group the selected type 1 vertices contribute
$-5M$ and type 2 can contribute at most $5(M-5)$, even counting all of
it. The extra slot and the internal predecessors cost at most $10M$
together. The exceptional correction costs at most $50(M+5)$ over the
entire column. Every local level thus has score at most
$-25t+10M+50(M+5)\le-100$. At $x=\mathbf1$ the type 1 score is
positive, so this obstruction specifically concerns uniform control
over a price interval.

### The same conclusions on prime graphs

In (4) take $k=(R+100)^2$. The order-to-degree ratio tends to three
from above as $u$ grows. The certificate already transfers. For (3),
the projection of a lifted skew solution again satisfies the base
skew inequalities, since the inter-fiber skew counts are multiplied
by $s-1$ when summing over a fiber and the internal ones cancel.
Summing the proposed upper bound over each fiber would give
$p_j+3(A^\top p)_j\le1+3/s$ on the base. This contradicts the
margin above since $s>90LN$.

Stationary values repeat throughout each fiber by (4). The new score
is $s(D+Gx)+2Ax-D$, with absolute error from the last two terms at
most $2R+10$. There are $s-1$ copies of each old predecessor, plus
$k$ internal ones whose old scores are bounded above by 55. Every
nonempty upper level already meets the original incoming set, since
there are full type 1 slots there. The new sum is at most
$$
 s[-100(s-1)+55k]+[(s-1)(R+10)+k](2R+10)<0 .
$$
This rules out every positive fixed price radius for the stationary
restriction, even on prime graphs. The open challenge is constructing
a shared budget without restricting the source distribution this way.
