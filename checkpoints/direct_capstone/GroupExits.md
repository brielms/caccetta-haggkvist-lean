# Choosing classes and discounts at the current weights

**Full CH(3) remains open.** The [weighted proof](DirectCH/GroupExits.lean)
and the [literal theorems](DirectCH/GroupTurns.lean) allow the classes,
the comparison rows and the price labels to depend on the graph and
the weights. Each choice is held fixed during the sum over the vertices.

## A class of graphs at every order

Consider a loopless graph with minimum outdegree at least $r>0$ and
$0<n\le3r$. Partition the vertices into classes. Require the following.

* Arcs between distinct classes follow an asymmetric relation $R$.
  The relation can have directed triangles. Arcs can be missing
  independently between classes.
* For every vertex $i$, choose $f(i)$ equal to $i$ or a successor of
  $i$. Its class has no $R$-arrow to any class reached from $i$.
* At every vertex, $1+3d^+_{\rm inside}(i)$ is at most the size of
  its own class.

`literal_CH3_of_terminal_classes` proves that there is a directed
cycle of length at most $\lceil n/r\rceil$. The middle condition
only looks at the destinations reached by the particular row.
The last condition allows cyclic classes of unbounded order.

For example, put the classes into three banks, ordered within
each bank. Between classes allow only forward arcs within a bank
and arcs to the next bank cyclically. Choose the last class reached
in the next bank if possible. Otherwise take the latest class among
the current class and those reached in the same bank. `three` proves
that this is always a layout.

For nonnegative weights on a nonempty 3-free graph put $W=\sum w_i$
and write $w(S)$ for the mass of a set. Let $O_i,I_i,Z_i$ denote
successors, predecessors, and distinct nonneighbors. If $c_i$
is the class label, write $C_b=\{i:c_i=b\}$ and $b_a=w(C_a)$.
Replace the last condition by
$$
 \alpha_i=w_i+3w(O_i\cap C_{c_i})\le b_{c_i}.
$$
Then `Layout.weighted` proves that some $s_i=w_i+3w(O_i)-W$
is nonpositive.

## The signed test

The more general `Plan` uses a second label $p_i$ at each vertex.
Let $T_i$ consist of successors $j$ with $c_j\ne c_i$ and $p_j=p_i$.
Choose sets $E_i$ satisfying

1. $E_i\subseteq Z_i\setminus C_{c_i}$ and $p_k\ne p_i$ on $E_i$.
2. For every $j\in T_i$, all of $O_j\setminus O_i$ lies outside
   both $C_{c_i}$ and $E_i$.

Write $L_i=Z_i\setminus(C_{c_i}\cup E_i)$. For comparison rows
$f(i)$ put
$$
 B_i=4(\alpha_i-b_{c_i})+
  2(W+s_{f(i)}-3w(E_i)-b_{p_i})-w(L_i),\qquad B=\sum_i w_i B_i.
$$
Individual charges may be positive. For all $s_i\ge t$,
`Plan.threshold` gives $6Wt\le B$. Hence `literal_CH3_of_group_charge`
gives the literal conclusion at unit weights if $B<6n(1+3r-n)$.
In particular the cutoff at $n=3r$ is $6n$.

For a layout, put $p_i=c_{f(i)}$ and let $E_i$ be all successors
of $f(i)$ outside that class. These are external nonneighbors of $i$
by the last-class condition, asymmetry and 3-freeness. If $j\in T_i$
then $j$ cannot point into $C_{c_i}$ by asymmetry, or into $E_i$ by
its own last-class condition. `Layout.plan` verifies both requirements.
The two differences in $B_i$ now use the internal scores at $i$ and
$f(i)$, respectively. Both are nonpositive under the internal bound.

## A simultaneous choice computed from the current graph and weights

[PriceRelease](DirectCH/PriceRelease.lean) proves that any subset of
vertices can leave the shared price labels simultaneously. Give each
departing vertex $i$ a fresh label used by no other vertex, of class
mass zero, and enlarge its $E_i$ to $E_i\cup L_i$. Keep $c$ and $f$
fixed. Such a vertex has no repeated tails. The other vertices can
only lose repeated tails. Neither change invalidates the plan.

The exact saving at $i$ is
$
                 5w(L_i)-2b_{p_i}.
$
The added targets save $6w(L_i)$, the old credit for unused targets
costs $w(L_i)$, and the forgone label costs $2b_{p_i}$. Hence take
all vertices with positive saving. `optimal` proves this one choice
minimizes **every** row charge among all subsets of departures from
the given plan. It leaves open the choice of initial plan.
`literal_CH3_of_adjusted_charge` uses the same cutoff as before on
the adjusted sum.

## Allowing high internal rows

[ReleaseRanks](DirectCH/ReleaseRanks.lean) replaces the individual
caps in the layout theorem by the following conditions. Denote by
$u_y$ the mass of vertices of the same class as $y$ with internal
score strictly below $\alpha_y$.

* Any vertex with no external successor already has $\alpha_i\le W$.
* $\sum_i w_i(\alpha_i-b_{c_i})\le0$.
* For every $y$, at least one of the following holds.
  $
        2(\alpha_y-b_{c_y})\le u_y,\qquad \alpha_y\le3u_y.
  $

To prove this, first return any vertex with no external successor.
Otherwise every last class must be external. Choose the reachable
member $y$ of that class with smallest internal score. Every cheaper
member of its class was missed, cannot point back by asymmetry, and
is outside $E_i$ by construction. Thus $u_y\le w(L_i)$.
Staying costs $2(\alpha_y-b_{c_y})-w(L_i)$ above the term
$4(\alpha_i-b_{c_i})$. Leaving costs $2\alpha_y-6w(L_i)$ above
that same term. One is nonpositive by the third condition. Sum and
use the second condition. This is `Layout.ranked`, with the literal
unit-weight conclusion in `literal_CH3_of_ranked_classes`.

At unit weights the second condition compares the sum of all
internal scores to the sum of squared class sizes. The third can
be checked by sorting each class separately.

## How the repeated choices are paid for

Let $m_i$ be any common lower bound for $s_i,s_{f(i)}$ and the $s_j$
with $j\in T_i$. No bound at more distant vertices is required.
`Plan.discount` gives
$$
 \sum_i w_i (8s_i+10m_i)\le 3B.
$$
If every nonempty $T_i$ contains a $j$ with
$w_j+3w(O_j\cap T_i)\le w(T_i)$, `Plan.half` improves this to
$$
 3\sum_i w_i(s_i+m_i)\le B.
$$
In a layout one can take $m_i$ to be the least score on the closed
outgoing neighborhood of $i$. The extra hypothesis for half is
available from smaller-order weighted CH in a least failure.

Indeed, $O_j\setminus O_i\subseteq L_i$ for $j\in T_i$. Otherwise
there is a digon or triangle or a violation of condition 2. Hence
$$
 3w(T_i)+s_j+w_i
 \le s_i+3w(L_i)+w_j+3w(O_j\cap T_i).
$$
On nonempty $T_i$ the final two terms together are at most
$3w(T_i)/2$ for some $j$ by weighted averaging in an oriented graph.
It follows that $2w(T_i)\le a_i+4w(L_i)$ with
$a_i=4(s_i-m_i)/3$. The sharper hypothesis allows $a_i=s_i-m_i$.

Write $t_a=w(\{i:p_i=a\})$. For the pairs with equal price label,
pairs in the same class contribute at most $\sum b_a^2$,
arcs between classes contribute $2\sum_i w_i w(T_i)$, and the
remaining pairs cost at most $\sum_i w_i w(L_i)$ by condition 1.
Therefore
$$
 2\sum_a t_a b_a\le \sum_a t_a^2+\sum_a b_a^2
 \le 2\sum_a b_a^2+\sum_i w_i(a_i+5w(L_i)).
$$
`Plan.sum_bound` implements the resulting comparison. The following
equivalent expansion of the charge also shows why changing only
the comparison rows has a limit.
$$
 B=\sum_i w_i(4s_i+2s_{f(i)}+2b_{c_i}-2b_{p_i}+5w(L_i)).
$$
The equality holds after summing. Internal and external arcs cancel
against their transposes.

On a first shifted failure the forward inverse weights give $s_i=1$
for every $i$. Thus $B<6W$ would require
$$
 2\sum_i w_i(b_{p_i}-b_{c_i})>5\sum_i w_i w(L_i).
$$
The comparison row has disappeared. A general argument forcing this
strict inequality or another exit is still missing.
`literal_CH3_of_group_or_lift` allows either orientation and retains
the circular, smaller-quotient and deletion alternatives.

## Examples and an obstruction

Run [check_group_exits.py](check_group_exits.py) on Colab with
assertions enabled. For $k\ge2$ take $3k$ classes of size ten in
cyclic order. Inside each use steps $1,2,3$ modulo ten. Send each
vertex to every vertex in the next $k-1$ classes and to all vertices
of opposite parity in the class $k$ steps ahead. A triangle crossing
classes would need three advances of $k$ and three changes of parity.
The class relation has triangles. The last reachable class works at
each vertex. In both orientations every outgoing neighborhood has
no sink. In particular, within its farthest class the selected
parity has a cycle using steps of size two.

For the modified example replace $4\to7,5\to8$ by $0\to4,1\to5$
inside each class, using labels from zero. This violates the
pointwise internal bound. Choose the comparison row of opposite
parity at position 0 or 1 in the farthest class, then change that
choice to position 4 or 5. The classes, price labels and $E_i$
are unchanged. The unit-weight charges are $+n$ and $-11n$.
The checker verifies primeness, absence of short cycles and the
claims about outgoing neighborhoods on both versions at
$n=60,90,120,180$. The regular version has outdegree $10k-2$.
These are controls below the conjectured degree threshold.

Two additional tests at 60, 90 and 120 vertices fix the comparison
rows during the release. In the first, split the classes into 3 and
7 at the farthest distance and permute two internal labels. At
60 vertices, releasing 42 rows changes the charge from $12$ to
$-618$. In the second, add internal arrows from 0 to 4, 5 and 6
and remove all arrows from those three vertices to 7, 8 and 9.
The highest score is now 19 in a class of mass 10. Its cheaper
mass is 9, so only the second of the two rank tests passes at this
vertex. At 60 vertices all rows leave, changing $24$ to $-276$.
The checker verifies both tests with integer arithmetic.

**Limit of this test on graphs with triangles.** For $r\ge2$ take
$C_{3r}(1,\ldots,r)$ with unit weights. For any choice of classes
and any plan, a member of $T_i$ at forward distance $d$ hits exactly
$\min(d,r-1)$ of the nonneighbors of $i$. All these hits must be
in $L_i$ by condition 2. Taking the largest $d$ gives
$|L_i|\ge |T_i|/2$, since $|T_i|\le r$. The pair count above now
applies with $a_i=0$ without assuming 3-freeness. The expansion
with $s_i=1$ gives $B\ge6n$. Thus changing even the full assignment
cannot detect this family's triangles by this strict test.
The earlier [coverage prices](GraphDiscounts.md) do detect them.
