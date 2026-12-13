# Rectangle prices and the weighted ball law

**CH remains open, including at three.** The two equivalences in
[RectangleLiteral](DirectCH/RectangleLiteral.lean) hold for the full
literal conjecture. The fixed-cutoff reductions hold through each order
bound separately. In particular, at a least shifted or skew failure we
can use all the rectangle inequalities on every smaller graph without
assuming CH.

## The equivalences

Fix a cutoff $q\ge3$. Write $O_i,I_i$ for the outgoing and incoming
neighborhoods, and $B_q^+(i)$ for the endpoints of walks from $i$ of
length **one through $q$**. A completed $q$-free graph has the property
that adding any missing arc creates a closed walk of length at most $q$.
All graphs below are finite and nonempty.

For all orders **less than** a given $n$, the following statements are
equivalent.

1. In each $q$-free graph, every positive weighting $x$ has some
   $i$ with $x_i+q x(O_i)\le x(V)$.
2. In each $q$-free graph there is **one** probability $p$ satisfying
   $$
       p(S)+q p(T)\le1
       \qquad\text{for every complete directed rectangle } S\to T,\ S\ne\varnothing.
   $$
   Every member of $S$ must point to every member of $T$.
3. On each completed $q$-free graph, for every nonnegative weighting
   $w$ some vertex $i$ satisfies
   $$
       q w(O_i)\le w(B_q^+(i)).
   $$

These are `Rectify.below_iff` and `Rectify.balls_iff`. Taking all $q\ge3$
and all $n$ gives `literal_CH_iff_rectangles` and
`literal_CH_iff_completed_balls` using the existing weighted blowup
reduction. The third statement is restricted to completed graphs.
This leaves the unrestricted `WeightedTq` problem separate.

## Why groups of tails can replace singletons

Here is the difficult direction from 1 to 2. Take a smallest graph
with no rectangle price. Write
$$
     M_{iv}=[v\in S_i]+q[v\in T_i]-1
$$
for its rectangle rows. Finite minimax gives a nonnegative combination
of rows strictly positive at every vertex. Keep a smallest supporting
family of such rows. There are then **two** strict inequalities on the
same family, with $p_i>0,\ x_v>0$,
$$
       \sum_i p_i M_{iv}>0\quad(\forall v),\qquad
       x(S_i)+q x(T_i)>x(V)\quad(\forall i).
$$

To get the second inequality, failure of strict feasibility would
give by minimax a nonzero nonnegative combination of the retained rows
which is nonpositive everywhere. Subtract a multiple from the first
combination until a coefficient vanishes. This contradicts minimality.
An arbitrarily small positive perturbation of the column prices is
allowed by strictness. See [RectangleSupport](DirectCH/RectangleSupport.lean)
and [RectangleGame](DirectCH/RectangleGame.lean).

The sources cover every vertex. Otherwise restrict to their union.
All sources remain nonempty and the first inequalities survive at
every retained vertex, contradicting the smaller graph's rectangle price.

Now suppose one source has two or more members. Choose one covering
row for each vertex, choosing that same row for all its members. The
set $L$ of chosen rows has fewer than $|V|$ elements. On $L$ draw
$$
        i\to j \quad\Longleftrightarrow\quad T_i\cap S_j\ne\varnothing .
$$
A directed cycle or closed walk in this graph lifts at the same length
by picking a vertex in each consecutive intersection. Completeness of
the rectangles supplies the arcs between those vertices. The graph
and its reverse are therefore $q$-free.

For each original vertex $v$, on the **reverse** graph there is a
complete rectangle
$$
     \{i\in L:v\in S_i\}\ \longrightarrow\ \{i\in L:v\in T_i\}
$$
whose source is nonempty. Take the smaller graph's rectangle price $a$.
Summing these inequalities with coefficients $x_v$ gives
$$
       \sum_{i\in L}a_i\bigl(x(S_i)+q x(T_i)\bigr)\le x(V),
$$
contrary to the strict row inequalities. Thus every source is a
singleton. They cover $V$, so the **same graph** violates 1. See
[RectangleCover](DirectCH/RectangleCover.lean) and
[RectangleThrough](DirectCH/RectangleThrough.lean).

## The ball consequence

On a completed graph the rectangle price satisfies a simultaneous
expansion property. For every $T\subseteq O_i$ take $R(T)$ to be
the union of the closed balls of radius $q-1$ starting at $T$.
The complement of $R(T)$ contains $i$ and points completely to $T$.
Consequently
$$
                      q p(T)\le p(R(T)).
$$
Conversely, for any rectangle $S\to T$ the set $R(T)$ avoids $S$,
by $q$-freeness. This proves the converse even without completion.
See [RectangleBalls](DirectCH/RectangleBalls.lean).

To prove 3 for an arbitrary price $w$, take a rectangle price on the
reversed graph. For each target $i$, let $S_i$ consist of vertices
that cannot reach $i$ in one through $q$ steps. Every parent of $i$
points to every vertex of $S_i$. Otherwise completion supplies a short
path to that parent and one more step reaches $i$. Apply the reverse
rectangle bound to $S_i\to I_i$ and sum with weights $w_i$.
For 3 to imply 1, complete the graph first. The positive ball omits
the root and the original outgoing neighborhood only grows.

## A new deletion test

`Rectify.skew_children` and `Rectify.shifted_children` make 2 available
on every smaller graph of a first failure. Apply the reverse price on
a nonempty proper retained set $U$. Label each original head $j$ by
a set $P_j$ of retained parents having at least one common successor
in $U$. For arbitrary $x\ge0$, [RectangleDeletion](DirectCH/RectangleDeletion.lean)
gives one $i\in U$ with
$$
       q\sum_{j:i\in P_j} x_j+\sum_{j:P_j\subseteq I_i} x_j\le x(V).
$$
Taking $x$ zero outside $U$ and $P_j=I_j\cap U$ for retained heads
charges **all** newly included incoming neighborhoods along with the
usual self term. For discarded heads one may simply use empty labels.

More precisely, delete $a$ and choose any $b\ne a$. Label $a$ by
$I_a\cap I_b\setminus\{a\}$. If the original price has strictly
positive shifted slack $h_i=x_i+q x(O_i)-x(V)$ everywhere, some
$i\ne a$ has $i\to a$, $i\not\to b$ and
$$
 h_i+\sum_{\substack{j\ne i,a\\ I_j\setminus\{a\}\subseteq I_i}}x_j
 \le q x_a.
$$
This forces a concrete choice of parent after **each** proposed
replacement. The row sums of the shifted inverse give $h_i=1$.
The remaining challenge is to find deletions or labels for which no
retained row can obey the bound, or otherwise exclude the first failure.

## Exact controls

[check_rectangle_literal.py](check_rectangle_literal.py) runs on
Colab using only the Python standard library.

* On six vertices, a price passes the expansion test for every full
  row, but a subset of a row misses by three units.
* On nine vertices, a price passes every shifted row but misses the
  positive ball bound by three units. Both graphs have a different
  price passing every rectangle.
* On the 27-vertex triangle control from [PoolContraction](PoolContraction.md),
  delete vertices 7, 9 and 21. The minimum uniform score on the 24
  retained vertices rises from 22 to 25 when all the inclusions are
  counted. This graph contains directed triangles. It shows where the
  test improves on the singleton score outside the hypotheses.
