# How many arcs must a cycle transversal contain?

Let $D$ be loopless with $n>0$ vertices and minimum outdegree at
least $r>0$, with $n\le 3r$. Split its vertices into $A,B$ of sizes
$a,b$. Write $e(B)$ for the number of arcs with both ends in $B$.

[RankThree](DirectCH/RankThree.lean) proves the literal cycle bound
$\lceil n/r\rceil$ under any one of these conditions.

| What $B$ meets | Sufficient upper bound on $e(B)$ |
| --- | --- |
| Every directed cycle | $\max(b^2/12,n^2/84)$ |
| Every directed cycle of length at most 82 | $\max(b^2/21,n^2/165)$ |
| Every directed cycle of length at most 46 | $0$ |

The last line allows an independent set of any size. The second
line also has a version with an extra deletion. With the same arc
bound, it suffices that $B\cup H$ meet every directed cycle of length
at most 154 for some $|H|\le a/144$. There is no charge for arcs
incident with $H$ outside $B$.

These are cycles in the whole graph. The [rim packing result](WheelPack.md)
counts cycles contained in outgoing neighborhoods. Neither bound
settles general CH(3).

## A count in an ordered set

Give each vertex two nonnegative integer labels $t_x\le D_x$.
Suppose the vertices admit an order in which at least $D_x$ earlier
vertices $y$ have $D_y\ge t_x$. Then [RankStep](DirectCH/RankStep.lean)
proves
$$
                 9\sum_x t_x\le 2a(a-1).
$$

Here is the source of the coefficient. Index the positions starting
at zero. At position $m$, we have $D_x+t_x\le m$, since the first
$t_x$ positions have labels $D_y<t_x$. Simply using $2t_x\le m$
would give a coefficient of $1/4$.

Write $s$ for the sum of the first $m$ labels $t$. At each earlier
position $j$ the difference $j-2t_j$ is nonnegative. If $D_j\ge p$,
the difference is at least $2p-j$. With $c$ such positions, placing
them as late as possible gives
$$
 m(m-1)-4s\ \ge\ T((2p+c-m)_+)-T((2p-m)_+),\qquad T(u)=u(u+1).
$$
Lean maintains this inequality simultaneously for all $p$ as the
order grows. For the next value $t=t_x$, take $p=t$. Since $c\ge t$
and $2t\le m$, this gives $4s+T((3t-m)_+)\le m(m-1)$.

If $9t\le4m$, the inductive bound $9s\le 2m(m-1)$ already suffices.
Otherwise substitute the last triangular bound. The desired
$9(s+t)\le2m(m+1)$ follows from
$$
 (9t-4m)(9t-2m)+8m-9t\ge0 .
$$

## Applying the count to a cut

Suppose $D$ is 3-free. Give each vertex of $A$ an allowance $c_x$
such that in every nonempty subset of $A$ some $x$ has at most
$c_x$ successors in that subset. Order the vertices by repeatedly
choosing such an $x$ from the remainder. Choose $h_x$ at least $c_x$
and at least $c_y$ for every successor $y\in A$ of $x$.

Let $I_B(x)$ be the parents of $x$ in $B$ and $d_A(x)$ its number of
successors in $A$. Use
$$
 D_x=(d_A(x)-c_x)_+,\qquad
 t_x=(r+|I_B(x)|-b-h_x)_+ .
$$
If $y=x$ or $x\to y$, no vertex in $I_B(x)$ can be a successor of
$y$. It would close a digon or a triangle. Thus
$d_A(y)\ge r+|I_B(x)|-b$ and $D_y\ge t_x$ for these $y$ in $A$.
At least $D_x$ successors of $x$ occur earlier. The ordered count
now bounds the arcs from $B$ to $A$. Counting at least $rb$ arcs
out of $B$ yields
$$
 nr\le ab+e(B)+\sum_{x\in A}h_x+2a(a-1)/9 .
$$
Using $n\le3r$, [RankCuts](DirectCH/RankCuts.lean) obtains
$$
 \boxed{36\left(e(B)+\sum_{x\in A} h_x\right)
 \ge 4a^2-12ab+12b^2+8a.}
$$

## Surviving sparse deletions

For acyclic $A$, choose $c=h=0$. The quadratic without the $8a$
term equals both $3b^2+(2a-3b)^2$ and
$(3n^2+(5a-9b)^2)/7$. This gives the first line of the table.

For the second line, [RankGirth](DirectCH/RankGirth.lean) shows
that some nonempty $S\subseteq A$ has minimum internal outdegree
greater than $a/72$. Otherwise use constant allowance and cost
$\lfloor a/72\rfloor$. This forces
$$
 72 e(B)\ge 7a^2-24ab+24b^2+16a .
$$
The quadratic equals both $(24b^2+(7a-12b)^2)/7$ and
$(24n^2+(19a-36b)^2)/55$. Either arc bound in the second line
is impossible. For $a=0$ these squares are strictly positive.

The [additive ten theorem](RadiusGirth.md) on $S$ now gives a
cycle of length at most 82. After deleting up to $a/144$ arbitrary
vertices the surviving part of $S$ still has minimum internal
outdegree greater than $a/144$, giving the bound 154. In particular,
greedily taking disjoint cycles of length at most 154 outside $B$
must cover more than $a/144$ vertices.

When $e(B)=0$, the quadratic in the boxed bound is
$a^2+3(a-2b)^2$. A constant allowance of $\lfloor a/36\rfloor$
is impossible, giving the last line of the table.
