# Overlapping cuts can require fractional prices

The [discount test](RimGrowth.md) uses variables $0\le x_i\le1$ and
one inequality $x(T)\ge f_i(T)$ per subset of an outgoing neighborhood.
Restricting the variables to zero and one can increase the minimum
total by an **unbounded factor**, even on strongly connected,
out-regular 3-free graphs with $n/r$ arbitrarily close to three.
This is a statement about the price calculation. The examples have
$n>3r$ and do not contradict CH. The construction is on paper, with
[exact checks on Colab](check_rim_overlap.py).

## Construction

Take $d\ge2$, $m=3d+1$, $t=2d+2$, $l$ blocks and
$r\ge t$ with $l\binom mt<r$. Begin with the circle on $3r+1$
bottom vertices, numbered from zero, with steps $1,\ldots,r$.
Write $P_a$ for the first $a$ bottom vertices.

Each block has a middle circle on $m$ vertices with steps
$1,\ldots,d$. Each middle vertex also points to all of $P_{r-d}$.
For **each** $t$-element middle set $T$ add a center pointing to
$T$ and all of $P_{r-t}$. Write $A$ for all the centers.
Replace the outgoing row of the last bottom vertex by
$A\cup P_{r-|A|}$. Do not add any other arcs.

All rows have size $r$. Step one survives on the bottom circle.
Every vertex reaches it and is reached from it, proving strong
connectivity. The original circles have no short return by the bound
on the sum of three steps. Any new short cycle must use an arc from
the last bottom vertex to a center. The center cannot reach that
bottom vertex in two steps. Paths through a middle vertex land in
the middle circle or $P_{r-d}$ and paths through $P_{r-t}$ do not
advance far enough.

## Exact price

Only centers have outgoing neighborhoods containing cycles.
Consecutive successors in a circle are ordered by their forward
position. In a middle row those successors precede the initial
bottom interval. In the changed bottom row the centers precede
the bottom interval. In a center row a set containing any bottom
vertex has a sink at its last bottom vertex, hence no shortfall.

In the row of the center for $T$, consider $\varnothing\ne S\subseteq T$.
Writing $O_M$ for exits inside the middle circle gives
$$
             f_i(S)=|S|+d-|T\cup O_M(S)|.
$$
On a circle, $|S\cup O_M(S)|\ge\min(m,|S|+d)$ because stepping
forward by one expands every nonempty proper set by at least one.
Every proper subset of $T$ therefore has nonpositive shortfall.
The full $T$ has shortfall exactly one.

Consequently the constraints in one block are precisely all
$t$-set covering inequalities with right side one. The uniform
price $1/t$ on the middle vertices attains the lower bound from
averaging over the $t$-sets. An integral choice must leave fewer
than $t$ middle vertices unselected. The optima over all blocks are
$$
          X_{\rm frac}=lm/t,\qquad X_{\rm int}=ld.
$$
Thus their ratio $dt/m$ tends to infinity. For each $d$ we can take
$r$ arbitrarily large relative to the number of added vertices.

There is also an infinite separation at the numerical threshold
$X^2\le n+X$ itself. For $d=2$, $l\ge17$, $r=l^2$ we have
$n=3l^2+14l+1$, $X_{\rm frac}=7l/6$ and $X_{\rm int}=2l$.
Only the first passes the numerical threshold. At $l=17$ the
[checker](check_rim_overlap.py) verifies the 119 distinct positive
cuts at order 1106. This comparison is specific to that scalar test.
The exact bill can retain additional slack.
