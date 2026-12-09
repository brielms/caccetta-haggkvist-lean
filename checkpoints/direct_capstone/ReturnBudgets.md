# Pricing return sets and stationary trajectories

We use $M=I+qA$ and $c=Mw$. The general Hall and separator results companion
to these tests apply at every order. [Separator and transport theorems](SeparatorTransport.md)

## Charge the actual excess at a double-covered head

At cutoff three fix a nonedge $s,v$ and put
$X=N^+(s)\cap N^-(v)$, $Y=N^+(v)\cap N^-(s)$. Both are nonempty in a
maximal graph. There are no arcs between $X$ and $Y$ in either direction.
Choose a sink $x$ of $D[X]$ and any $y\in Y$, allowing the roles of
$X,Y$ to be exchanged. The point mass at $x$ is a child certificate.
The following upper price can be evaluated without a child LP:

$$
C(X,x,y)=w(X)+3w(N^+(x))+c_y
         =c_x+c_y+w(X\setminus\{x\}).
$$

The set $U=X\cup\{y\}$ is disjoint from $N^+(x)\cup N^+(y)$.
Write $D_1$ for the symmetric difference of these two out-neighborhoods,
$D_2$ for their intersection, and $D_0$ for the heads outside all three
of $U,D_1,D_2$. The entire price test $C\le2w(V)$ becomes

$$
w(D_1)+4w(D_2)\ \le\ 2w(D_0)+w(U).
$$

This gives a specific selection rule. Among all oriented return sets
with such endpoints, minimize the left side minus the right side.
Whenever the minimum is nonpositive, the selected fair pair has price
at most $w(V)$. The rule pays for the whole certified return set,
including vertices carrying no mass under the chosen child law.

**Why incoming coverage loses information.** In the following examples
the maximizing pivot is unique as an unordered pair. The weights are
integer numerators. In each row the pivot itself and its best free
return have exactly the same price, above twice the total weight.

| Pivot rule | Outgoing bitmasks | Weight numerators | Chosen pair | Price / budget |
|---|---|---|---|---:|
| Largest closed incoming union | $(10,36,72,16,98,68,1)$ | $(25,8,9,6,2,0,8)$ | $(1,6)$ | $118/116$ |
| Largest sum of closed incoming masses | $(22,36,40,112,34,64,1)$ | $(5,0,0,0,0,3,0)$ | $(2,4)$ | $18/16$ |
| Largest single closed incoming mass, then largest added coverage | $(270,4,8,1424,4066,2247,2439,2306,514,3110,2274,7)$ | $(0,17,18,15,0,0,0,2,6,0,8,0)$ | $(2,7)$ | $134/132$ |

For the first row the union covers 52 of 58. The two return sides are
$\{2,5\},\{0\}$, with costs 51,51 and 67. The pivot $(2,4)$ instead
has returns $\{3\},\{1,5\}$; the endpoints $3,1$ cost just $12+35=47$.
Coverage ignores the overlap price of the actual endpoints.

In the two seeded mutation runs, the stronger price $C/2$ had minimax
value at most one on 4,274 and 3,146 strong prime completions with
connected, nonbipartite nonedge graph. Each value maximizes over the
whole price simplex by LP duality. A certificate for these enlarged
rows also works for sink pairs and free-endpoint returns. Both runs use
distinct labelled matrices within the run and tolerance $10^{-7}$.
The separate targeted extension search starts from the seven-, nine-,
and eleven-vertex witnesses and a six-vertex seed. It substitutes
directed cyclic blocks, adds vertices, and mutates arbitrary arcs before
recompletion. Neither its 1,912 accepted graphs at seed 7551 nor its
1,165 at seed 3765 had sink optimum above one. Hence the free-endpoint
restriction also passed on those graphs.
The open inequality is the displayed charge comparison for at least one
marked square at every price. At a positive equal-price law $Mw=t\mathbf1$
it simplifies to $\min w(X\setminus\{x\})\le2(1-t)$. In particular at
$t=1$ the rule would force a return side with precisely one vertex.

## A cut vertex already changes the lifted head price

Take the strong prime graph with masks $(62,4,8,112,34,66,130,23)$.
Deleting vertex 3 from its nonedge graph separates $\{1\}$ from
$\{0,2,4,5,6,7\}$. Using the cross-row extrema and restoring the
separator gives roots $\{1,2,3\}$. The exact minimax load on these
roots, retaining all eight heads, is $27/22$. Root numerators $(7,6,9)$
and head price numerators $(0,0,9,6,7,0,0,0)$, all over 22, give
the matching upper and lower bounds. The separator-distance rule deletes
vertex 0. The surviving law $(0,7,7,7,2,1,4,0)/28$ pays every head.

The separator search enumerates all minimal separators in the sense of
two full components, and every bipartition with a full component on each
side. These counts are partitions across the sampled graphs.

| Cutoff | Partitions | Distance rule deletes a vertex, preserving optimum | Cross extrema plus separator exceed one |
|---|---:|---:|---:|
| 3 | 769 | 564 | 370 |
| 4 | 379 | 222 | 252 |
| 5 | 190 | 114 | 144 |

## The exact renewal inequality, and where arc stationarity breaks

In a finite, strong digraph of order at least two, let $F_{ux}$ be the
one-step edge probabilities of a stationary trajectory with vertex law
$\pi$. For a head $h$ set $r_h(x)=d(x,h)$ for $x\ne h$, and let $r_h(h)$
be the length of a shortest positive directed cycle through $h$. Then

$$
\sum_{u\to h,\,x}F_{ux}\,r_h(x)\ \le\ 1
\qquad\text{for each }h.
$$

Indeed if a predecessor of $h$ occurs at time $s$ and the next vertex
is $x$, the next predecessor time $s+k$ gives a walk of length $k$
from $x$ to $h$, including its final arc. This walk has positive length
also when $x=h$. The integer intervals of length $r_h(x)$ beginning
at such occurrences are disjoint. In $N$ steps they use at most
$N+\max_x r_h(x)$ time slots. Take expectations, divide by $N$ and pass
to the limit.

If $D$ is $q$-free, $r_h(h)\ge q+1$ and $r_h(x)\ge q$ for $h\to x$.
This proves the universal Markov exclusion inequality, since
$\sum_{u\to h}F_{uh}=\pi_h$. For $x\ne h$ one also has
$r_h(x)\ge q+1-d(h,x)$. The exact sufficient test for the renewal
bound to pay a head is nonpositive debt,

$$
\sum_{u\to h,\,x}F_{ux}\bigl(q+\mathbf1_{x=h}-r_h(x)\bigr)\le0.
$$

The probabilities of visits to predecessors are
$\pi(N^-(h))$. The last inequality adds the full missing predecessor
charge to the renewal bound. A head may also be affordable through slack
in that bound.

**Exact obstruction and two-step repair.** Take the strong prime graph
with outgoing masks $(18,4,88,17,32,66,9)$. Its nonedge graph is connected
and nonbipartite, and every arc lies on an induced directed four-cycle.
Set

$$
w=(6,4,0,0,5,0,16),\qquad \phi=(0,-1,-30,0,0,-28,-1).
$$

The costs $Mw$ are $(33,4,63,33,5,60,34)$. On every arc $i\to j$,
$c_i+\phi_i-\phi_j\ge33$. Any stationary arc flow cancels the potential
exactly, so its worst head load is at least $33/31$. A flow with
denominator 62 attains this value in the checker. This also rules out a
directed orbit with pairwise disjoint out-neighborhoods, since the
uniform law on any such orbit would have maximum load at most one.

The graph also lacks a bipartite core with the complete-cut domination
property. Precisely, there is no nonempty induced bipartite $S$ such
that every outside column $A_{S,h}$ is bounded by a column $A_{S,j}$
with $j\in S$. It suffices to enumerate strong $S$, since a sink
component of such a core inherits the property. Columns of the other
core vertices restrict to zero on that component. The checker exhausts
all 13 candidate strong bipartite subsets, counting singletons.

Mix the nonedges $\{1,4\}$ and $\{3,5\}$ equally. Both directions of
each hop have directed length exactly two. The resulting law has head
loads $(3,4,3,1,4,4,3)/4$. On a separate seeded sample of 623 strong
prime completions with connected nonbipartite nonedge graph, 40 had arc
stationary optimum above one. All 623 admitted an exactly-two-step
stationary law paying every head. On a separate sample of 330, 310
admitted a paying arc-stationary law and 116 admitted one meeting all
the nonpositive renewal-debt inequalities.

For the higher-cutoff comparison we subdivided vertices on three prime
witnesses and two circulants, completed the resulting graphs, and removed
arcs and recompleted from an archive favoring large pair gaps or
singleton Hall deficits. At cutoff four, none of 797 accepted graphs had
a strict pair gap. At cutoff five the count was zero of 441. The ordinary
optimizer returned by the LP met the $8/9$ theorem's hypothesis in 385
and 238 of those cases respectively. A different optimizer can have
different slack. The comparison tolerance was $10^{-7}$.

Run the exact witnesses with
`python checkpoints/direct_capstone/check_separator_transport.py`.
The optional arguments `--stress budget`, `--stress extensions`,
`--stress separators`, `--stress transport` and `--stress pairs` run the corresponding searches.
The transport search also prints the named controls. [Executable checks](check_separator_transport.py)
