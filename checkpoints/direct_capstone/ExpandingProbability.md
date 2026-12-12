# One probability for all subsets of incoming neighborhoods

In every nonempty finite oriented graph there is a probability $p$ on the vertices such that
$$
p(S)\le p(N^-(S)\setminus S)\qquad
\text{for every vertex }k\text{ and every }S\subseteq N^-(k).
$$
Here $N^-(S)$ is the union of the incoming neighborhoods of the vertices of $S$. [SeymourClones](DirectCH/SeymourClones.lean) proves the assertion even when there are directed triangles.

## The copies

For each $k$ make a copy $(k,S)$ for every allowed $S$. Set $(i,T)\to(k,S)$ if $i\in S$. All arcs project to original arcs, so the graph of copies is oriented. An outgoing neighbor of $(i,T)$ corresponds exactly to a set containing $i$. A vertex $(k,S)$ at distance two must have $i\notin S$ and $i\to j$ for some $j\in S$.

Give the copies arbitrary nonnegative prices and discard zero prices. If some price remains, weighted Seymour on this induced graph gives a copy whose second neighborhood costs at least as much as its first. Its original vertex $i$ then has nonnegative payoff against the prices for the columns
$$
\mathbf1_{N^-(S)\setminus S}-\mathbf1_S.
$$
The zero prices case is immediate. Finite minimax gives the common $p$.

## Forward and reverse loads

For $D$ free of directed cycles of lengths one through three, the outside parents of $N^-(k)$ are nonneighbors of $k$. On a graph without sinks the singleton inequalities also apply at every vertex. Thus the same probability obeys
$$
p+Ap+2A^{\mathsf T}p\le\mathbf1,\qquad p\le A^{\mathsf T}p.
$$

Let $H=I+3A-J$ and suppose the graph is an [arc-minimal first shifted failure](ShiftedBanks.md#testing-a-single-arc). Put $C=J-A-A^{\mathsf T}$, so $(Cz)_i$ is the weight of $i$ and its nonneighbors. For every $x,y$ with $Hx\ge0$ and $H^{\mathsf T}y\ge0$, [CommonCuts](DirectCH/CommonCuts.lean) gives
$$
3p^{\mathsf T}Cx\ge\sum x_i+2p^{\mathsf T}x,\qquad
6p^{\mathsf T}Cy\ge 2\sum y_i+p^{\mathsf T}y.
$$
These signed tests automatically have $x,y\ge0$. The first estimate follows by pairing the first probability inequality with $x$ and using $Hx\ge0$. For the reverse estimate let $v=H^{\mathsf T}y$. The inverse bound on essential arcs gives $Av\le3y$. Hence $p^{\mathsf T}v\le p^{\mathsf T}Av\le3p^{\mathsf T}y$, which pays for the reverse slack when pairing with $y$.

Every nonzero weak load can vanish at only one vertex, and the singleton inequalities force at least two positive coordinates of $p$. Consequently
$$
3p^{\mathsf T}C(x+y)>\sum_i(x_i+y_i)
$$
whenever at least one load is nonzero. One choice of $p$ works for arbitrary combinations of the rows and columns of $H^{-1}$ with nonnegative coefficients.

## Limitation

Expansion alone does not make every such probability a CH certificate. Take the directed cycle $0\to1\to\cdots\to5\to0$ and add $5\to2$. Uniform probabilities expand every singleton. The only larger incoming neighborhood is $\{1,5\}$, with outside parents $\{0,4\}$. Yet $p_2+3p(N^-(2))=7/6$. This leaves open how to select or modify probabilities to satisfy all the CH bounds.
