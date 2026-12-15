# Deleting one matching per join

**CH(3) remains open.** [MaskedExit](DirectCH/MaskedExit.lean) proves
`literal_CH3_of_masked_arcs`. It suffices to find one arc $u\to v$ with
$$
   2|O_u\cap O_v|\le |I_v\setminus(O_u\cup\{u\})|
$$
in the following class. Write $O_i,I_i$ for the successors and
predecessors of $i$.

* The graph is 3-free, has constant outdegree $d$, and has order
  $N$ with $3d<N\le3d+2$.
* In **every nonempty subset** $S$ of any $O_i$ or $I_i$, there
  is a vertex with at most $|S|/3$ outgoing neighbors in $S$.
* For every arc the number $t$ of common successors satisfies
  $$d-2\le4t\le d+3\qquad\text{or}\qquad 4t\ge3d-7.$$

These conditions can be used together. The displayed arc inequality
on this class is the open premise. The local bound is unweighted and
allows equality.

## Why deleting a matching is possible

Starting from a 3-free counterexample of minimum outdegree $r$ and
order $n\le3r$, substitute a directed square at each vertex.
The new order is $4n$ and every outdegree is at least $4r+1$.
Hence a graph with **strict** $3\delta^+>n$ exists even if the
original instance was on the boundary.

[StrictOrder](DirectCH/StrictOrder.lean) takes a smallest order with
strict inequality, then trims the rows to a common outdegree $r$.
Use $H$ and $n$ for this new graph and its order. Minimality gives
$3\delta^+(H[S])\le|S|$ on every nonempty proper $S$.
Deleting just one vertex gives $3r\le n+2$. Thus
$1\le3r-n\le2$. The existing cubic degree bound gives $r\ge3$.

Take four copies of $H$ in cyclic order. Keep the internal edges.
For consecutive layers keep $(i,a)\to(i+1,b)$ **only when $a\ne b$**.
[MaskedSquare](DirectCH/MaskedSquare.lean) proves 3-freeness and the
outdegree $d=n+r-1$. The order is $N=4n$.

Both neighborhoods of $(i,a)$ now lie in two successive layers,
omitting label $a$ from each. For an arbitrary nonempty subset of
either neighborhood, use the last occupied layer. Its labels form
a proper subset of $H$. A vertex given by minimality on this subset
cannot point back to the earlier layer. This gives the local bound.
With full joins a whole copy of $H$ lies in each outgoing neighborhood
and violates that very bound.

## The strict scores survive

For a crossing edge with labels $a,b$, direct counting gives
$$
\begin{aligned}
 |O_u\cap O_v|&=r-[b\to a],\\
 |I_v\setminus(O_u\cup\{u\})|&=n-r-2+2[a\to b],\\
 \psi_2(u,v)&=3r-n+2[a,b\text{ nonadjacent in }H].
\end{aligned}
$$
Only the lower bound $3r-n$ is needed in Lean.
For an internal edge there are at least $n-2$ common successors in
the next layer. Its negative term is at most $(n-1)+(n-1-r)$, so
the score is at least $r-2$.
[MaskedPrice](DirectCH/MaskedPrice.lean) verifies the estimates by
summing the four copies of each test column.
[MaskedBands](DirectCH/MaskedBands.lean) checks the two overlap counts.
All scores are strictly positive, contradicting the proposed arc
test. The strict step at the start matters because a crossing with
adjacent labels would have score zero if $n=3r$.

## Why local probability laws need more care

The related signed row
$$
 Q_{uv}(w)=\psi_2(u,v)+w(O_v)+w_v-w(O_u)-w_u
$$
equals the original score for constant weights and regular outdegree.
Set $H=I+3A-J$ for the adjacency matrix $A$ of the test graph here.
For each tail $u$ one tempting construction uses a probability $p^u$
on $O_u$ satisfying $\sum_v p^u_v H_{vx}\le0$ for $x\in O_u$.
One would then mix these laws to pay $Q$ in every column.

The [integer check on Colab](check_masked.py) refutes this construction
in general. On its 14-vertex graph each separate probability exists.
Yet the checker gives positive $w$ and an entrywise nonnegative matrix
$y$, vanishing off the arcs, with
$$
             Q_{uv}(w)+\sum_{x\in O_u} H_{vx}y_{ux}\ge1
$$
on every arc. Averaging at a tail forces the average of $Q(w)$
to be at least one. The example has unequal outdegrees. It does not
settle the regular arc test above. This finite computation is external
to Lean.
