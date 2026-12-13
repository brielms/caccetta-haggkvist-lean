# Common nonneighbors at cutoff three

Let $D$ be loopless with constant outdegree $r>0$ and $0<n\le 3r$.
For every independent triple $x,y,z$, count the other vertices
adjacent to **just** $x$, **just** $y$, and **just** $z$ among the
three. Ignore direction. Denote these counts by $a,b,c$.

**Theorem.** If every independent triple satisfies
$$
             3\max(a,b,c)\le 2(a+b+c-\max(a,b,c))+4 ,
$$
there is a directed cycle of length at most $\lceil n/r\rceil$.
There is no bound on the number of common nonneighbors, or on the
sizes of the three counts. For example, three equal counts pass at
every size. The hypothesis on triples depends only on the underlying
undirected graph.

[PoolSides](DirectCH/PoolSides.lean) proves this as
`literal_CH3_of_even_sides`. It uses a different count from
[QuarterThree](QuarterThree.md). The two tests can be used separately.
Full CH(3) remains open.

## The global test

Use ordered independent triples. Let $g$ count the vertices
nonadjacent to all three, excluding the triple itself. Write
$d=1+g$ and take $k_1,k_2,k_3$ to be the sizes of the common
nonneighborhoods of the three pairs, excluding each pair itself.
Thus these sizes are $d+a,d+b,d+c$ in some order. Set
$K=\max_i k_i$. Give the triple the signed value
$$
 R=\frac{2\sum_i k_i+3-g}{K}-5
      +d\sum_i\left(\frac1{k_i}-\frac1K\right).
$$
All denominators are positive. The local condition above says exactly
that the first fraction is at least five. The last sum gives further
slack whenever the three sizes differ.

[PoolBalance](DirectCH/PoolBalance.lean) proves that a 3-free graph
of constant outdegree under the size hypothesis must satisfy
$$
        \boxed{\sum_{x,y,z} R \ \le\ -2n(3r-n+1)(3r-n+2).}
$$
At $n=3r$ the total must be at most $-4n$. The global test lets positive
triples offset negative ones anywhere in the graph. The unresolved
case needs sufficient imbalance even after these offsets.

For outdegrees $d_x\ge r$ and indegrees $e_x$, add
$6\sum_x(d_x-r)(2n-3r-d_x-3-2e_x)_+$ to the right side.
`literal_CH3_of_pool_balance` uses the strict opposite inequality.
Alternatively `literal_CH3_of_pool_trim` allows evaluation on any
one $r$-out-regular spanning subgraph. All the nonadjacencies in
that test must come from the chosen subgraph.

## Why the two ends of an arc cancel

Assume $D$ is 3-free. For a nonadjacent pair $x,y$ write $U$ for
its common nonneighbors, $k=|U|$, and $h$ for the number of common
successors. At $z\in U$ put $b_z=|O_z\cap U|$ where $O_z$ is the
outgoing neighborhood. Write $a_z$ for its indegree inside $U$.
[PoolCredit](DirectCH/PoolCredit.lean) uses
$$
 C_{xy}(z)=\frac{2h+2b_z+1+g}{k}
          =1+\frac{2h+b_z-a_z}{k}.
$$
Each arc inside $U$ adds one to an outdegree and one to an indegree.
Thus the sum over $z$ is $k+2h$ when $k>0$ and is zero otherwise.
The orientation inside $U$ can contain cycles.

Let $T$ be the number of ordered independent triples and $F$ the
sum of $h$ over ordered nonadjacent pairs. Rotating the triple
gives [PoolTotal](DirectCH/PoolTotal.lean)'s bound
$$
 \sum_{x,y,z}\left(\sum_{\rm cyc} C_{xy}(z)-5\right)
       \le 6F-2T .
$$
The [fork identity](ForkLiteral.md) makes this last expression
$-2n(3r-n+1)(3r-n+2)$ for constant outdegree. The variable-degree
bound uses the loss term from the same identity.

## Recovering the bound from the undirected graph

The [cover inequality](DirectCH/ForkFourth.lean) gives
$\sum_{\rm cyc}(k-b_z)\le\sum_{\rm cyc} h+2g$ because the three
outdegrees sum to at least $n$. Hence the three numerators in $C$
sum to at least $2\sum_i k_i+3-g$.

Every numerator is at least $d$. When replacing each denominator by
$K$, keep at least $d(1/k_i-1/K)$ of the difference.
[PoolSpread](DirectCH/PoolSpread.lean) proves the resulting pointwise
bound $\sum_{\rm cyc} C_{xy}(z)-5\ge R$. Summation proves the claim.
