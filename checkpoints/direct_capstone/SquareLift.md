# From Seymour scores to the sharp weighted degree bound

**CH(3) remains open.** [SquareMargins](DirectCH/SquareMargins.lean) proves
a sharp weighted result for any number of blocks. [SquareExit](DirectCH/SquareExit.lean)
gives the literal cycle theorem, a version with an error allowance and the
remaining signed inequality on `LeastSharpWeightedCH3`.
[The stationary-walk obstruction](#stationary-walks) concerns a separate
approach to the same conjecture.

## The block theorem

In a finite nonempty 3-free digraph partition the vertices into any
number of nonempty blocks $B_i$. Give each vertex positive weight $w_v$.
For a vertex $v$ and a target block $B_j$ define
$$
 s_{vj}=w(O_v\cap B_j)-w(Z_v\cap B_j),
$$
where $Z_v$ excludes $v$ and both its incoming and outgoing neighbors.
Assume the following conditions.

1. Vertices of the same block have the same scores into every block,
   including their own.
2. Scores into other blocks are nonnegative.

Then some vertex satisfies
$$
                  3 w(O_v)+w_v\le \sum_u w_u .
$$
There is no requirement of constant outdegree, or separate constancy of
the incoming and outgoing weights into each block. With unit weights
and $n\le 3r$, `literal_CH3_of_block_scores` gives a cycle of length at
most $\lceil n/r\rceil$ for loopless graphs of minimum outdegree at least
$r>0$. The input score in Lean uses
$2 w(O_v\cap B_j)+w(I_v\cap B_j)+w_v[ v\in B_j]-w(B_j)$,
which agrees with the displayed score on oriented graphs.

For equitable densities $P_{ij}$ condition 2 reads
$2P_{ij}+P_{ji}\ge1$ for $i\ne j$. This is an extra hypothesis for
general partitions. In the constant-outdegree two-block case of
[PriceCore](PriceCore.md) both cross densities exceed $1/3$ under
the assumed failure, as proved there.

## The comparison

Set $F=I+2A+A^\top-J$ and $H=2F-F^\top=I+3A-J$. Put
$W_i=w(B_i)$ and $T_{ij}=\sum_{v\in B_i}w_v s_{vj}$.
For any real matrix $K$ write
$$
             d_i(K)=\sum_j(2K_{ij}-K_{ji}).
$$
[SquareBlocks](DirectCH/SquareBlocks.lean) proves
$d_i(T)=\sum_{v\in B_i}w_v(Hw)_v$.

Choose **any** bounds $K_{ij}\le W_i s_{vj}$ for every $v\in B_i$.
For each nonnegative block vector $z$, apply weighted Seymour to the
vertex weights $w_v z_{c(v)}$, where $c$ is the block map. Some row
of $Kz$ is nonpositive. Finite minimax yields $a\ge0$ with
$\sum_i a_i^2=1$ and $\sum_i a_i^2 K_{ij}\le0$ for every $j$.

The [square-root comparison](DirectCH/SquareComparison.lean) is exact.
With division by zero interpreted as zero, define
$$
 L(x,y)=
 \begin{cases}
 (x-y)^2/y& y>0,\\
 -2x &y=0.
 \end{cases}
$$
Then
$$
 \sum_i a_i d_i(K)+\underbrace{\sum_{ij}K_{ij}L(a_i,a_j)}_{E_K(a)}
       =\sum_j \frac{\sum_i a_i^2 K_{ij}}{a_j}\le0 .
$$
For a matrix with nonnegative off-diagonal entries the energy is
nonnegative. In a column with $a_j=0$, all terms $a_i^2 K_{ij}$ are
nonnegative and sum to at most zero, so $a_i K_{ij}=0$ throughout that
column. This covers distributions with missing support.

Consequently some $d_i(K)\le0$. Under the two hypotheses take $K=T$.
More generally if
$$
          d_i(T)-d_i(K)\le t W_i\qquad\text{for every }i
$$
then $3w(O_v)+w_v\le W+t$ somewhere, with $W=\sum_i W_i$.
For unit weights `literal_CH3_of_block_margin` uses $n+t<3r+1$.
This allows nonuniform scores within each block.

**Remaining sign.** On a least sharp failure, for every choice of
partition and bounds, `least_loss` supplies a dual $a$ with
$E_K(a)<\sum_i a_i(d_i(T)-d_i(K))$. In particular for singleton
blocks $K=T$ the energy must be negative. There each arc has
coefficient $w_iw_j$, its reverse has zero coefficient, and each
ordered nonedge has coefficient $-w_iw_j$. No general argument
controlling that negative contribution has been established.

## Stationary walks

The four-state dual from [CH3Capstone](CH3Capstone.md) asks for a
nonzero nonnegative arc measure $\mu$ satisfying
$$
 2\mu(I_x\to I_x)\le \mu(O_x\to O_x)+\mu(Z_x\to O_x)
 \quad\text{for every }x .
$$
This implies $\sum_{uv}\mu_{uv}\psi_2(u,v)\le0$ for any nonnegative
weights, with
$\psi_2(u,v)=2w(O_u\cap O_v)-w(I_v\setminus(O_u\cup\{u\}))$.

If $\mu$ has equal head and tail marginals, any potential
$h_u-h_v$ integrates to zero. [PotentialFlow](DirectCH/PotentialFlow.lean)
uses this to exclude all stationary measures when
$\psi_2(u,v)+h_u-h_v\ge1$ on every arc.

[PotentialTen](DirectCH/PotentialTen.lean) verifies the following
zero-based bit rows, weights and potential in Lean.
$$
\begin{aligned}
 A&=(98,132,24,113,289,322,130,276,512,79),\\
 w&=(8,82,55,28,51,46,59,8,46,8),\\
 h&=(10,-6,-22,64,-38,18,48,0,-54,-62).
\end{aligned}
$$
The graph is maximal 3-free. Every adjusted cost is at least eight.
The unrestricted dual is feasible by putting one unit on $8\to9$.
The [exact checker](check_square_lift.py) also verifies primeness and
the Twisted Circle $(3,6,7,4)$.

### A graph with no single-arc solution

The checker constructs an unweighted maximal 3-free graph on 212 vertices.
Replace the eleven base vertices by interval circulants of orders
$3r_i+1$, using complete joins along base arcs. All $r_i>0$. Every
arc has a common successor, so no single arc works. A potential constant
on the blocks makes every adjusted cost at least one. The unrestricted
dual assigns one unit uniformly to each bipartite link on the path
$$
                     9\to 10\to 3\to 4\to 6 .
$$
All four-state inequalities are checked on the expanded graph with
rational arithmetic. The endpoints have different marginals. This
example has modules and does not rule out stationary constructions
restricted to prime graphs with no single-arc solution.

### Local Twisted Circle exclusion

The checker also verifies a prime maximal 3-free graph with bit rows
$(14,28,8,16,32,69,143,31)$. Every outgoing neighborhood avoids induced
Twisted Circles. Yet $O_7=\{0,1,2,3,4\}$ contains the Out-Pendant
$(0,1,2,4)$, and the nonadjacent pair $4,0$ has no two-step path from
$4$ to $0$ within $O_7$. This obstructs inheriting the maximal
Twisted-Circle-free theorem on these neighborhoods. The local
exclusion version of CH(3) remains open here.
