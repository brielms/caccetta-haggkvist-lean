# Shifted loads and opposite two-step paths

This [second choice of least support](DirectCH/ShiftInverse.lean) starts with the same least cutoff as [the unit-load argument](LeastSupport.md). At this cutoff minimize the order $m$ of a strict shifted failure. Its graph can differ from the unit-load minimizer. Write
$$
H=I+qA-J,\qquad w>0,\qquad Hw>0.
$$
Here $A$ is binary adjacency and $J$ is all ones. A unit-load failure gives a strict shifted failure because of the diagonal term. The theorem `shiftFirst_of_not_CH` also permits completion at this new order.

## Every inverse column

For a first shifted failure, any signed $z$ with $Hz\ge0$ is nonnegative. Otherwise the segment from $w$ to $z$ first meets the boundary with strictly positive slack. Its positive coordinates give a smaller strict shifted failure. Applying this argument to both signs of a kernel vector proves invertibility.

Consequently $P=H^{-1}$ is nonnegative. The transpose also has a strict failure, given by $P^{\mathsf T}\mathbf1$. The two identities $HP=PH=I$ give, for $R_i=\sum_j P_{ij}$, $C_j=\sum_i P_{ij}$ and $T=\sum_i R_i$,
$$
q^2\!\!\!\sum_{u\in N^+(i),\,v\in N^-(j)}P_{uv}
=T-R_i-C_j+P_{ij}+qA_{ij}+1-\mathbf1_{i=j}.
$$

Every off-diagonal entry of $P$ is positive. Indeed, put $M=I+qA$. Its adjugate reduces to the identity modulo $q$. A zero in column $j$ of $P$ at coordinate $i$ forces the congruence $1+(1-m)\mathbf1_{i=j}\equiv0\bmod q$ by clearing the denominator in $MP_{\cdot j}=\mathbf1 C_j+e_j$. Thus $i=j$ and $m\equiv2\bmod q$.

If $z\ne0$, $Hz\ge0$ and $z_i=0$, then $z=P(Hz)$ forces $Hz$ to be supported at $i$. In this case $z$ is a positive multiple of $P_{\cdot i}$, and deleting $i$ leaves equality at **every** remaining vertex.

## Testing a single arc

[ShiftMinimal](DirectCH/ShiftMinimal.lean) also allows a first shifted failure with as few arcs as possible on its vertex set. Then every arc $i\to j$ satisfies $qP_{ji}\ge1$. Otherwise, for $z=P\mathbf1$ and $t=qz_j/(1-qP_{ji})$, the positive vector $z+tP_{\cdot i}$ still has slack one everywhere after deleting this arc. Conversely, an arc absent from any smaller spanning subgraph that remains a strict failure satisfies $qP_{ji}<1$ in the original graph. The inverse used in these tests is always that of the graph before deletion.

## One distribution at cutoff three

For nonadjacent $x,y$, let $B_{xy}$ consist of all intermediate vertices on either $x\to u\to y$ or $y\to v\to x$. The two sets are disjoint. An arc in either direction between them would close a triangle. Each choice of $u,v$ gives a new nonadjacent pair with $x,y\in B_{uv}$ and $B_{xy}\cap B_{uv}=\varnothing$.

[OppositeBanks](DirectCH/OppositeBanks.lean) gives a pair with $a(B_{xy})>1$ for every first unit-load failure at three. The reverse price has its own witness. The following estimate also handles the self term in the shifted problem.

Normalize any nonnegative $z$ satisfying $Hz\ge0$ to total three and put $d_x=z(N^+(x))$. Assume every vertex has an exit, as it must in a strict shifted failure. The row at an exit of $x$ cannot use $z_x$, so $z_x\le2$. Write $I_x$ for the internal weighted arc count on $N^+(x)$, using $z_i z_j$ per arc. Summing over ordered nonadjacent pairs gives
$$
E=\sum_{x,y\text{ nonadjacent}}z_x z_y (z(B_{xy})-1)
=\sum_x z_x\left[2\left(\sum_{u\in N^+(x)}z_u d_u-I_x\right)+2d_x+z_x-3\right].
$$
Use $3d_u\ge3-z_u$ and $2 I_x\le d_x^2-\sum_{u\in N^+(x)}z_u^2$. Nine times the bracket, less $z_x$, is at least
$$
(z_x+3d_x-3)(9+z_x-3d_x)+z_x(2-z_x)+3\sum_{u\in N^+(x)}z_u^2\ge0.
$$
It follows that $9E\ge\sum z_i^2\ge9/m$. The total weight of ordered nonadjacent pairs is at most $3-\frac13\sum z_i^2<3$, so some pair satisfies $z(B_{xy})>1+1/(3m)$.

At a first shifted failure the cone $Hz\ge0$ consists exactly of the nonnegative combinations of columns of $P$. Applying finite minimax to the last bound before choosing the column, [BankDistribution](DirectCH/BankDistribution.lean) gives **one probability** $p$ on ordered nonadjacent pairs such that
$$
\mathbb E_p\sum_{v\in B_{xy}}P_{vj}\ \ge\
\left(\frac13+\frac1{9m}\right) C_j\qquad\text{for every }j.
$$
The same statement holds for rows with a potentially different probability. These are necessary conditions. The incompatibility of these conditions with a first failure remains open.
