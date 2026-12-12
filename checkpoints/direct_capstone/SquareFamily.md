# Many directed squares and a family of opposite pairs

Let $D$ have $n>0$ vertices, minimum outdegree at least $r>0$, no directed cycles of lengths one through three and $n\le3r$. A directed four-step return counts its starting vertex, so each directed square contributes four. [SquareReturns](DirectCH/SquareReturns.lean) proves both of the following.

* The number of four-step returns is greater than $17nr^3/168$.
* There is a nonempty set $S$ of ordered nonadjacent pairs such that every $(x,y)\in S$ has more than $17r^2/168$ choices of $(u,v)\in S$ for which $x\to u\to y\to v\to x$ or $x\to v\to y\to u\to x$.

Consequently `literal_CH3_of_sparse_squares` proves literal CH whenever $n\le3r$ and either the count is too small or repeatedly removing pairs with at most $17r^2/168$ choices exhausts the pairs. The result holds at arbitrary order. Dense families remain possible under the current bounds.

## The weighted count

Use nonnegative prices $a$ of positive total $W\le3$ with every outgoing load one. For a first unit-load failure at cutoff three the same calculation works in reverse using $b$. Write $f_{xy}$ for the total price of the [intermediate vertices](ShiftedBanks.md) of paths $x\to u\to y$. Then
$$
L=\sum_{x,y\text{ nonadjacent}} a_xa_y f_{xy}f_{yx}
$$
counts four-step returns with the product of their four prices. The sum runs over ordered pairs.

Fix $x$ and put $R=N^+(x)$, $Z$ the nonneighbors of $x$. Take independent samples from $R$ with law $a|_R$, which has total one. Write $d_i=a(N^+(i)\cap R)$ and put
$$
I=\mathbb E d_i,\qquad E=\mathbb E d_i^2,\qquad
M=\mathbb E[\mathbf1_{i\to j}d_j].
$$
The first moment $\sum_{y\in Z}a_y f_{xy}=1-I$ follows by counting exits from $R$. The second moment $\sum_{y\in Z}a_y f_{xy}^2$ is the expected common exit mass in $Z$ of two samples $i,j$. When $i\to j$ bound this mass by $1-d_i$. In all other cases use $1-d_j$. The resulting expectation is $1-I+M-E$.

The key three-sample inequality is
$$
24M-9E+18I\le10.
$$
For three positions $(i,j,k)$ sum $24A_{ij}A_{jk}-9A_{ij}A_{ik}+18A_{ij}$ over their six permutations. The sum is at most 60 in any oriented graph without directed triangles, even when positions coincide. A transitive triangle and a two-arc directed path both attain 60. The [Lean proof](DirectCH/SquareMass.lean) checks the binary patterns and then averages.

Now $E\ge(6/7)I-9/49$ by the square centered at $3/7$. Substitution gives
$$
\sum_{y\in Z}a_y f_{xy}^2+\frac{887}{1176}\le
\frac{16}{7}\sum_{y\in Z}a_y f_{xy}.
$$
Sum with weights $a_x$ and combine the two orders of each pair using $(f_{xy}+f_{yx}-8/7)^2\ge0$. With $N=W^2-2W-\sum_i a_i^2$ the total weight of ordered nonadjacent pairs,
$$
L\ge\frac{887}{1176}W-\frac{32}{49}N>\frac{17}{168}W.
$$
In particular some pair satisfies $f_{xy}f_{yx}>17/168$. Each factor is at most one, so **both** factors exceed $17/168$, independently of the smallest vertex price.

## Rotation and deletion

Join ordered opposite pairs by the rotation rule above, and give $(x,y)$ weight $a_xa_y$. The relation is symmetric, loopless and triangle-free. Indeed, any two rotations of the same pair have a choice of one endpoint from each in opposite groups of intermediate vertices. Those endpoints cannot be adjacent, which rules out a rotation between the two new pairs.

The total neighbor weight at $(x,y)$ is $2f_{xy}f_{yx}$. The sum of these quantities weighted by the pairs is $2L$. Deleting a pair with remaining neighbor weight at most $17/168$ decreases this sum by at most twice its weight times $17/168$. As $2L>2(17/168)N$, the deletion cannot exhaust all pairs. This gives the [retained family](DirectCH/SquareFamily.lean).

For the original graph, choose exactly $r$ outgoing arcs at each vertex and use the constant prices $1/r$. Restoring the unused arcs preserves all four-step returns. Every retained pair still lies opposite on a square, so triangle-freeness keeps it nonadjacent.
