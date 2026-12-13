# A prime obstruction to row discounts and a quadratic repair

**CH(3) remains open.** The [row discount](RowDiscount.md) LP is false
as a universal target. [RowRefutation](DirectCH/RowRefutation.lean)
proves `Counter.not_through` for every order bound at least 62.
The equation $\max(Hx,Fx)=\mathbf1$ from [RowTop](DirectCH/RowTop.lean)
remains an exact test through each order for the simultaneous row problem.

[RowSquares](DirectCH/RowSquares.lean) gives a second certificate.
`literal_CH3_of_row_squares` permits either certificate on each
completed strongly connected prime 3-free graph. The open problem is to
prove that these options cover the remaining graphs, or to exclude the
equation on those graphs by another argument.

## A counterexample with integer prices

Use the Cayley digraph on $\mathbb Z/62\mathbb Z$ with steps
$$
1,4,7,8,11,18,21,24,25,28,32,35,39,42,45,49,52,56,59.
$$
[RowCounter](DirectCH/RowCounter.lean) proves freeness, completion,
strong connectivity and primeness. For primeness, translate two
members of a candidate module to $0,d$. Every vertex distinguishing
them by an incoming or outgoing arc must also be in the module.
These forced vertices together with the pair contain consecutive
vertices except at $d=31$, when a third vertex first gives a different
pair. Steps 1 and 2 are present and absent respectively, so a
consecutive pair forces the next vertex and then the whole group.

Write $H=I+3A-J$, $F=I+2A+A^\top-J$ and stack $H,F$ vertically in $M$.
All rows and columns of both games sum to $-4$. This graph satisfies CH.
The obstruction is to the method of proving the two-row bound.

For every vertex $i$ there are integers $y,z\ge0$ with
$$
 y+z=165\mathbf1,\qquad My\le4\mathbf1,\quad H_i y=4,\qquad
 Mz\le2\mathbf1,\quad F_i z=2.
$$
[RowCoins](DirectCH/RowCoins.lean) gives the 62 entries of $y$ at zero.
Rotate them by $i$ and take the complement to get $z$.
Thus a **single** vector $165\mathbf1/6$ has a decomposition at
every vertex into $y/4$ and $z/2$ with weights $2/3,1/3$.

Take any proposed discount $w,c,R,L,B$. Its two row bounds applied to
these different prices give
$$
 w_i-c_i\le B_i(y/4),\qquad w_i-c_i\le B_i(z/2).
$$
Average at the displayed weights. Every right hand side becomes
$B_i(165\mathbf1/6)$. Summing contradicts positive total saving.
This is the general lemma `not_discount_of_splits` applied in
`Counter.fails`.

The search used symmetry. For an $r$-regular circulant put $g=n-1-3r$.
Given $0\le y\le\mathbf1$ and $z=\mathbf1-y$, having $F_0z$ maximal
among the stacked rows at $z$ is equivalent to $F_0y$ minimal at $y$.
Impose that condition together with maximality of $H_0y$. A positive
combined payment requires $H_0y-F_0y>g$. The two payments must also
be nonnegative. This is a small linear search on a single vertex.
The integer proof above is independent of the search.

## Changing the caps does not fix the split

The following stronger observation uses the second integer vector in
[check_row_squares.py](check_row_squares.py). At each vertex $i$ it
gives strictly positive $p,q$ with $p+q=1132\mathbf1$,
$H_i p=F_i q=0$, and **every other** stacked inequality strictly
negative on the corresponding price.

Fix any two real cap vectors $a,b$. Seek, at each $i$, two prices
obeying $Hy\le a,Fy\le b$, with the first tight at $H_i$ and the
second at $F_i$. Require that their average be the same at every
vertex. Set
$$
 h=-b_i e_{i+1}-(2b_i+a_i)e_{i-1}.
$$
The two coefficients of $H_i$ at those positions are $2,-1$, and
those of $F_i$ are $1,0$. Thus $H_i h=a_i$ and $F_i(-h)=b_i$.
Use the prices $Cp+h,Cq-h$ for one sufficiently large common $C>0$.
Strictness pays for every other constraint and for positivity,
and the common average is $566C\mathbf1$. This rules out fixing the
independent two-piece relaxation by tuning the caps. It does not
apply to tests requiring consistency across different vertices.

## One semidefinite certificate

For any signed $x,t$ put
$$
 u=t\mathbf1-Hx,\quad b=t\mathbf1-Fx,\quad
 v=t\mathbf1-H^\top x,\quad s=(x,t,u,b).
$$
Find signed multipliers $d_i$, a nonnegative vector $z$ and an
entrywise nonnegative matrix $W$ such that, for **every** real $x,t$,
$$
 \sum_i d_i u_i b_i \ \ge\ t^2+t z^\top x+s^\top W s .
$$
The residual is a quadratic form in $n+1$ variables, so its positive
semidefiniteness is a single matrix inequality. At a solution of the
exact equation with $x\ge0,t=1$, all components of $s$ are nonnegative
and every product on the left vanishes. This gives $0\ge1$.

Since $3F=2H+H^\top$, one has $v=3b-2u$ and
$$
 12\sum_i u_i b_i=9\|b\|^2+4\|u\|^2-\|v\|^2.
$$
Consequently it suffices that $\|v\|\le2\|u\|$ for all real $x,t$.
Indeed let $p$ be a probability with $F^\top p\le0$ from weighted
Seymour. Then
$$
 9\|b\|^2\ge\sum_i p_i b_i^2\ge t^2-2t\,p^\top Fx .
$$
Use $d_i=12$, $z=-2F^\top p$, $W=0$. This proof is
`Comparison.squares`.

For $HH^\top=H^\top H$ and $H\mathbf1=H^\top\mathbf1$ the norms
are equal. Every translation-invariant digraph on a finite abelian
group meets both equalities, since $k\mapsto i+j-k$ exchanges the
two common-neighbor sums. `Counter.repaired` gives the new certificate,
exclusion of the exact equation, and failure of the LP on the same graph.

## Why the PSD term matters

[check_row_squares.py](check_row_squares.py) also gives a symmetric
matrix $X$ indexed by $(x,t)$. Its vertex block has entries depending
only on cyclic distance, $X_{it}=12167$, and $X_{tt}=53894$.
Let $P$ be the linear map $(x,t)\mapsto s$. Then $PXP^\top$ is
entrywise nonnegative and its $u_i,b_i$ entries are all zero.
Pairing the putative certificate with $X$ rules out any proof using
only nonnegative products of entries of $s$ and the zero products.
But $X_{00}=0$ and $X_{0t}\ne0$, so a principal minor is negative.
The matrix cannot defeat the positive semidefinite residual.

The branch prices, strict interior vector and second-moment matrix
were checked on Colab with integer arithmetic. The latter two checks
supplement the Lean theorems on the LP and quadratic certificate.
