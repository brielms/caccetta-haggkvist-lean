# One negative row product at cutoff three

**CH(3) remains open.** The new exact test is for the stronger simultaneous
row problem from [RowThree](RowThree.md). The sufficient certificate below
is a finite semidefinite problem on a graph. Constructing the certificate
universally, or otherwise excluding the isolated product, remains open.

For a 3-free digraph with adjacency $A$ put
$$
 H=I+3A-J,\qquad F=I+2A+A^\top-J.
$$
Thus $(Hx)_j=x_j+3x(O_j)-\sum x$ and $(Fx)_j=x(O_j)-x(E_j)$ with
$E_j$ the distinct nonneighbors. For $x>0$, $r>0$ write
$$
 t=r\sum_j x_j,\qquad b=t\mathbf1-Fx,\qquad c=t\mathbf1-Hx .
$$

## Exact test through any order

[ProductThree](DirectCH/ProductThree.lean) proves `RowProduct.prime_iff`.
The following statements are equivalent through each order bound $n$.

1. At every positive weighting of every nonempty 3-free graph through
   order $n$, some vertex has both $(Hx)_j\le0$ and $(Fx)_j\le0$.
2. On every completed, strongly connected, prime 3-free graph through
   order $n$ there are arbitrarily small positive $r$ for which no
   vertex $i$ and price $x>0$ satisfy
   $$
   \begin{aligned}
      &b_j\in\{0\}\cup[t,\infty) \quad\text{for all }j,\\
      &b_i c_i<0,\qquad b_j c_j=0\quad\text{for every }j\ne i .
   \end{aligned}
   $$

Indeed such a price violates 1. At each vertex either $Fx=t$ on
that row or $Hx\ge t$ there. The strict sign at the selected row
is compatible with both inequalities failing at different vertices.

For the converse take a smallest failure of 1, complete it and use the
fewest possible shifted rows $S$. Use $H$ on $S$ and $F$ elsewhere,
giving a matrix $B$. The earlier [row choice](DirectCH/RowChoice.lean)
and [switch](DirectCH/RowSwitch.lean) results give
$$
 P=B^{-1}\ge0,\qquad (FP)_{jk}\le0 \quad (j\in S,\ k\in V).
$$
Weighted Seymour forces $S$ nonempty. [ProductPrime](DirectCH/ProductPrime.lean)
excludes a proper terminal set by restricting the violating prices to it.
For a proper module, pool its mass at one representative. Both the
module and the smaller quotient have a row passing both tests at the
respective prices. A passing exterior row already works. If the quotient
witness is the representative, add its two bounds to the corresponding
two bounds at the witness inside the module.

Now prescribe **any** $i\in S$. Set $u=Pe_i$, $w=P\mathbf1$.
For every $0<r<1/\sum w$ set
$$
 t=\frac{r\sum u}{1-r\sum w},\qquad x=u+t w .
$$
Here $u$ has positive total, $x>0$, $t=r\sum x$ and
$Bx=e_i+t\mathbf1$. On $S$, $Fx\le0$, so $b_j\ge t$ and
$c_j=-[j=i]$. Outside $S$, $b_j=0$. Hence the selected product
is at most $-t$, with all others exactly zero.
[RowProduct](DirectCH/RowProduct.lean) checks the construction.

## Semidefinite certificates

For a fixed pivot $i$ seek multipliers $d_j$ with $d_i>0$.
All other $d_j$ may have **either sign**. It suffices that
$$
 \sum_j d_j b_j c_j\ge0
$$
whenever $x\ge0$ and $b_j\in\{0\}\cup[t,\infty)$ at the chosen
shift. An isolated product would make this sum strictly negative.

[ProductCone](DirectCH/ProductCone.lean) gives a finite sufficient
condition. Stack $z=(x,t,b)$, choose $W$ entrywise nonnegative and
$g\ge0$, and require the quadratic form
$$
 \sum_j d_j b_j c_j-z^\top W z-\sum_j g_j b_j(b_j-t)
$$
to be positive semidefinite on **all real** $(x,t)$, still defining
$b,c$ by the same linear equations. On the required domain the
subtracted terms are nonnegative. The condition simultaneously covers
all $r>0$. Separate certificates are allowed for different pivots.

There is also a strict test at $t=0$. Find $d\ge0$ giving
$\sum_j d_j(Fx)_j(Hx)_j>0$ whenever $0\ne x\ge0$ and $Fx\le0$.
The vector $Pe_i$ above has $Fx\le0$ and every product nonpositive.
`literal_CH3_of_product_certificates` allows either certificate
on each completed strongly connected prime graph. The hypotheses are
sufficient, and no equivalence is claimed for these relaxations.

## Exact control and boundary

[check_row_product.py](check_row_product.py) verifies a completed,
strongly connected, prime 17-vertex 3-free graph using integer arithmetic.
At its displayed positive price, $\sum x=487$ and $t=1$, every $b_j\ge1$
but
$$
 \sum_j b_j c_j=-464 .
$$
Some products are positive, so this is a failure of the all-ones
multiplier bound on the cone, not an isolated negative product.

On the same graph a **single** strictly positive multiplier vector
serves all 17 pivots. Use $d=2D$ and the nine listed upper-triangular
entries of a symmetric nonnegative $W$, with $g=0$. All 18 leading
principal minors of twice the residual matrix are positive. The
determinant is $142112627867818300918920635306182568626960203776$.
The checker uses fraction-free elimination. The numerical search
and integer verification ran on Colab. Lean uses no numerical premise.
The separate 15-vertex control from [PaymentThree](PaymentThree.md)
has no verified row-product certificate here. The numerical searches
on it gave inconclusive results.
