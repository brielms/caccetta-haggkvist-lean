# Deletion prices and the uniform interpolation at three

**CH(3) remains open.** The exact result is `payment_iff` in
[PaymentThree](DirectCH/PaymentThree.lean). It concerns the entire
[uniform interpolation](SkewThree.md), which is sufficient for CH(3).
The final section gives a stronger test with one finite LP per deletion.

For a 3-free graph write $A$ for adjacency and $E$ for the symmetric
matrix of distinct nonneighbors. At $0\le t\le1$ put
$$
  M=M_t=I+(3-t)A+tA^\top-J,\qquad S=M+M^\top=J-I-3E .
$$
Call a parameter live if $Mx>0$ for some $x>0$. At one the weighted
Seymour theorem excludes this. All inequalities on vectors are coordinatewise.

## The exact test

For any order bound $n$, the following are equivalent.

1. No parameter is live on any 3-free graph of order at most $n$.
2. Take any completed 3-free graph with $2\le m\le n$ vertices on which
   the smaller orders satisfy 1 and `Skew.Crossing` holds. For every
   $0\le t<1$ and $\rho>0$, choose one orientation of the graph or its
   reverse. In that orientation, for **each** vertex $i$, find $p,z\ge0$
   with
   $$
   \sum_j p_j=1,\quad p_i=0,\quad (Mp)_j\le0\quad(j\ne i),\qquad
   Mz\le Sp+\rho\mathbf1\sum_j z_j. \tag{1}
   $$

The last inequality at $j$ has right side
$1-p_j-3p(E_j)+\rho\sum_k z_k$, where $E_j$ is the set of nonneighbors
of $j$. It includes the deleted vertex. The orientation can vary with
$t,\rho$. Within that choice the two vectors can vary with $i$.
[UniformChildren](DirectCH/UniformChildren.lean) proves that the first
three conditions already have a solution at every deletion, in both
orientations, by order minimality. The open step is to choose that
solution so that the last condition also holds.

For 1 to imply 2, the full graph has a probability $q$ with $Mq\le0$.
Indeed every nonzero nonnegative price has a nonpositive row on its
own support, and the supported-row minimax theorem applies. Take any
child price and put $z=3q/\rho$. This direction explains the allowance
in (1). It uses the full hypothesis 1 and gives no inductive construction.

## Why the converse works

[DeletionHull](DirectCH/DeletionHull.lean) proves a general fact for
real square matrices. Suppose $y\ge0$, $y^\top M=\mathbf1^\top$.
Choose **any** unit-total rows $Q_i$ with $(M Q_i)_j\le0$ for $j\ne i$,
viewing each row as a column when applying $M$. Signed rows are allowed.
Then $Q$ is invertible and
$$
 Mx\ge0\quad\Longrightarrow\quad
 x=Q^\top a,\qquad a\ge0,\qquad \sum_i a_i=\sum_i x_i .
$$
Thus the entire normalized cone lies in the convex hull of every
choice of rows, even if they are chosen afresh for each linear test.

To prove this, suppose $M Q^\top a\ge0$. Let $b_i=\max(-a_i,0)$.
Off-diagonal signs give $M Q^\top b\le0$ by the
[positive-part argument](DeletionFrame.md) applied to $-a$.
Multiplying by $y^\top$ gives $\sum b_i\le0$. Hence $a\ge0$.
Both signs of a kernel vector now force it to vanish. This proves
invertibility and supplies the representation.

A least live order supplies a completed graph with a crossing and
positive equalizers $Mx=\mathbf1$, $y^\top M=\mathbf1^\top$ at
parameters below one. Write $W=\sum x_i=\sum y_i$. The earlier
`Skew.First.unbounded` forces the ratio
$$
 \frac{(y-x)^\top M(y-x)}{W}=1-\frac{x^\top My}{W}
$$
to be arbitrarily large on that same graph.

Take $\rho=1/W$ in (1). Pair with $y$. Since
$y^\top Mz=\sum z_j$, the entire allowance cancels, however large
$z$ is. What remains is $0\le y^\top Sp=1+p^\top My$.
Transfer this test from the chosen rows to $x$. It gives
$x^\top My\ge-W$, so **the ratio is at most two**. The reverse
orientation gives the identical bound by swapping $x,y$. This
contradiction proves 2 implies 1. The literal bridge is
`literal_CH3_of_nonedge_payments`.

[ReflectionThree](DirectCH/ReflectionThree.lean) gives a second version.
It suffices to find unit-total signed rows paying away from $i$ and
signed $z$ with $Mz\le M^\top p$, $\sum z_i\ge-c$, for any finite
graph-dependent $c\ge0$ independent of $t$. This bounds the ratio by
$1+c$. Conversely `simultaneous_loss` proves that on a first live graph
every $c$ is exceeded at one parameter in both orientations. There is
one index in each orientation where **all** the corresponding signed
rows fail the scalar test $p^\top My\ge-c$ or its reverse.

## A finite sufficient test

[AffinePayment](DirectCH/AffinePayment.lean) uses $\rho=0$ and
$p=(1-t)a+tb$, $z=(1-t)c+td$. The four nonnegative vectors are
independent of $t$ and may depend on the deletion. Require $a,b$ to
be probabilities vanishing at $i$. To test
$M_t((1-t)u+tv)\le(1-t)f+tg$ on a row, check these three inequalities
on that row
$$
 M_0u\le f,\qquad M_1v\le g,\qquad M_0v+M_1u\le f+g .
$$
Multiply by $(1-t)^2,t^2,t(1-t)$ respectively and add. For the child
use $(u,v,f,g)=(a,b,0,0)$ off $i$. For the last inequality in (1)
use $(c,d,Sa,Sb)$ on every row. This gives the sufficient theorem
`literal_CH3_of_affine_payments`. It does not require choosing a
parameter or computing a singularity to construct the four vectors.

On Colab [check_nonedge_payments.py](check_nonedge_payments.py)
certified the whole interval on the 15- and 17-vertex completed
3-free examples in that file, one affine pair for each of 32 deletions.
All checks after reconstruction use integer arithmetic. The restored
row of each price has $(M_t p)_i\ge(1-t)/1000$, so every one of
these prices fails as an individual parent certificate for $t<1$.

## Why the crossing restriction matters

The four-cycle fails the affine test. Its constant null vector rules
out a crossing because the pencil is singular everywhere. The example
does not refute (1) or the restricted finite target.

Number the cycle in forward order and delete 0. Let $(Rx)_i=x_{i+1}$
with indices modulo four. Put $F=M_1=R-R^2$. Then
$M_t=F((2-t)I+(1-t)R)$ and $S=F(I-R)$. Both sides of
$M_t z(t)\le S p(t)$ sum to zero, so equality is forced everywhere.
The kernel of $F$ consists of constants. The quadratic coefficient
therefore gives $(I+R)(d-c)$ constant. Thus $d-c$ is periodic with
period two.

At $t=1$, the off-row inequalities give $b_2\le b_3\le b_0=0$,
so $b=e_1$. Hence $d=(I-R)e_1$ up to a constant. It follows that
$c_1-c_3=1$ and $c_2-c_0=1$. At zero, $(2I+R)c=(I-R)a$ up to a
constant. Subtract row 3 from row 1. The left side is three and the
right side is $a_1-a_2-a_3+a_0\le1$, a contradiction.
