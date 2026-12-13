# One certificate for all row choices

**CH(3) is open.** [RowSquares](RowSquares.md) now gives a prime
62-vertex counterexample to the universal LP below and a quadratic
certificate that handles that graph.

[RowTop](DirectCH/RowTop.lean) and
[RowDiscount](DirectCH/RowDiscount.lean) reduce the simultaneous
row problem to an equation with one unknown per vertex. The sufficient
LP below has quadratic size, runs once per graph, and needs no pivot
or choice of rate. Other arguments are needed on graphs where it fails.

## From inequalities to an exact equation

Put $H=I+3A-J$, $F=I+2A+A^\top-J$ and let $M$ stack $H$ above $F$.
By `RowTop.top_iff`, the following are equivalent through each order bound.

* On every nonempty 3-free graph, for each positive weight vector $x$
  there is a vertex $i$ with $(Hx)_i\le0$ and $(Fx)_i\le0$.
* No completed strongly connected prime 3-free graph has $x\ge0$ with
  $$
                    \max(Hx,Fx)=\mathbf 1 .                 \tag{1}
  $$

Here the maximum is coordinatewise. The first statement implies literal
CH at three. This does not assert the converse for literal CH.

The actual proof gives a comparison theorem. At a first failure,
select one of $H_i,F_i$ at each vertex to form $B$. Call the selection
winning if $Bw>0$ for some $w>0$. Order minimality gives $B^{-1}\ge0$
for **every** winning selection, by the support argument in
[RowChoice](DirectCH/RowChoice.lean).

Give the two rows at vertex $i$ independent nonnegative caps $a_i,b_i$.
Call the selected caps $d_B$. Among winning selections minimize
$\sum_i(B^{-1}d_B)_i$ and write $x=B^{-1}d_B$. At each violated
vertex switch to the row exceeding its cap. Keep the old row at ties.
The resulting selection $C$ still wins. Indeed $Cx\ge d_C\ge0$ and
the changed rows are positive on $x$. Add a large multiple of $x$ to
the old strict witness. Now $C^{-1}d_C\le x$, strictly somewhere if
even one row changed. This contradicts minimality. Thus
$$
 Hx\le a,\quad Fx\le b,\quad
 (Hx)_i=a_i\text{ or }(Fx)_i=b_i\quad(\forall i).
$$

Every signed feasible $y$ satisfies $By\le d_B$, hence $y\le x$.
So $x$ is simultaneously the **greatest feasible vector** and the
**least of all winning inverse responses** (`greatest`). Translating
by any feasible point proves the greatest-vector and tightness assertions
even for signed caps (`signed`). Taking both caps equal to one gives (1).
Conversely, select the tight rows in (1) and add a sufficiently large
multiple of $x$ to the constant positive vector to get a strict witness.

## A single LP contradiction

Use two entrywise nonnegative $n\times 2n$ matrices $R,L$, a signed
$n\times n$ matrix $B$, and vectors $w,c$. Require
$$
\begin{aligned}
 R\mathbf1,L\mathbf1&\le c,&\sum_i c_i&<\sum_i w_i,\\
 \operatorname{diag}(w)H-RM&\le B,&
 \operatorname{diag}(w)F-LM&\le B,&
 \mathbf1^\top B&\le0 .
\end{aligned}
$$
All matrix comparisons are entrywise. A row can cost more than it
saves. Only the total saving has to be positive.

If (1) holds, take the tight branch at $i$. Since $Mx\le\mathbf1$,
either branch gives $w_i\le(Bx)_i+c_i$. Summing contradicts the column
bounds and $x\ge0$. This is `Discount.no_top`.
`literal_CH3_of_row_discounts` uses this certificate on the prime graphs
through the target order. The certificate is sufficient. The exact
equivalence above concerns (1).

## Explicit construction on tight interval trees

The following construction is on paper. The checker exercises it
with exact fractions. Label the $3r+1$ vertices of a tight circulant
in cyclic order, with steps $1,\ldots,r$. Put $(Pz)_i=z_{i+r}$.
The outgoing, missing and incoming windows give $F=(I-P)A$ and
$H=(2I+P)F$. Let $u$ be the uniform probability. Set
$$
 X=I/2+P/4,\qquad Y=P^2/4+\mathbf1u^\top/2.
$$
Both row sums are $3/4$. Since $u^\top F=0$,
$$
 XH-YF=(I+P)F=H-F .
$$
Thus $H-XH=F-YF$. Also $u^\top H=u^\top F=0$ and
$u^\top X=u^\top Y=(3/4)u^\top$.
Multiply the common residual by $\operatorname{diag}(u)$ to get $B$
with zero column sums. Use $w=u$, $R=[\operatorname{diag}(u)X,0]$,
$L=[0,\operatorname{diag}(u)Y]$ and $c=3u/4$.
The total saving is $1/4$.

More generally maintain these identities with row sum $1-\delta$.
A singleton has $X=Y=0$ and $\delta=1$.
For substitution let the outer graph have data $(u,X,Y,\delta)$.
Let $\alpha$ be the minimum saving of the inner graphs.
In cell $i$ replace both charge matrices $C$ by
$(1-t)I+tC$, with $t=\alpha/\delta_i$, so every cell has saving
$\alpha$. Write $X_0,Y_0$ for the resulting block diagonal matrices.
Let $J_0$ replicate a vector on cells and let $Q$ average within cells
using their probabilities, so $QJ_0=I$. Take
$$
 u'^\top=u^\top Q,\quad X'=X_0+\alpha J_0XQ,\quad
 Y'=Y_0+\alpha J_0YQ .
$$
Indeed $H'=H_0+J_0 H J_0^\top$ where $H_0$ is the block diagonal
internal game. Since $QH_0=0$ and $(I-X_0)J_0=\alpha J_0$,
$$
 (I-X')H'=(I-X_0)H_0+\alpha J_0(I-X)H J_0^\top.
$$
The same expression results with $Y,F$ throughout. The new row sums
are $1-\alpha\delta$, and $QX_0=QY_0=(1-\alpha)Q$ gives the required
left identities. This gives saving $4^{-d}$ at maximum depth $d$,
including unequal cell sizes and depths.

In fact **any outer discount** survives substitution by these trees.
One may assume $w\ge0$ by adding the same amount to $w_i,c_i$ and
to the coefficient of the selected row in each of the two charges.
Write $v_i$ for the probability in cell $i$, and $X_i,Y_i$ for its
adjusted charges with common saving $\alpha$. At vertex $(i,a)$ take
weight $w_i v_i(a)$. Charge $w_i v_i(a)$ times row $a$ of $X_i$
against the internal shifted rows, or the corresponding row of $Y_i$
against the internal Seymour rows. These are rows of the full graph
indexed by that cell. The external part of each original row now has
coefficient $\alpha w_i v_i(a)$. Add $\alpha v_i(a)$ times the original
outer charge, replacing each charged row of cell $k$ by its average
under $v_k$. This averaging kills its internal part. An upper bound
at column $(k,b)$ is therefore
$$
 w_i v_i(a)[i=k]\bigl((I-X_i)H_i\bigr)_{ab}
      +\alpha v_i(a) B_{ik},
$$
where the first term is taken as zero outside the cell. The first
term sums to zero and the second has nonpositive column totals.
The cost bound is $v_i(a)((1-\alpha)w_i+\alpha c_i)$, so the
new total saving is $\alpha$ times the old one.

## Checks and limitations

[check_row_discount.py](check_row_discount.py) reuses the integer
certificate verifier in [check_row_split.py](check_row_split.py).
Run both files together on Colab by putting them in the same directory
and running the former without `-O`. The solver locates a support.
The checker clears denominators, verifies all signs and all equations
over the integers, and requires a positive total saving.

The checks cover the 15-, 17- and 30-vertex controls from
[RateThree](RateThree.md), a 14-vertex deletion of the first graph,
a 28-vertex perturbation of a substitution and the 27-vertex
9-out-regular triangle control. The 14-vertex example has a positive
unbalanced solution of $\max(Hx,Fx)=0$. The strict right side in (1)
is essential. The 27-vertex graph contains a triangle and the all-ones
weight has $Hx=\mathbf1$. The certificate only excludes (1) on that
graph. The passage from strict feasibility to (1) uses minimality.

For the opposite control, scaling the adjacency of the tight circulant
by $1+\epsilon$ with $r>0$ and $\epsilon>0$ gives
$H\mathbf1=F\mathbf1=3r\epsilon\mathbf1$. Thus (1) holds after
rescaling the vector and no such discount can exist. The scaled
adjacency is outside the binary graph hypothesis.
