# Sharp weighted CH from a cyclic order

**Proved for every order in this class.** Let $D$ be a finite,
nonempty, 3-free digraph whose vertices have cyclic labels
$0,\ldots,n-1$. Write $d(i,j)=(j-i)\bmod n$ with values in
$\{0,\ldots,n-1\}$. Suppose

$$3d(i,j)\le n+1\qquad(i\to j).$$

Arcs within this range may be omitted arbitrarily. Then there exists
a probability $p$ such that

$$p_j+3p(I_j)\le1\qquad\text{for every }j.$$

In particular **every** nonnegative vertex weight $w$ has a vertex
$i$ with
$$w_i+3w(O_i)\le w(V).$$
Here $O_i$ and $I_i$ are the successors and predecessors. The probability
is fixed before $w$ is chosen. See [law_of_narrow](DirectCH/CyclicWidth.lean),
[Law.weighted](DirectCH/WindowCover.lean) and the converse in
[weighted_iff](DirectCH/WindowFamily.lean).

The hypothesis on the order is essential to this proof. The result
does not settle CH(3) on general digraphs. Its weighted conclusion
also applies to graphs with unequal blocks and to selected rows
as described below.

## The short walk argument

First suppose $3d(i,j)\le n$ on every arc. A sink supplies the
probability concentrated there. Otherwise choose $f(i)$ to be a
farthest successor of $i$. Following $f$ three times travels strictly
less than one full turn. Equality would return to the starting vertex.

Consider a cycle $S$ of these choices, of length $L$, making $T$
turns. Adding the three-step bounds gives $3T<L$. For each fixed
vertex $j$, the clockwise intervals $(i,f(i)]$ with $i\in S$
cover $j$ exactly $T$ times. Thus $|I_j\cap S|\le T$, and integrality
gives $1_{j\in S}+3|I_j\cap S|\le L$. Use the uniform law on $S$.

[Turns.subset](DirectCH/ArcTurns.lean) proves the counting statement
at **arbitrary cutoff** $q$ assuming each sum of $q$ chosen advances
is less than one turn. Individual advances can vary. It uses an
invariant finite set, and counts crossings of a cut just before each
target by a telescoping sum.

## The extra position at order $3r+2$

Let $n=3r+2$ with $r\ge1$, and put $t(i)=i+r+1$ modulo $n$.
The step has order $n$, since $3(r+1)=n+1$. In this section,
subscripts on a sequence at a given vertex count applications of
$t$, so a subscript $-1$ means the preceding vertex in **step order**.
The basic row $B_i$ consists of the next $r$ vertices in the original
cyclic order. Set $b_i=1$ when $i\to t(i)$ is present, and 0 otherwise.

Two facts drive the proof.

* The three rows $B_i,B_{t(i)},B_{t^2(i)}$ partition the vertices
  other than $t(i),t^2(i)$. This is checked in
  [WindowOrder](DirectCH/WindowOrder.lean).
* If $b_i=b_{t(i)}=1$, the arc $t^2(i)\to i$ is forbidden by
  3-freeness. It would be an arc in the third basic row.

Take signed coefficients $q_i$ and use the actual prices
$p_i=q_{i-2}+q_{i-1}+q_i$ before normalization. Let $P=\sum_i p_i$.
By the three-row partition, the sum of the prices of the basic rows
containing vertex $j$ is $\sum_i q_i-q_{j-1}-q_{j-2}$. On including
the optional arcs and subtracting the forced omissions we obtain

$$
\begin{aligned}
P-p_j-3p(I_j)
 &\ge 2q_{j-2}+2q_{j-1}-q_j\\
 &\quad-3b_{j-1}p_{j-1}+3b_j b_{j+1}p_{j+2}.
\end{aligned}
$$

The signs are important. The partition is an equality, so the $q_i$
can have either sign. When accounting for missing arcs only the
nonnegative $p_i$ occur. [WindowCover](DirectCH/WindowCover.lean)
works with any permutation and family of basic rows satisfying its
three incidence conditions.

## A local certificate valid on every binary sequence

Use the integer function $Q$ in [WindowBits](DirectCH/WindowBits.lean)
and set $q_i=Q(b_{i-3},\ldots,b_{i+6})$. The kernel verifies the
following three tests for all $2^{15}$ assignments on positions
$j-6,\ldots,j+8$.

1. $p_j\ge0$.
2. If $b_{j+1}=0$, then $p_{j-1}+p_j+p_{j+1}>0$.
3. The displayed lower bound for $P-p_j-3p(I_j)$ is nonnegative.

The same checks cover windows with repeated labels on short circles.
If every bit is 1, use $q_i=1$ throughout instead. Thus $P>0$ and
division by $P$ gives the probability law.
[WindowRate](DirectCH/WindowRate.lean) proves this for any permutation.
The finite calculation concerns local bits only. It imposes no limit
on $r$. The declaration `Window.table` uses no axioms.

### Finding and checking the rule

On Colab, run [check_cyclic_width.py](check_cyclic_width.py) from
a checkout with its sibling imports. By default it reads the actual
Lean decision tree, verifies the local inequalities with integers
and checks the graph formulas on all words of lengths 5, 8 and 11.
With `--search` it also searches for $Q$ by a linear program with
1,024 variables. Bound each variable between $-1$ and 1, enforce
tests 1 and 3, and maximize total vertex price over the 12-bit
windows defining one $p_j$. Test 2 is checked separately. Requiring
every single $p_j$ to be strictly positive would exclude important
patterns. The run recovered the same integer table as Lean after
clearing denominators, with 45 distinct values. The proof relies
only on the kernel-checked inequalities.

## Beyond a cyclic order on individual vertices

Partition the vertices into nonempty blocks $C_i$. Suppose $B$ is
a 3-free graph on the labels satisfying the stated circular bound.
For a given weight, choose a single representative $u_i\in C_i$ such
that
$$
 w_{u_i}+3w(O_{u_i}\cap C_i)\le w(C_i).
$$
Require that every arc of $u_i$ leaving its block goes into a block
$C_j$ with $i\to j$ in $B$. There is no such restriction on the
other vertices. Apply the theorem on $B$ to the block masses. Its
successful label supplies the desired representative in the full
graph. In the unit-weight version the internal condition reads
$1+3|O_{u_i}\cap C_i|\le |C_i|$.

[WindowFamily](DirectCH/WindowFamily.lean) also proves closure under
substitution when each block has its own law and all cross arcs
respect the outer graph. The arcs between blocks may be thinned
independently. Both the outer and the inner laws can be used again
at further levels of substitution.

For an example [the checker](check_cyclic_width.py) takes the
16-vertex graph at index 2 in `check_transport_reversal.CASES` with
its positive forward equalizer. One row has six successors, exceeding
the circular limit of five in every ordering. Nevertheless the
following four representatives give a directed square of block
choices in the order shown.

| Block | Representative |
|---|---|
| 0, 2, 9, 15 | 2 |
| 1, 4, 13 | 13 |
| 5, 6, 10, 11, 12 | 11 |
| 3, 7, 8, 14 | 8 |

The example certifies the choices at that weight. The inequalities
for those same representatives would have to be checked again for
different weights.

The [three-step argument](ThreeSteps.md) lets individual arcs go
farther by controlling the sum of three consecutive advances. Its
six-vertex price certificate is checked in Lean. The geometric
reduction is currently on paper.

## The universal step still needed

[WindowExit](DirectCH/WindowExit.lean) also permits any strictly
smaller 3-free label graph on a first shifted failure. Indeed the
block masses and chosen rows would give another strict failure on
it, contradicting minimality. A circular label graph can use the full
order. The remaining implication in `literal_CH3_of_window_or_lift`
asks for one of the [deletion tests](DonorPrices.md) in either
orientation of a completed first failure with neither reduction.
No argument is known here forcing such a layout or deletion test on
every remaining graph.
