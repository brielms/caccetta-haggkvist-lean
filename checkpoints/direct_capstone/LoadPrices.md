# Two bounds on local loads at cutoff three

**CH(3) remains open.** There is a proof for a recursive graph class
and a separate sufficient condition for general graphs. The latter
uses only unit vertex weights. For a graph with $n$ vertices, $e$ arcs
and minimum outdegree at least $r$, the class theorem rules out
simultaneously having no short cycle and
$$
      3n^2 < (1+3r)^2+2n+6e.
$$
In particular it covers $n\le 3r$, since $e\ge nr$.
[LoadCycles](DirectCH/LoadCycles.lean) proves the literal conclusion
in `literal_CH3_of_load_groups`.

## What has to collide

Work on any nonempty set $S$ of vertices in an orientation without
directed triangles. All neighborhoods below are restricted to $S$.
Let $w_i>0$, $W=w(S)$, and let $Z_i$ consist of the distinct nonneighbors
of $i$. Write
$$
 c_i=w_i+3w(O_i),\quad
 m_i=\min_{j\in\{i\}\cup O_i} c_j,\quad
 C=\sum_i w_i c_i,\quad M=\sum_i w_i m_i,\quad
 Q=\sum_i w_i^2+3\sum_i w_i w(Z_i).
$$
Counting the two ends of each arc gives $2C+Q=3W^2$.
The two estimates in the induction are
$$
 \text{Average}\quad C+M\le2W^2,\qquad
 \text{Square}\quad t^2\le Q\quad(0\le t\le\min_i c_i).
$$
Average also holds for arbitrary lower bounds in place of the minima.
At unit weights a counterexample with $n\le3r$ would have
$C+M\ge2n(1+3r)>2n^2$. Also $Q=3n^2-2n-6e$, so Square gives the
displayed arc bound. The proof of the estimates on a class is
independent of the current value of $r$.

## Paying for the same group more than once

Partition $S$ into source groups $P_a$ by labels $p(i)$ and set
$b_a=w(P_a)$. Pick $E_i\subseteq Z_i$ outside $P_{p(i)}$. No successor
of $i$ in its own group may have an arc to $E_i$. This is `Safe` in
[LoadGroups](DirectCH/LoadGroups.lean). Allow a charge $0\le y_i\le
3w(E_i)$ and put $Y=\sum_i w_i y_i$. Suppose we have Average on each
source group, and prices $h_a$ satisfying
$$
 m_i\le h_{p(i)}+y_i,\qquad \sum_a h_a^2\le Q-Y.                 \tag{1}
$$

Then the smaller graphs give the complementary estimate
$$
                   \sum_a b_a^2\le Q-Y+C-M.                   \tag{2}
$$
To see why, fix $P=P_{p(i)}$, and put
$g_i=w_i+3w(Z_i)$ with superscript $P$ denoting restriction.
A valid local lower bound in $P$ is
$$
 u_i=m_i-(c_i-c_i^P)-(g_i-g_i^P)+3w(E_i).
$$
Indeed, any external successor of a comparison row $j$ in $P$
must be an external successor or nonneighbor of $i$. A return
to a parent of $i$ would close a short cycle. The charge exclusions
remove $E_i$ from those possibilities. Average on $P$ now gives
$w(P)^2\le Q_P+C_P-\sum_{i\in P}w_i u_i$. Summing and using
$y_i\le3w(E_i)$ proves (2).

Thus $M-Y\le\sum b_a h_a$ and $2\sum b_a h_a\le2Q-2Y+C-M$.
Substituting $2C+Q=3W^2$ proves Average. All three sums use the
same groups and charges.

## Why the square bound also regenerates

For the structural induction the prices also satisfy $h_a+b_a\le W$.
Use the constant local bound $m_i=t$, so $M=Wt$. Average already
implies $W\ge t$. Assume $Q<t^2$ and put $B=Q-Y$ and $b=\sum h_a^2$.
Then $0\le b\le B<t^2$.

If $h_k>2t/3$, every other label $a$ satisfies
$$
 h_k(t-h_a)+b\ \ge\ h_kt+3h_k^2/4\ >\ t^2,
$$
using $b\ge h_k^2+h_a^2$. The other labels have mass at least $h_k$.
Multiplying by their masses and summing forces $Y\ge t^2-b$, impossible.
Thus $h_a\le2t/3$ for every label. Now $Y\ge Wt/3$, so $3b\le2t^2$.

Put $s=W-t\ge0$, $x=t^2-Q>0$. The two estimates on the same inner
product are
$$
 (B+ts+x)^2\le\left(\sum b_a h_a\right)^2
 \le b(B+2ts+3s^2/2+x/2).
$$
The left side exceeds the right by
$$
 (B-b)(B+2ts+x/2)+3Bx/2+(t^2-3b/2)s^2+x(x+2ts)>0.
$$
This proves Square. [LoadSquares](DirectCH/LoadSquares.lean) checks
the large-price case and the final strict comparison separately.

## A recursive graph certificate

[LoadDescent](DirectCH/LoadDescent.lean) defines `Built`. Start with
the empty set and allow deletion of a sink. Otherwise use the following
step, checked in [LoadTargets](DirectCH/LoadTargets.lean).

* Give vertices target classes $C_a$ as well as source groups $P_a$.
  Require $P_a\cap C_a=\varnothing$ for every $a$.
* Choose a nonempty $T_i\subseteq O_i\cap C_{p(i)}$. Every successor
  of a member of $T_i$ must be in $T_i$ or $E_i$. The sets $E_i$
  satisfy the source exclusions above and avoid the target class
  containing $i$.
* Recurse on each $P_a$ and each $T_i$. There is no recursion on
  the whole class $C_a$. The sets $T_i$ in a class can overlap.

Use $h_a=\min(w(C_a),\sqrt{Q_{C_a}})$ and $y_i=3w(E_i)$.
Average and Square on $T_i$ bound $m_i-y_i$ by both entries in
this minimum. The disjoint classes pay for $\sum h_a^2$ just once.
The charged pairs lie outside these classes, giving (1). The price
fits outside $P_a$, as required for Square.

For example, `OutAcyclic.built` proves the certificate exists whenever
every nonempty part of each outgoing neighborhood has a sink. Take
one such sink $f(i)$ for each row, $T_i=\{f(i)\}$, target classes
of size one, and $P_a=f^{-1}(a)$. This example does not require
distinct choices. The general construction permits cyclic targets.

## What remains for arbitrary graphs

[LoadCut](DirectCH/LoadCut.lean) proves that Average passes across
every one-way cut. For a cut $R\to S$ with arbitrary missing arcs,
let $s=w(S)$ and $H_i=O_i\cap S$ for $i\in R$. If $H_i$ is nonempty,
Average on $H_i$ gives $m_i\le3s-2w(H_i)$. In $R$ use the local
bound $\max(0,m_i-3s)$. The increase in $c_i+m_i$ on restoring $S$
is at most $4s$ in both cases. Rows in $S$ are unchanged. The
cross term $4w(R)s$ pays for the whole increase.

Consequently [LoadPrices](DirectCH/LoadPrices.lean) needs only the
following open statement on strongly connected induced sets without
a `Built` certificate. All weights here are one.

Choose a partition into proper source groups. For each group $P$ use
$$
 E_i=Z_i\setminus\left(P\cup\bigcup_{j\in O_i\cap P}O_j\right)
 \quad(i\in P),\quad
 h_P\ge\max_{i\in P}(m_i-3|E_i|).
$$
Charge $y_i=(m_i-h_P)_+$. It suffices to achieve
$$
 \boxed{\sum_P \left(h_P^2+\sum_{i\in P}(m_i-h_P)_+\right)\le Q.}   \tag{3}
$$
Here no upper bound on $h_P$ is needed. The proof uses only Average
on proper groups. The prices can be chosen separately for each
induced graph. `literal_CH3_of_load_prices` is conditional on this rule.

For a fixed group the objective has integer breakpoints and derivative
$2h_P-|\{i\in P:m_i>h_P\}|$ between breakpoints. A nonnegative
half-integer minimizer always exists. The
[exact Colab checker](check_load_prices.py) optimizes these prices
and uses subset recursion to minimize over proper partitions.

* On the strongly connected nine-vertex graph with outgoing row masks
  $(2,156,504,496,288,65,129,272,33)$ the budget is $69$. Singleton
  groups exceed it by $19/4$. The partition
  $\{6,1\},\{5,0\},\{7,4,3,2\},\{8\}$ with prices $1,1,4,1/2$
  saves $81/4$ against the budget. The optimum saves $83/4$.
* For $(4,125,16,117,32,1,53)$ and $(4,61,16,53,32,1,63)$ even the
  optimum exceeds the budget by one. Both have a one-way cut.
  This is why the proof separates such cuts before testing (3).
* On $C_{3r+1}(1,\ldots,r)$ the singleton test has $m_i=3r+1$,
  $|E_i|=r$ and $h_i=1$ at every vertex, giving equality.

The finite calculations are separate from the Lean proofs.
