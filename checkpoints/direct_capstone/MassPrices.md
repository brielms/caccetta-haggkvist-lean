# Mass-preserving prices on opposite nonedges

[GapBalance](GapBalance.md) uses the worst demand ratio anywhere
in the graph. On composite controls it can charge a high ratio in
a small block against unused capacity outside that block. Here is
a more local comparison, together with an exact composition law.
The comparison has a more general Lean proof below. The composition law is on paper. The price
choice for all first failures is open.

## A sufficient test

Fix positive endpoint weights $w$ with total $W$. For positive
intermediate demands $a$ use the [coverage rates](EchoMixed.md)
$h^a_{ij}$ with capacity $w(B_i(T))$ on a cut. Assume the rates on
arcs are positive. This holds at every first shifted failure for
all positive prices by [EchoFirst](DirectCH/EchoFirst.lean). Put
$$
 s_{ik}(a)=1-\max_{i\to j\to k} 1/h^a_{ij}
$$
on ordered distinct nonedges $ik\in E$, with the maximum zero
when the set is empty. Define
$$
 \begin{aligned}
 g &= A^\top w-Ew,\\
 L(w,a)&=\sum_{ik\in E}w_iw_k\,[-s_{ik}(w)s_{ki}(a)]_+,\\
 M(w,a)&=g^\top(a-w)-L(w,a).
 \end{aligned}
$$
We ask for $a>0$ with $\sum a_i=W$ and $M(w,a)\ge0$.

By [mixed_product](DirectCH/EchoMixed.lean), discarding favorable
products and using only the gap mask gives
$$
                 2g^\top w+M(w,a)\le0.                       \tag{1}
$$
At a first shifted failure $g^\top w=W>0$, so finding the prices
in either orientation would give a contradiction. The total mass
constraint is optional for the implication. It avoids a weakness of
the test on controls with $g^\top w<0$. For $a$ tending to zero the
loss tends to the total row shortfall, which may be much smaller
than $-g^\top w$. On the four controls where the two-ratio calculation
failed, it is less than 0.4 percent of $-g^\top w$.

## Arbitrary second routes give a linear program

[GapRoute](DirectCH/GapRoute.lean) and [GapRepair](DirectCH/GapRepair.lean)
prove a stronger test in Lean. Keep the first rates fixed. On the second
side let $a_j\ge0$ and give every ordered gap a variable $p_{ik}\ge0$.
Require
$$
 \sum_j a_j=W,\qquad
 \sum_{k\in Z_i}w_k p_{ik}=a(O_i),\qquad
 \sum_{k\in B_i(T)} w_kp_{ik}\ge a(T) \quad(T\subseteq O_i).     \tag{3}
$$
Here $B_i(T)=Z_i\cap\bigcup_{j\in T}O_j$. The original choice
$p_{ik}=1-s_{ik}(a)$ is admissible by **canonical**. More generally
one can split $a_j$ for each $i\to j$ among endpoints
$k\in O_j\cap Z_i$ with total receipt $w_k p_{ik}$.
Such splits imply (3) and conversely exist by the capacitated Hall
criterion. The Lean proof uses (3) directly.

The sufficient inequality becomes
$$
       g^\top(a-w)\ge
       \sum_{ik\in E}w_iw_k\max(0,(p_{ik}-1)s_{ki}(w)).          \tag{4}
$$
Use one upper-bound variable per maximum with two linear constraints.
There is no second price calculation inside this linear program.
Theorem **Route.bound** proves that (1) holds with these new
receipts. It tests them against the opposite quote. For every
$i\to j\to k$ the opposite quote is bounded by the reverse coverage
rate on $j\to i$. The cut inequalities transport this comparison
through the row and the row equality permits signed tests. Summing
the reverse rates gives the product bound.

**literal_CH3_of_gap_repair** uses a solution at unit weights.
**literal_CH3_of_mass_routing** would close cutoff three if a solution
could always be constructed in one orientation of a completed first
failure. The existence assertion is the missing step.
[DegreeTilt](DegreeTilt.md) computes the exact minimum over second
routes by two families of cuts and tests a formula for the demands.

### An exact separation at fixed prices

For the 8-vertex graph with bit rows $(4,9,56,144,224,194,3,65)$
take
$$
 \begin{aligned}
 w&=(2621,923,2771,716,1241,764,302,2165),\\
 a&=(2623,921,2771,716,1241,764,302,2165).
 \end{aligned}
$$
Here $g^\top(a-w)=11560$. At the canonical second prices the right
side of (4) is $54379617925/2410806$. With the explicit twenty
path payments in [the checker](check_mass_prices.py) it is
$25880500/2721$. The margin changes from $-26510700565/2410806$
to $+5574260/2721$. This separates the routings at the specified
$a$. A different $a$ can already pass the canonical test.

### A dual form for further work

With the first quotes fixed, write $y_{ik}$ in the closed interval
between zero and $-s_{ki}(w)$. The maximum margin in (4) equals
$$
 \min_y\left[
 W\max_j\left(g_j+\sum_{i\in I_j}w_i
       \max_{k\in O_j\cap Z_i}y_{ik}\right)
      -\sum_{ik\in E} w_iw_k y_{ik}-g^\top w\right].            \tag{5}
$$
[HeadResponse](HeadResponse.md) proves the nonnegative-margin
equivalence in Lean with the opposite sign convention for the box.
For the value formula, assume each arc can continue to a gap,
as it can on a first shifted failure. Replace each negative maximum in
the objective by the minimum of $y_{ik}(p_{ik}-1)$ over its interval.
The prices and flows form a compact convex polytope and the intervals
form a box. Interchange the minimum and maximum by finite minimax.
For fixed $y$, each incoming arc places its entire demand on a
highest-scoring endpoint. The common head weights then put all $W$
on a highest-scoring head. This gives (5). A proof of nonnegativity
for every $y$ would suffice.

## An exact composition rule

Replace each vertex of a loopless 3-free template by a nonempty
block with complete joins prescribed by the template. Require
$a$ to preserve the total mass of **each** block. Write $U$ for
the vector of these totals.

The internal and external heads at each row reach disjoint target
sets. Thus the density decomposition acts on the two parts separately.
External heads in the same block have identical gap targets, all of
them entire blocks. At a positive threshold, any minimizing cut can
therefore take the entire block as soon as it includes one such head.
Consequently the external reserves for both assignments are precisely
the template reserves at $U$. The internal ones are computed on the
respective blocks, as in [GraphDiscounts](GraphDiscounts.md).

The external part of $g$ is constant on each block. Its contribution
to $g^\top(a-w)$ vanishes. Writing $B$ for a block gives
$$
                 M(w,a)=\sum_B M(w_B,a_B)-L(U,U).            \tag{2}
$$
In particular there is **no loss** when, on the template, opposite
reserves always have the same weak sign.

## A family with unbounded total shortfall relative to slack

Suppose $w_i+3w(O_i)=C$ throughout, and put $e=W-C>0$.
Add three singleton blocks to make a directed square with the old
graph first. In cyclic order let the four masses be
$$
                    W,\quad B=W+7e/20,\quad
                    C'=W-e/10,\quad D=W+e/20 .
$$
Extend $a$ by using the same prices as $w$ on the new vertices.
Since the old mass is preserved, (2) applies. On the template
the signs of the reserves in cyclic order are the signs of
$$
           C'-B,\quad D-C',\quad W-D,\quad B-W,
$$
namely minus, plus, minus, plus. Opposite products are positive.
Thus $M$ is unchanged, including at every subsequent extension.

The new row constant is $4W+e/20$. The updated total and difference
are $W'=4W+3e/10$, $e'=e/4$. Let $D_0$ denote the total weighted
shortfall at $w$, summing the maximum row shortfall times the weight
of its row. This quantity is additive over the disjoint internal and
external cuts. Its increment on the square is
$$
                W(B-C')+C'(D-W)=We/2-e^2/200 .
$$
The denominator $-g^\top w=We$ increases by just $3e^2/40$.
The increases of this denominator are summable, since the successive
values of $e$ decrease geometrically. Meanwhile each shortfall
increment is at least $99We/200$ since $0<e<W$. Thus the ratio of
shortfall to slack tends to infinity even though (2) preserves
the margin exactly.

[check_mass_prices.py](check_mass_prices.py) searches using the
two-ratio LP with a total mass equality, then verifies the selected
positive rational demands against the actual loss when necessary.
For all 14 base controls the comparison succeeds. The script checks
the margin directly on the first enlargement, then verifies the
shortfall ratio exceeds 15 after 32 enlargements by the exact
recurrences. These enlargements are composite by construction.

On Colab, the same-mass search passed the 542 sampled controls and
all 945 positive-weight substitutions of [GapBalance](GapBalance.md).
The two-ratio estimate certified 753 substitutions. The remaining
192 used the actual opposite loss at the canonical second prices.
There were 117 other substitutions without a positive forward
equalizer. These are tests of the construction on instances with
negative $g^\top w$. They do not supply a first-failure example or
a proof of the universal hypothesis.
