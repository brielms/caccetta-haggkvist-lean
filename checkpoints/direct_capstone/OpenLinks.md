# Open walks for the four-state arc inequalities

**CH(3) remains open.** A mixture of four-step walks can work on
graphs where every stationary measure fails. There is also a prime,
maximal 3-free graph on 13 vertices where **no** such mixture works.
A new reduction excludes this example from the class needed for
the unrestricted problem.

The files use `LeanCH.DirectCapstone.SquareLift`. The two literal
theorems live directly in `LeanCH.DirectCapstone`. Vertex labels in
the examples start at zero.

## The remaining question

For an arc $e=(u,v)$ define its row, indexed by vertices, by
$$
 C_{e,x}=2[ u\to x,\ v\to x ] -
            [x\to v,\ u\not\to x,\ x\ne u].
$$
Thus $(Cw)_e=\psi_2(u,v)$ and the four-state dual asks for
$\mu\ge0$ of positive mass with $C^\top\mu\le0$. The head and tail
marginals can differ.

The following two restrictions can be imposed together.

* Every arc has a common successor (`ArcCore.Covered`).
* There is an entrywise nonnegative matrix $R$ with
  **$C^\top R=I$** (`ArcCore.Full`). Column $i$ is a measure on
  arcs that charges exactly one unit at $i$ and zero at every other
  vertex. In particular every vertex has two adjacent predecessors.

[FrameExit](DirectCH/FrameExit.lean) proves `literal_CH3_of_arc_frame`.
It suffices on every nonempty arc set of a 3-free graph passing
these two tests to find, for each $w\ge0$, an arc with $(Cw)_e\le0$.
The stronger construction in `literal_CH3_of_open_links` asks for
a mixture of open walks of some positive length, allowed to depend on
the graph. Four steps on every such graph would suffice. The length-one
option includes every unrestricted dual. **Existence is unproved.**
No maximality assumption occurs in this reduction.

## Why the rectangular inverse exists on a least failure

[ArcSupport](DirectCH/ArcSupport.lean) minimizes the order over
violations of the unrestricted weighted arc inequality. A violating
law has $w\ge0$ and $Cw>0$. Every arc $u\to v$ has a positive-weight
common successor $x$. Applying the same fact to $v\to x$ gives
$y$ of positive weight with $x\to y$. Hence the positive support
still contains an arc. Restricting to it preserves strictness on
all retained arcs. By minimality $w>0$, and **every** nonnegative
vector with a zero coordinate has a nonpositive row.

[ArcHull](DirectCH/ArcHull.lean) turns that boundary property into
the inverse for an arbitrary finite rectangular table. Write
$m_e=(Cw)_e>0$. For any signed $y$, take
$t=\min_i y_i/w_i$. Applying the boundary test to $y-tw$ gives
$$
             \min_e (Cy)_e/m_e \le \min_i y_i/w_i .
$$
For a fixed $i$, minimax gives a probability on the normalized rows
$C_e/m_e$ whose mean is coordinatewise at most $e_i/w_i$. Both sides
pair to one against $w>0$, so every coordinate is equal. Scaling
gives column $i$ of $R$. This argument is specific to the minimum
order of an **unrestricted** failure. It would be incorrect to
assume the boundary test after minimizing only a failed four-step test.

The convex separation argument in MIT project 03, `src/P/M01877.lean`
in [source archive 4](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part4of14.tar.gz),
suggested using the normalized hull. The Lean proof here uses the
repo's finite minimax theorem.

## Joining independent choices

[OpenLinks](DirectCH/OpenLinks.lean) takes nonnegative edge tables
$f_t$ supported on arcs, $0\le t<k$. Link $t$ runs from marginal
$p_{t+1}$ to $p_t$, in order of decreasing $t$. Only the adjacent
marginals have to match. The start has positive mass. The four-state
inequalities are imposed on $\sum_t f_t$.

The [MIT source collection](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html)
contains a useful conditional self-coupling in project 03.
See `src/P/M77800.lean` and `src/P/M90108.lean` in
[archive 5](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part5of14.tar.gz).
[Layer joining](DirectCH/FiberJoin.lean) adapts this idea to
**different** finite tables. If $q_i$ are weights on labelled objects,
$\pi(i)$ is a label with mass $p_{\pi(i)}$, and the row sums of
$f$ are $p$, use
$$
        r_{iy}=q_i f_{\pi(i),y}/p_{\pi(i)} .
$$
For a zero fiber both the original weights and the corresponding row
of $f$ vanish, so the zero convention preserves both marginals.
`Fiber.first_test` and `Fiber.next_test` preserve every real-valued
test of the previous objects and the new link respectively.

[LinkMix](DirectCH/LinkMix.lean) iterates this extension, keeping all
edge tests at all positions simultaneously. [MixDual](DirectCH/MixDual.lean)
proves `open_iff_mix` in both directions. Thus the $k$ tables with
$k|A|$ arc entries represent the full walk-mixture problem without
enumerating walks. Walks may repeat vertices.

## What works and what fails

**Thirteen vertices.** [OpenThirteen](DirectCH/OpenThirteen.lean)
uses bit rows
$$
 (30,516,232,144,1026,2368,280,4384,1,492,934,347,2419)
$$
and weights
$$
 (1,45,34,34,60,17,23,34,56,1,1,1,1).
$$
Starting at $d_0=0$, bounds
$d_{t+1}(u)\le (Cw)_{uv}+d_t(v)$ hold on every arc, with $d_4\ge1$.
Summation against the links cancels the three inner marginals.
Consequently all four-step mixtures have positive total cost.
The single arc $8\to0$ pays the unrestricted test. Furthermore
vertex 10 cannot receive any positive charge, so
`ArcCore.thirteen_not_full` excludes the graph from the new reduction.

**Twenty-eight vertices.** All arcs have a common successor. In
[OpenTwentyEight](DirectCH/OpenTwentyEight.lean), a potential
certificate rules out every stationary solution, but these four
walks work with equal mass.
$$
\begin{array}{ccccc}
 1&8&17&25&4\\
 1&9&16&27&7\\
 1&10&19&26&4\\
 1&11&18&24&7
\end{array}
$$
Each row is traversed from left to right.
[The Colab checker](check_open_links.py) additionally certifies
all 28 unit columns by clearing denominators and verifying the
products with integer arithmetic. The checker also verifies primeness
of the 13-vertex graph. Those two checks are external to Lean.

## How the four links extend to substitutions

Let a base vertex $i$ be replaced by a fiber with a probability $s$.
Across distinct fibers all adjacencies agree with the base graph.
Write $h_x$ for the mass of predecessors of $x$ **in its own fiber**.
Assume
$$
                        s_x+3h_x\le1 .
$$
This is an internal hypothesis, supplied for example by uniform
mass on an interval circulant $C_{3r+1}(1,\ldots,r)$. Both graphs
are assumed 3-free.

For an arc measure $\mu$ let $L_i=(C^\top\mu)_i$ and write
$A_i,B_i$ for its arriving and departing masses. The strengthened
test `Reserve` asks for
$$
 L_i + t (A_i-B_i)\le0\quad(0\le t\le 2/3).
$$
It suffices to test the two endpoints of this interval. By
`Links.ends`, the difference $A_i-B_i$ for a chain comes entirely
from the terminal and initial distributions.

[LinkSub](DirectCH/LinkSub.lean) spreads each base link $i\to j$
over $x\in i,y\in j$ with factors $s_x s_y$. The intermediate
marginals still match. [LinkBill](DirectCH/LinkBill.lean) gives
the following exact value at $x$
$$
 L'_x=L_i+2h_x A_i+(h_x+s_x-1)B_i .
$$
The new arriving and departing masses are $s_x A_i,s_x B_i$.
Consequently
$$
 L'_x+t(A'_x-B'_x)
 = L_i+(2h_x+s_x t)(A_i-B_i)+(3h_x+s_x-1)B_i.
$$
The coefficient $2h_x+s_x t$ stays in $[0,2/3]$ and the last term
is nonpositive. [LinkClosure](DirectCH/LinkClosure.lean) proves that
the strengthened test survives substitution, including repeated
substitutions and arbitrary unequal fiber sizes.

For a single walk, an integral score at most $-1$ at its end and
nonpositive everywhere else suffices. A closed walk needs only
nonpositive scores. On the eleven-vertex base of the
[212-vertex construction](SquareLift.md#a-graph-with-no-single-arc-solution),
the path $9\to10\to3\to4\to6$ scores
$(0,-1,-2,0,0,0,-1,-2,0,-1,0)$.
[LinkPath](DirectCH/LinkPath.lean) proves `Eleven.family` for every
substitution satisfying the stated hypotheses. This explains why
those links work independently of the chosen circulant sizes.

## A weaker endpoint test

For a nonnegative arc measure of mass one let
$d=\sum_i(B_i-A_i)_+$. A mixture of $k$-step walks has $d\le1/k$.
The converse fails even at four. On the 13-vertex example the exact
minimum of $d$ among all unrestricted solutions is **$1/7$**.
The checker exhibits mass 21 with positive imbalance 3. For the
reverse bound it gives $z\ge0$ and $0\le h_i\le28$ such that
$(Cz)_{uv}+h_u-h_v\ge4$ on all arcs. Summing against any solution
of mass one gives $4\le28d$.

The obstruction therefore comes from fitting four consecutive
marginals. Controlling endpoint imbalance alone is strictly weaker.
Neither a universal endpoint bound of $1/4$ nor the four-link test
on the restricted class is claimed here.
