# Pricing the second routing with two families of cuts

On a fixed graph, the [routing problem](MassPrices.md) can be solved
without guessing second coverage rates or path payments. A degree
rule for the demands passes small tests, but fails on the completed
graph below. A local choice succeeds on the same graph. Whether a
choice always exists on a minimal failure of CH(3) is open.

## Exact test at fixed demands

Use positive weights $w$ of total $W$ and nonnegative head demands $a$.
For row $i$ write $O=O_i$, $Z=Z_i$, $B(T)=Z\cap\bigcup_{j\in T}O_j$.
Take the [first coverage prices](EchoMixed.md) with both weights $w$
and put $s_k=1-Q_{ki}$ on $Z$, where $Q_{ki}$ is the largest reciprocal
first rate on a path $k\to l\to i$, or zero if there is no path.
Assume first rates are positive on arcs. Every head then has a
nonempty target set. Write $r_k$ for the total routed to $k$ in this
row. The cost before multiplying by $w_i$ is
$$
                    \sum_{k\in Z} [s_k(r_k-w_k)]_+ .
$$

For $t>0$ put $P_t=\{k\in Z:s_k\le-t\}$ and $N_t=\{k\in Z:s_k\ge t\}$.
The exact minimum row cost is
$$
\begin{aligned}
 \int_0^\infty (L(t)+U(t))\,dt,\qquad
 L(t)&=\max_{T\subseteq O}\big[w(P_t\setminus B(T))-a(O\setminus T)\big],\\
 U(t)&=\max_{T\subseteq O,\ B(T)\subseteq N_t}
                  \big[a(T)-w(B(T))\big].
\end{aligned}
$$
Only the distinct positive values of $|s_k|$ are needed. Both maxima
are nonnegative and nonincreasing, so these are finite staircase sums.
The lower test asks how much demand can reach the targets that want
a minimum receipt. The upper test counts heads whose entire choice
of targets is subject to a ceiling.

[GapThreshold](DirectCH/GapThreshold.lean),
[GapChoice](DirectCH/GapChoice.lean) and
[GapTariff](DirectCH/GapTariff.lean) prove the exact comparison
**priced_iff_route** in the following finite form. Put amounts
$b_k\ge0$ at the targets and require
$$
                  L(t)\le b(P_t),\qquad U(t)\le b(N_t)
                  \quad(t>0).
$$
The budget is $\sum_k b_k|s_k|$. The weighted total over rows admits
exactly the same upper bounds as the routing cost. To read off the
integral formula, put each drop of $L$ or $U$ at a target of the
corresponding sign leaving at that threshold. Conversely integrating
the two inequalities charges each $b_k$ for length $|s_k|$. This last
description of the minimizing amounts is on paper.

* From a routing take $b_k=|r_k-w_k|$ when the product in the cost
  is positive and zero otherwise. The cover for $T$ gives the upper
  bound. Subtracting that cover from the row total gives the lower one.
* In the other direction take arbitrary $y_k$ between $0$ and $s_k$.
  Put $z_j=\min_{k\in B(\{j\})}y_k$. At level $t$, use
  $T=\{j:z_j\ge t\}$ for the upper test and $T=\{j:z_j>-t\}$ for
  the lower one. The finite layer sums give
  $\sum_j a_j z_j-\sum_k w_k y_k\le\sum_k b_k|s_k|$.
  For each $y$ send the entire demand of each head to one minimizer.
  Finite minimax over these assignments and the endpoint choices
  $y_k\in\{0,s_k\}$ gives one mixture for all choices. Taking the
  adverse endpoint on each target gives the required cost. Testing
  only the extreme prices before mixing would miss fractional $y$.

## A functional choice

Let $D_j=w(I_j)-w(O_j)$ and take $u>0$ with $u\ge\max_j(-D_j)$.
[GapDrift](DirectCH/GapDrift.lean) sets
$$
 a_j=w_j(1+D_j/u),\qquad V=\sum_j w_j D_j^2.
$$
There is no change in total mass since $\sum w_jD_j=0$. If the graph
is 3-free and $w_j+3w(O_j)=C$ is constant, then
$g_j=w(I_j)-w(Z_j)=2D_j+C-W$ and
$$
                        g^\top(a-w)=2V/u .
$$
Thus a sufficient condition is that the weighted cut sum is at most
$2V/u$. The theorem **literal_CH3_of_tilt_cuts** applies at unit
weights on any spanning $r$-out-regular subgraph at $0<n\le3r$.
At a first shifted failure $C=W+1$ and $\max_j(-D_j)>1$ by the
weighted balance theorem. **literal_CH3_of_degree_tilt** would
close CH(3) if the budget worked at this maximum in either orientation
of every completed first failure. That hypothesis is unproved.

## Why one scale can fail

Use the 9-vertex graph with bit rows
$(78,148,136,208,288,69,130,272,33)$. It is 3-free and every gap has
a two-step path in each direction. Its forward equalizer is
$$
 w=(1528,631,625,631,4,730,625,2182,2290),\quad W=9246,\quad C=9064.
$$
Its reversal is isomorphic by the permutation $(0\ 7)(1\ 2)(3\ 6)(4\ 5)$.
It has $u=658$ and $V=1235237072$.

Start with this graph as the distinguished block. At each of four
stages use a directed square with the distinguished block first.
Each of the other three blocks is a balanced iterated square on $m$
copies of the original graph, with $m=16,64,256,1024$ successively.
If the first block has total $X$ and row constant $H$, set
$\rho=1-(W-C)/(mW)$ and choose the three new block masses by
$$
            H+3Y=\rho Y+3Z=\rho Z+3T=\rho T+3X .
$$
The common value is the next $H$, the new total is $X+Y+Z+T$.
The construction preserves completion, 3-freeness and isomorphism
to the reversal. For the last property reflect the square fixing
its first block and interchange the two identical adjacent blocks.

In each bottom copy the weights are $y w$ and the imbalances
are $yD+z$ for a constant $z$ contributed by the ancestors.
With $U$ the maximum deficit of the whole graph, the requested
masses are $a_j=yw_j(1+(yD_j+z)/U)$ in that copy. Three cuts alone
force the cost
$$
       266y[730y-a_4]_+ + 726y[a_0-1262y]_+ .
$$
In rows 1 and 3 only head 4 can reach target 5. Each lower charge
has coefficient $133y$. In row 5 head 0 can reach only 1 and 3,
both with upper coefficient $726y$. External heads cannot reach
internal gaps and internal heads cannot reach external gaps.
Thus each of these cuts still applies inside the whole graph.

There are 36,729 vertices. Summing the three charges gives more
than $1.144$ times the credit, in either orientation. The ratio of
row constant to total mass is between $0.999994$ and $1$. This is
a counterexample to the degree rule on completed equalizers.
It has proper modules and is not a first failure.

Instead tilt **within each copy** with its own imbalances $yD$
and scale $658y$. Every block keeps its total, so the external
part of $g$ contributes no change. All balanced squares have zero
reserves. At each distinguished square $0<Z<X<T<Y$, so the signs
of the four reserves are minus, plus, minus, plus. Opposite signs
agree in pairs and the original external routing pays zero.
The total loss and credit therefore both scale by the sum of $y^2$
over copies. The ratio drops below $0.393$.

## Exact checks

[check_degree_tilt.py](check_degree_tilt.py) computes the two finite
sums with rational arithmetic and checks the large example by grouping
identical copies. Use `--substitute --sample` to reproduce the Colab
sweeps. The peak estimate uses the largest magnitude of each sign in
the entire row times the corresponding maximum deficiency at $0^+$.

| Controls | Count | Worst loss / credit | Worst peak / credit |
|---|---:|---:|---:|
| Base | 14 | 0.392686 | 0.613675 |
| Positive substitutions | 945 | 0.465429 | 0.695080 |
| Sampled positive equalizers | 542 | 0.392686 | 0.613675 |

Entries are rounded up. The sample can include repeated graphs.
All these controls have $C<W$. The finite tests and the construction
are separate from the Lean results.
