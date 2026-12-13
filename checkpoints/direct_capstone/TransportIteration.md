# Alternating endpoint prices

[TransportQuote](DirectCH/TransportQuote.lean) and
[TransportPressure](DirectCH/TransportPressure.lean) give a way to improve
the score after a minimum-cut computation. [TransportIteration](DirectCH/TransportIteration.lean)
proves two competing bounds on successive budgets.
[TransportOrbit](DirectCH/TransportOrbit.lean) starts this iteration at
a completed first failure and proves a conditional implication to literal CH.
Ruling out sustained contraction remains open.

[Simultaneous updates](TransportLimit.md) have an exact limiting
value. Its square bounds the alternating ratios from above. A two-link
certificate handles the entire delayed family in the final section.

## An update from one optimum

Let $A$ be adjacency, $H=\mathrm{Id}+qA-J$, $w>0$ and
$s=(q-1)Aw-A^\top w$. Assume $s>0$. The cost of an endpoint vector is
$C(a)=\sum_i a_i s_i$. At each [separation](TransportAffinity.md),
the left request at $i\to j$ is $a_i w_j$ and the right request
at $k\to l$ is $w_k b_l$. Start with $a=b=w$.

For one separation, write $c,d$ for the arrays of requests.
Minimize $c^\top h+d^\top g$ with $h,g\ge0$ and $h_e g_z\ge1$
on the links. [Successive cuts](TransportReversal.md) attain this
minimum on positive inputs. For an optimum $(h,g)$ the two costs
are equal. Every signed array $x$ gives a new lower bound
\[
  2\sum_e c_e h_e x_e
   \le \sum_e c_e x_e^2 u_e+\sum_z d_z v_z
\]
for **every** feasible $(u,v)$. Indeed, for $\epsilon>0$ the pair
\[
 ((1-\epsilon x_e)^2 h_e+\epsilon x_e^2 u_e,\quad
     g_z+\epsilon v_z)
\]
is feasible by Cauchy–Schwarz on each link. Compare costs to the optimum,
divide by $\epsilon$ and take $\epsilon$ down to zero. Lean chooses a
specific positive $\epsilon$ in the event of a violation. Taking $x=1$
and interchanging the two sides proves equality of costs.

Sum over the separations and form the outgoing price
\[
 P_i=\sum_{t,j:\ i\to j} w_j h^{(t)}_{ij}.
\]
The total optimal score is $2\sum_i a_i P_i$. Replace the left vector by
\[
               a'_i=a_i(P_i/s_i)^2 .
\]
The old optimum certifies a new score of at least $2C(a')$ by using
$x_{ij}=P_i/s_i$. This choice maximizes the guaranteed score less the
cost of the new left vector, separately at each vertex. The increase
in the guaranteed surplus over the two budgets is exactly
\[
 [C(a')-C(b)]-[2\sum_i a_iP_i-C(a)-C(b)]
 =\sum_i a_i\frac{(P_i-s_i)^2}{s_i}.
\]
Recompute the optimum. For the right update, replace $P_l$ by
$\sum_{t,k:\ k\to l} w_k g^{(t)}_{kl}$ and update $b$ instead.
Alternate sides. There is no rate grid or choice of step length.

## What would force a contradiction

Write $u_0=u_1=w$ and let $u_{n+2}$ replace $u_n$, holding
$u_{n+1}$ fixed. Write $C_n=C(u_n)$ and $m_n=\sum_i u_n(i)$.
For positive iterates, starting with $n=0$,
\[
                       C_{n+2}^2\le C_{n+1}C_{n+3}.
\]
In fact the next optimum has half-score at least $C_{n+2}$.
Cauchy–Schwarz bounds its square by $C_{n+1}C_{n+3}$. Thus the ratios
starting with $C_2/C_1$ cannot decrease.

At a completed first failure, use $w=H^{-1}\mathbf1$. Here $s=Ew+\mathbf1$
for the ordered nonedge matrix $E$. Every arc has a partner by the
[first-band cut](TransportFlow.md) on its singleton and completion. This
ensures positive prices at the required incidences and positive iterates.
The diagonal bound gives the competing inequality
\[
  2C_{n+2}\le C_{n+2}+C_{n+1}-m_{n+2}-m_{n+1}.
\]
In particular **one nondecreasing step** already contradicts a first
failure. For every $M\ge1$ bounding all $s_i$ from above,
\[
 C_{n+1}\le \left(\frac{M-1}{M+1}\right)^n C_1 .
\]
The nondecreasing ratios and geometric upper bound are compatible
when the limiting ratio is below one. A proof that the limiting
ratio is at least one in the first-failure setting would close this
gap. The Lean implication `literal_CH_of_price_iteration` only requires
a violation of the inequality with the two masses.

## Certified tests and a delay from substitution

[The Colab checker](check_transport_iteration.py) uses integral
minimum cuts on rational inputs. It certifies the optimal squared
prices by proportional flows inside blocks and checks the reciprocal
inequalities across all blocks. Increasing the left requests and
decreasing the right requests can only decrease the optimal left
prices. This follows by comparing the two optima with their pointwise
minimum on the left and maximum on the right, and the opposite pair.
The proof in `Quote.antitone_left` uses uniqueness on active arcs.
Consequently two cut computations bound each update on an entire
interval of inputs. Integer square roots and outward rounding give
certified intervals even after the exact iterates become irrational.

On the ten earlier controls in both orientations, the first strictly
positive budget difference appeared within two updates. Both orientations
of the higher-cutoff controls from [the flow test](TransportFlow.md)
passed at update one for each $q=4,5,6$. These positive equalizers
have negative shifted margin. They are tests of the method outside
the first-failure hypotheses.

The following family shows why a fixed number of updates is a poor
target without a structural hypothesis. Let $B$ have bit rows
$(10,1540,264,640,41,133,1041,322,593,1120,52)$. Replace every vertex
of the interval circulant $C_{3r+1}(1,\ldots,r)$ by $B$ with complete
joins. The first update is on the left.

| $r$ | Order | First positive difference |
|---:|---:|---:|
| 1 | 44 | 4 |
| 2 | 77 | 6 |
| 4 | 143 | 11 |
| 8 | 275 | 20 |
| 16 | 539 | 38 |

The checker evaluates the 44-vertex case both directly and by symmetry.
For the larger orders it uses the following reduction. Give each block
the same forward equalizer of total one. The allowance becomes $r+s_i$
using the internal allowance $s_i$. Squares are either entirely internal
or entirely between blocks. The external left and right prices are
constant $\lambda=\sqrt{\sum b/\sum a}$ and $1/\lambda$, respectively,
for identical endpoint vectors in each block. Indeed pair external
steps $d$ and $r+1-d$ with both intervening steps equal to $r$. This
is a bijection of the outer arcs. Inside each such pair of joins all
links are present, giving proportional matching and attaining the
constant price bound.

**No fixed horizon covers these substitutions.** The following argument
is on paper. For a left update the outgoing price is $r\lambda+P_i$.
Expanding the difference per block gives
\[
 C(a')-C(b)=
  2\lambda\sum_i a_i P_i-\sum_i(\lambda^2 a_i+b_i)s_i
  +\sum_i a_i\frac{(P_i-\lambda s_i)^2}{r+s_i}.
\]
At each fixed update index both vectors tend to $w$ as $r$ tends to
infinity. This follows by induction from the update formula, since
the internal prices are continuous on positive inputs. To see continuity,
sandwich nearby requests between common multiplicative perturbations in
opposite directions. The optimal prices at those two extremes scale by
reciprocal square roots of the perturbation ratios, so monotonicity
squeezes the intermediate prices.

The limiting difference is the internal initial score minus $2C(w)$
for either side. It is strictly negative. With initial arc requests
$w_iw_j$, arc $(6,10)$ has more mass than its entire partner set
$\{(5,7),(2,8)\}$. Slightly lower its left price from one and raise
its partners' right prices reciprocally, holding all other prices at
one. This strictly reduces cost. Since $C(w)=w^\top A_Bw$, the result
follows. Therefore any prescribed finite prefix has strictly decreasing
budgets for sufficiently large $r$. Each such substitution has a proper
module, excluded on a first failure by [TransportPrime](DirectCH/TransportPrime.lean).
