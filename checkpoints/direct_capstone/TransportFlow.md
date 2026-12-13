# Matched and unused requests on opposite arcs

[TransportFloor](DirectCH/TransportFloor.lean) uses proper-support
minimality to bound each outgoing price separately. [TransportFlow](DirectCH/TransportFlow.lean)
then credits the part of the row budget that the matching leaves unused.
The result is conditional. Constructing the flows on the remaining
first failures is open.

[Alternating endpoint prices](TransportIteration.md) describes how to
choose the next budgets directly from minimum cuts, with an exact
lower bound on the gain at each update.

## The first-band floor

Take a completed first shifted failure. Write $H=\mathrm{Id}+qA-J$,
$w=H^{-1}\mathbf1>0$, $O=Aw$, $I=A^\top w$ and
$s=(q-1)O-I$. Fix a vertex $i$ and a nonempty $S\subseteq N^+(i)$.
Let $R_i(S)$ be the union of the out-neighbors of $S$ outside $N^+(i)$.
Each such target lies on the first distance band. A two-step walk to
it has no shortcut, and completion supplies a return of length exactly
$q-1$ by freeness.

Restrict $w$ to $S$. This is a proper support since $i\notin S$.
Some $x\in S$ satisfies
\[
 w_x+q\,w(N^+(x)\cap S)\le w(S).
\]
Its other exits lie in $N^+(i)\setminus S$ or $R_i(S)$.
Compare $w_x+qO_x=w_i+qO_i$ to get
\[
 q\,w(R_i(S))\ \ge\ (q-1)w(S)+w_i.
\]
The same small row pays for both parts of this cut. This is the
proper-support argument used in [the transfer theorem](TransportVariance.md),
applied before moving the prices to one head.

The [local price construction](DirectCH/SquareRate.lean) gives each
$i\to j$ a witness $S$ containing $j$. Taking the whole witness in
its removal inequality gives $h_{ij}w(S)\ge w(R_i(S))$. Consequently
\[
                 h_{ij}\ge L_i:=\frac{q-1+w_i/O_i}{q}.
\]
This applies to the particular reciprocal prices that pay the
diagonals. An arbitrary feasible pair of abstract reciprocal prices
need not satisfy this lower bound.

At $q=3$ even the entire pivot row gives a restriction.
Since the nonneighbor mass is $2O_i-I_i-1$, we get
$3I_i+w_i+3\le4O_i$ in the normalization $Hw=\mathbf1$.

## The certificate

Choose $a,b\ge0$ with $a+b$ nonzero. At each separation $1\le t\le q-2$,
link $e=(i,j)$ and $z=(k,l)$ when $j\to^t k$ and $l\to^{q-1-t} i$.
Use a left amount $F_{ez}$, a right amount $U_{ez}$ and a score
$R_{ez}$ on each link. Suppress the index $t$ on these arrays.
The amounts are nonnegative, with
\[
 \sum_z F_{ez}\le a_i w_j,\qquad
 \sum_e U_{ez}\le w_k b_l,\qquad R_{ez}^2\le F_{ez}U_{ez}.
\]
One can take all three arrays zero off the links and all scores
nonnegative. The first band's unused left budget earns its floor.
The target is
\[
 \boxed{\quad
  2\sum_{t,e,z}R^{(t)}_{ez}
   + \sum_{e=(i,j)}L_i\left(a_iw_j-\sum_z F^{(1)}_{ez}\right)
     \ \ge\ \sum_i(a_i+b_i)s_i .
       \quad}
\]
On each link the two shadow prices satisfy $h_e g_z\ge1$, so
$2R_{ez}\le F_{ez}h_e+U_{ez}g_z$. After adding the floor on the unused
amount, the total payment is at most $(a+b)^\top Ew$, where $E$ marks
ordered nonedges. By $s=Ew+Hw$, the displayed target contradicts
$Hw=\mathbf1$. The proof works at every cutoff $q\ge3$.

A finite linear program results by choosing a list of positive rates
$\gamma$. A variable $r\ge0$ contributes $(\gamma r,r/\gamma,r)$
to $(F,U,R)$. Summing several rates on one link preserves the cell
inequality by Cauchy–Schwarz. The Lean result allows any feasible
cell amounts. The finite rate list is a search choice.

## Exact checks on negative-margin controls

Run [check_transport_flow.py](check_transport_flow.py) in Colab with
SciPy, NetworkX and SymPy. The checker sets $w$ proportional to
$(\mathrm{Id}+qA)^{-1}\mathbf1$, of total one. It checks positivity,
negative shifted margin, freeness, completion and the proportional
floor by integral cuts. These are tests of a proposed construction
outside the first-failure regime.

* **One arc at three.** On an arc $j\to k$, support $a$ at $k$ with
  weight $t$ and $b$ at $j$ with weight $1-t$. Use just rate one.
  The links are $l\to i$ from $l\in N^+(k)$ to $i\in N^-(j)$.
  For each vertex cover of this bipartite graph let $B,C$ be the two
  selected masses under $w$. The max-flow min-cut theorem requires
  \[
    (2-L_k)(tB+(1-t)C)+L_ktO_k\ge t s_k+(1-t)s_j .
  \]
  Intersecting these intervals over covers gives the exact range of
  $t$. All ten earlier controls pass in each orientation. On the
  36-vertex substitution in the checker, setting $L=0$ fails for
  every arc and every $t$. The actual floor succeeds on $2\to30$
  with $t=101/200$.
* **Several arcs at three.** On the 44-vertex obstruction from
  [endpoint variance](TransportVariance.md), no single arc works,
  even with the floor. The unrestricted endpoint LP with rate one
  pays the target with surplus greater than $0.0078$ in both
  orientations, normalizing $\sum(a+b)=1$.
* **Unequal amounts.** For $q=4,5,6$ replace vertex zero of the
  directed $(q+1)$-cycle by the circulant on $3q-1$ vertices with
  differences $1,3$. In both orientations the rate-one LP fails.
  Its dual certificate uses $h_e,g_z\ge0$, $h_e\ge L_i$ on the first
  band and $h_e+g_z\ge2$ on each link. The checker verifies that
  every weighted outgoing and incoming price sum, aggregated across
  the bands, is strictly below the corresponding $s_i$. These prices
  bound the rate-one objective from above. The rates
  $1,97/100,100/97$ together yield a certified positive surplus on
  each example.

The floating-point solver proposes amounts or dual prices. The
checker rebuilds the endpoint budgets and checks the inequalities
in rational arithmetic. No solver output enters Lean. The examples
with substitutions have proper modules, which first failures cannot have.

The root implication `literal_CH_of_budget_flow` allows either orientation.
It only asks for this certificate on a stable, completed first failure
after both original prices and both variance tests have failed.
