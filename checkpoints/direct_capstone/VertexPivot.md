# Replacing one vertex at the first zero

**CH(3) is open.** [VertexExchange](DirectCH/VertexExchange.lean)
characterizes all cheaper changes of the arcs at one vertex of a
first shifted failure. [VertexPivot](DirectCH/VertexPivot.lean)
gives a way to construct such a change from one subset. The proof of
the construction is unconditional. Existence of a suitable subset
in the remaining case is open.

## The target

Write $B=I+3A$. Take a prime completed 3-free graph and distinct
strictly positive vectors $u,v$ with
$$
                Bu=B^\top v=\mathbf 1.
$$
Both totals equal $W=v^\top Bu$. Neither vector is normalized to
total one. The theorem `literal_CH3_of_vertex_pivot` proves that the
following statement suffices for literal CH(3) at every order.

Choose either $(D,u,v)$ or $(D^\top,v,u)$. Find a subset $L$
passing the test below, or a [shared payment](SharedPayment.md)
at weights $u$ in the chosen orientation. A proof can use a different
choice on every graph.

## One linear solve per candidate subset

1. Require $3v(L)>1$. Solve $B d=3\mathbf 1_L$ with signed $d$.
   The integer matrix $B$ is the identity modulo three, so this
   solution exists uniquely. Also $\sum_i d_i=3v(L)>1$.
2. Put $t=\min_{d_i>0} u_i/d_i$ and $y=u-td$. The first zero occurs
   at this unique positive $t$. Define $P=L\cap\{i:y_i>0\}$ and
   $X=\{j:y_j>0,\ j\notin P,\ O_j\cap P=\varnothing\}$.
3. The test is
   $$
                 t+3y(X)\ge1.
   $$

Reuse any zero label $k$ for a new vertex of mass $t$ with parents
$P$ and successors $X$. Their disjointness prevents digons and the
absence of an arc from $X$ to $P$ prevents triangles through $k$.
Every surviving old row has load exactly one, since
$By=\mathbf1-3t\mathbf1_L$. The test pays for the new row.
Total mass decreases by **exactly** $t(3v(L)-1)$.

The zero labels matter on both sides of the cut. Requiring $X$ to
avoid edges to all of $L$ can exclude legal arcs to the new vertex's
successors. A vanished parent never receives an edge from a successor
in the relevant triangle, since it has no edge to the new vertex.

## A polynomial number of candidate subsets

[VertexLocal](DirectCH/VertexLocal.lean) gives a sufficient test at
one ordered nonedge $i,j$. Start with $I_i$, omit at most one member
$a$, and add $j$. In Lean use $a=i$ for no omission. Test $3v(L)>1$
and compute $t,y$ as above. It suffices to prove
$$
 y_j=0\qquad\text{or}\qquad
             3y(O_i\cap I_j)\le t+2y_i.                         \tag{1}
$$
This replaces the search over subsets by at most $n^3$ triples in
each orientation. The restriction is only sufficient. The theorem
`literal_CH3_of_nonedge_pivot` keeps the shared payment alternative.

To see why the factor two appears, note that $i\notin L$, so
$y_i+3y(O_i)=1$. Neither $i$ nor any successor of $i$ can point to a
parent of $i$, by three-freeness. Among the positive members of
$\{i\}\cup O_i$ only vertices pointing to $j$ can be lost from $X$.
If $j$ has vanished, even that loss is zero. Thus the new load is
at least $1+t+2y_i$ minus three times the lost mass, proving (1)
suffices.

The criterion uses at most three inverse columns. Write $K=B^{-1}$
and $e_i$ for a unit column. With $a$ omitted from $I_i$ the response is
$$
          d=e_i-Ke_i+3Ke_j-3Ke_a.
$$
Ignore the final term when there is no omission. Indeed
$3\mathbf1_{I_i}=(B-I)e_i$. The qualifying inequality reduces to
$3v_j>v_i+3v_a$ with the same convention. These formulas use the
inverse of $I+3A$, which exists on every graph.

The checker gives a second list of witnesses satisfying (1) for all
eleven controls. Nine use one extra parent alone. The other two change
one parent. On the nine-vertex graph the triple $(1,3,5)$ gives
$L=\{0,3,6\}$ and $y_3=0$. The second inequality in (1) misses by
$36269/45660$ but the first condition holds. The new row has slack
$3137/22830$. Keeping the first condition is essential for that witness.

## Why the order stays fixed

Start with a minimum-order strict shifted failure. Let
$H=B-J$, $w=H^{-1}\mathbf1$ and $T=\sum w$. The shifted inverse
theorem gives $w>0$ and its reverse counterpart with the same total.
Then $u=w/(T+1)$ and $W=T/(T+1)<1$. The reverse law gives $v$.
Equality of $u,v$ would make incoming and outgoing weights equal
everywhere, contradicting the proved contact gap. The theorem
`minimum` chooses the smallest $T$ at this order. A proper 3-free
extension increases at least one row and preserves every other
lower bound, so this graph is completed.

Any construction above has nonnegative prices of total $W'<W$
and load at least one on its positive support. A proper support
would already contradict order minimality, since $W'<1$.
Thus the old labels other than $k$ survive. Scaling the new prices
to total $T$ gives load at least $T/W'>T+1$ everywhere. The new
graph is a first shifted failure with strictly smaller inverse mass,
contradicting minimality. The same proof works after transposition
because the inverse mass is unchanged.

## Exact scope of the unrestricted test

For **any** nonnegative vector $y$ vanishing somewhere, take
$P=\{i:y_i>0,\ (By)_i<1\}$ and form $X$ as above. Ask for $t>0$
with
$$
  y(V)+t<W,\qquad (By)_i+3t\ge1\quad(y_i>0),\qquad
                         t+3y(X)\ge1.
$$
At a first shifted failure `saves_iff` proves equivalence to a
cheaper first shifted failure differing only at edges incident to
one vertex. For the converse, use the positive normalized weights of
the cheaper graph and zero out its changed label. Every deficient old
row must have been a parent of that label. Every successor therefore
belongs to $X$. This includes one-arc reversals. The subset construction
restricts the old loads and need not exhaust this unrestricted test.

The unrestricted test alone has little diagnostic value on controls
with $W>1$, where $y=0$ and $t=1$ work. The exact checks below all use
the more restrictive single-subset construction.

## Exact checks and limits

[check_vertex_pivot.py](check_vertex_pivot.py) checks the response,
first zero, new graph, freeness, row loads and mass decrease in rational
arithmetic. It covers all eight [transport misses](TransportReversal.md)
and both controls where every legal three-column reversal failed.
The eleven successful controls have $W>1$.

* On the 13-vertex reversal control, mask 4881 removes vertex 3 and
  saves $11960/396621$. On the 17-vertex control, mask 87176 removes
  vertex 7 and saves $16840931879698733/332920512536448225$.
* On [the ordered nine-vertex control](DiagonalCuts.md), testing
  every subset in each orientation yields **zero** successes if all
  original parents are retained for the exclusion test. After removing
  the zero labels, exactly **two** work in each orientation.
  Mask 200 removes vertex 3, saves $1547/10346556$ and leaves new
  row slack $3137/22830$.
* The prime balanced graph $C_{11}(1,2,4)$ gives a sharp warning
  against dropping $u\ne v$ from a subset-only conjecture. The
  maximum new load over all qualifying subsets is
  $2671214/2929743<1$. Here $u=v=\mathbf1/10$.
