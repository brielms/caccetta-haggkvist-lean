# Counting nonedges by varying the prices on paths

In a finite orientation without a directed triangle, call a pair
**linked** if it is nonadjacent and there is a path of length two
between the vertices in either direction. Write $E$ for the symmetric
indicator of these pairs with zero diagonal. Write $A$ for adjacency,
with rows indexed by tails.

**Theorem.** If $w\ge0$ is nonzero and $(Aw)_i\ge r>0$ on its positive
support, then
\[
                          w^\top Ew>\tfrac52 r^2.                    \tag{1}
\]
In particular there are more than $5r^2/4$ **unordered** linked pairs
at minimum outdegree $r$. With $m$ arcs on $n$ vertices this implies
$4m+5r^2<2n(n-1)$. [AdaptiveDensity](DirectCH/AdaptiveDensity.lean)
gives the weighted result and literal cycle tests for both counts.
The graph used in the cycle tests need only be loopless.

At $n=3r$ this proves the cycle conclusion for average outdegree at
least $13r/12-1/2$. To settle all of cutoff three by this method,
an ordered count of $3r^2$ would suffice. For tight interval graphs
the ordered count is $3r^2+r$, so the asymptotic coefficient cannot
exceed three.

## The minimum and its two weights

Normalize the outgoing floor to one. Assume the ordered cost is at
most $5/2$ and minimize it on this graph.
[GapMinimum](DirectCH/GapMinimum.lean) allows the support to shrink.
We can restrict to that support since passing to an induced graph
does not create a linked pair. If some positive vertex has no linked
neighbor, every successor of a successor is again a successor.
Restricting to its exits also preserves the floor and can only lower
the cost. Thus by induction it suffices to rule out a positive minimum
with $Ew>0$. See [GapSupport](DirectCH/GapSupport.lean).

Use the notation
\[
  W=\sum w_i,\qquad d=Aw,\qquad g=Ew,\qquad
  G=w^\top Ew,\qquad D=w^\top Aw.
\]
The first variation and signed minimax in
[GapMultiplier](DirectCH/GapMultiplier.lean) give
\[
 h\ge0,\quad h_i>0\ \Longrightarrow\ d_i=1,\quad
 A^\top h=g,\qquad\sum h_i=G.
\]
Write $H=Eh$ and $B=h^\top Ew=w^\top Eh$. Our constants are
\[
 \beta=171351/500000,\quad c=1-\beta,\quad
 C=1+\frac1{c(1+c)},\qquad z=1/16 .
\]

Let $O_i,I_i,Z_i$ be the sets of exits, parents and linked neighbors.
For $T\subseteq O_i$ let $b_i(T)=w(O(T)\cap Z_i)$. We use the
[two-price path theorem](PathCubic.md) in the form
\[
  2w^\top A v\le G+v^\top Ev+2\sum_i w_i(d_i-1)                    \tag{2}
\]
whenever $v\ge0$ and $v(T)\le b_i(T)+d_i-1$ for every such $i,T$.
The two diagonals in the pruning argument are linked pairs, which
is why both terms in (2) can use $E$.

## Charging excess inside a neighborhood

On any induced set of total weight $u$ and positive weights $p$,
suppose each internal outgoing weight is at least $f+s_j$, $s_j\ge0$.
The floor $f$ may be negative. [AdaptiveLocal](DirectCH/AdaptiveLocal.lean)
applies the path theorem with prices $p,cp$ inside the set to get
\[
        \sum_j p_j(s_j+p_j/2)\le C u(\beta u-f).                    \tag{3}
\]
Indeed, if $L$ is its weighted arc mass, the row allowances are
the internal loads minus $f$, so
$2c(1+c)L\le(1+c^2)(u^2-\sum p_j^2)-2fu$.
Now use $L\ge fu+\sum p_j s_j$ and the numerical choice of $\beta$.

Set $t_i=d_i-1$ and $\theta_i=t_i+w_i/2$. In $T\subseteq O_i$ of mass
$u$, each $j\in T$ has internal load at least
$u-t_i-b_i(T)+t_j$. Consequently
\[
       \sum_{j\in T}w_j\theta_j\le C u(b_i(T)+t_i-cu).              \tag{4}
\]
Each $j$ has some parent $i$ with $h_i>0$, since $g_j>0$.
For any such parent $d_j\le1-w_j+g_i$, so $d_j\le1+G$.
Since $zC(1+G)\le1$, (4) permits **any**
$v_i=w_i(c+zm_i)$ with $0\le m_i\le\theta_i$ in (2).
See [AdaptiveFrame](DirectCH/AdaptiveFrame.lean) and
[AdaptivePrice](DirectCH/AdaptivePrice.lean).

Put $\ell_i=w(I_i)-c g_i$. For $m_i\le c$ expand the quadratic price
in (2) and bound one factor of the quadratic increment by $c$.
[AdaptiveGain](DirectCH/AdaptiveGain.lean) obtains
\[
 2W+2z\sum_i w_i m_i(\ell_i-zc g_i/2)
     \le (1+c^2)G+2\beta D.                                       \tag{5}
\]
Already $m_i=0$, together with $2D+G\le W^2$ and the cubic theorem
$\beta W\ge1$, forces $W\ge3.6716$.

## Using the reverse graph

Every $i$ with $h_i>0$ has $g_i\ge c$ by applying the cubic bound to
$O_i$. Put $a_j=\max(c,\theta_j)$ and
$\delta_j=\beta g_j+H_j-a_j$. A positive-$h$ parent $i$ of $j$ has
$g_i\ge a_j$. Its own incoming $h$-mass outside $I_j$ is at most
$H_j$. The reverse cubic theorem on the positive-$h$ parents gives
$\delta_j\ge0$. Applying (3) there, and also on the whole support of
$h$, gives
\[
 T_j:=\sum_{i\in I_j}h_i(g_i-\theta_j)
       \le C g_j\delta_j + g_j(a_j-\theta_j),\qquad
 B\le cG+C G(\beta G-c).
\]
See [AdaptiveParents](DirectCH/AdaptiveParents.lean).

For any $0\le y\le w$ and $\lambda=3/8$ there is a lower bound
\[
       \sum_j y_j T_j\ge\lambda\sum_j y_j g_j-\lambda^2G/2.         \tag{6}
\]
In fact at a positive-$h$ parent $i$,
$\sum_{j\in O_i}y_j(g_i-\theta_j)\ge y(O_i)^2/2$.
The quantity $g_i-\theta_j$ covers the price of the other children
missed by $j$ plus half its own price. Each distinct pair is missed
in at least one direction. Apply $b^2/2\ge\lambda b-\lambda^2/2$ and
sum with weights $h_i$. See [AdaptiveMoment](DirectCH/AdaptiveMoment.lean).

## Where the estimates meet

Use $u_i=\min(c,\theta_i)/c$. Choose $m_i=c u_i$ when $\ell_i\ge0$
and zero otherwise. Set
\[
 x_i=\beta g_i+H_i-\theta_i,\qquad
 M=W-1-c-c^2,\quad \eta=21/40,\quad q=\eta\lambda-zc^2/2.
\]
Here $q$ is just a scalar coefficient.
[AdaptiveRow](DirectCH/AdaptiveRow.lean) and
[AdaptiveSum](DirectCH/AdaptiveSum.lean) prove the pointwise estimate
\[
 m_i(\ell_i-zc g_i/2)\ge
   c\ell_i-M x_i+q(g_i-x_i)+\eta u_i(T_i-\lambda g_i).
\]
The choice to skip negative $\ell_i$ matters when $g_i>3/2$.
In that range $\delta_i\le5/2-c g_i-c$. The gain from skipping
the increase pays for the negative part of $\ell_i$ in the bound
$(1+c)u_i g_i\le W-1-c+u_i\max(-\ell_i,0)$.

Now take $y_i=w_i u_i$ in (6). Writing $X=\sum w_i x_i$ gives
\[
 2W+2z\big[c(D-cG)-MX+q(G-X)-\eta\lambda^2G/2\big]
       \le(1+c^2)G+2\beta D.                                     \tag{7}
\]
But $X\le B+\beta G+W-D$, $B\le13/5$ and $cW\le B+\beta G$.
Substitute the upper bound on $X$ and then $2D\le W^2-G$. Using
$G\le5/2$ leaves a contradiction. The difference between the lower
and upper bounds is a cubic with all coefficients positive when
written in $W-3.6716$. [AdaptiveScalar](DirectCH/AdaptiveScalar.lean)
checks these signs and all eliminations over the reals.

## Verification

The [exact checker](check_adaptive_density.py) verifies the scalar
polynomial and the local estimates for explicit stationary weights.
A separate Colab exploration checked (4) on 63,736 successor subsets.
The [weighted count checker](check_linked_gaps.py) includes the
triangle control and the tight intervals. Multiplying the counted
exits by $1.001$ on the seven-vertex interval still leaves room in
(1). The uniform weights on the 27-vertex triangle control also
pass (1), while the three vertices of an actual triangle violate it.
None of the computations enter the Lean proof.
