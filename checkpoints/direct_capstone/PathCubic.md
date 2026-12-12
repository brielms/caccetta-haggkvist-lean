# A cubic bound from two prices on a path

For every finite nonempty 3-free digraph and every nonnegative vector
$w$ of total weight $W$, some vertex $i$ satisfies
\[
                 w(O_i)\le \alpha (W-w_i)
\]
whenever $0\le\alpha<1$ and $2\alpha^3-7\alpha^2+8\alpha-2\ge0$.
Here $O_i$ is the set of successors of $i$. The unique root of the
cubic in $[0,1]$ is about $0.342701894$. The theorem can use the
root itself. The slightly larger rational $171351/500000$ works by
exact arithmetic.

[PathDegree](DirectCH/PathDegree.lean) proves that if $m=n-1$ and
the minimum outdegree of a 3-free digraph on $n>0$ vertices is at
least $r$, then
\[
             2r^3+8rm^2\le7r^2m+2m^3.
\]
The strict opposite inequality gives the literal cycle conclusion
in `literal_CH3_of_cubic`. In particular
$r>0.342702(n-1)$ suffices. There is no indegree assumption.
The range down to $n/3$ remains open.

## Pricing the two diagonals separately

Let $A$ be the set of arcs, $E$ the ordered pairs of distinct
nonneighbors and $B_i(T)=O(T)\cap E_i$ for $T\subseteq O_i$.
Write $M_{uv}(P)=\sum_{ij\in P} u_i v_j$ and $M_u=M_{uu}$.

Let $u,v$ be any nonnegative price vectors. Suppose
\[
              v(T)\le u(B_i(T))+b_i
            \qquad(i\in V,\ T\subseteq O_i).
\]
Then
\[
 \boxed{2M_{uv}(A)\le M_u(E)+M_v(E)+2\sum_i u_i b_i.} \tag{1}
\]
This is `mixed_gaps` in [PathRatio](DirectCH/PathRatio.lean).

For the proof use two copies of the vertices. Give the first copy
prices $u$ and the second prices $v$. Both families start with
the pairs $i_0\to j_1$ over arcs $i\to j$, with the left family
transposed. Transitions follow the original arcs. A conflict has
the form
\[
                     i_0\to j_1\to k_0\to l_1\to i_0.
\]
Three-freeness makes both diagonals nonedges in the original graph.
The center $(k_0,i_0)$ has the first prices and the opposite corner
$(j_1,l_1)$ has the second prices. The two sets of diagonals can have
different costs.

[PathCorners](DirectCH/PathCorners.lean) applies the vendored
[ordered-pair pruning theorem](../shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Pruning.lean).
The lost roots cost at most the number of opposite corners plus the
number of uncovered centers. The surviving images on the center
mask are disjoint and avoid all uncovered centers. Thus one copy of
each mask pays the joint cost of deleted roots and surviving images.
The row hypothesis bounds the surviving roots in terms of their
images. [PathCost](DirectCH/PathCost.lean) takes independent copies
for integer prices. [PathWeighted](DirectCH/PathWeighted.lean) passes
to real prices and [PathTags](DirectCH/PathTags.lean) assigns the two
prices on the two copies.

## Induction with a reduced intermediate price

Put $h_i=w(O_i)-\alpha(W-w_i)$. Assume all $h_i$ are positive.
For nonempty $T\subseteq O_i$, induction on the number of vertices
gives $j\in T$ with $w(O_j\cap T)\le\alpha(w(T)-w_j)$. Thus
\[
 \alpha(W-w(T))<w(O_j\setminus T)
      \le w(O_i)-w(T)+w(B_i(T)).
\]
The second inequality uses the absence of triangles and digons.
Rearranging shows
\[
      (1-\alpha)w(T)\le w(B_i(T))+h_i.
\]
The empty set also passes since $h_i>0$.
[PathLocal](DirectCH/PathLocal.lean) proves this estimate.

Take $u=w$, $v=t w$ with $t=1-\alpha$, and $b=h$ in (1).
Set $P=\sum_i w_i(W-w_i)$ and $H=\sum_i w_i h_i$. Counting both
ends of every arc gives
\[
 M_w(A)=\alpha P+H,\qquad M_w(E)=(1-2\alpha)P-2H.
\]
Substitution in (1) yields
\[
 (2\alpha^3-7\alpha^2+8\alpha-2) P+2(t+t^2) H\le0 .
\]
Now $P\ge0$, $t>0$ and $H>0$, a contradiction.
[PathCubic](DirectCH/PathCubic.lean) contains the full induction.

## The remaining loss

For $v=t w$, the more general inequality (1) can be written
\[
 2t(3M_w(A)-P)\le (1-t)^2 M_w(E)+2\sum_i w_i b_i.
\]
At $\alpha=1/3$ the induction gives $t=2/3$. Even with zero row
margins the first term on the right allows $M_w(E)/9$ of slack.
Eliminating this loss would require extra information. In particular,
setting $t=1$ requires paying the deficits at the original price.

As a check of (1), four choices of prices on each of the 1,176
seeded examples from [ChildSlack](ChildSlack.md) gave no violation
on Colab. The equal-price test was tight on the tight circulants.
Multiplying the arc mass of the seven-vertex tight circulant by
1.001 breaks that equality in the wrong direction. On the
27-vertex triangle control the local bound fails at the rational
threshold. None of the numerical checks enter the proof.
