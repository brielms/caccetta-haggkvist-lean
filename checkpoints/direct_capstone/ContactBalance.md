# Forced balance by simultaneous arc deletion

[ContactBalance](DirectCH/ContactBalance.lean) proves that the two
probabilities in [a least prime exception](Contact.md) coincide.
Writing the common probability as $w$, the three masses satisfy
\[
             w(O_i)=w(I_i)=w(Z_i)=\frac{1-w_i}{3}.
\]
Here $O_i,I_i,Z_i$ denote successors, parents and distinct
nonneighbors. The vertex weights need not be assumed equal.
The outgoing neighborhood $S=O_i$ itself satisfies
$w(O_j\cap S)\ge w(Z_j\cap S)$ for every $j\in S$, and the reversed
statement holds on $I_i$.

## Suppressing rows without losing the cut inequalities

Write $\partial_G X=O_G(X)\setminus X$. Start with $w>0$ and
$w(O_i)=w(Z_i)$ for a 3-free graph $D$. Let $G\subseteq D$ be formed
by deleting arcs, and let $A$ contain only vertices with unchanged
outgoing rows. Require a strict gain at every $i\notin A$,
\[
             w(O_G(i))>w(\partial_G O_G(i)).
\]
The right side is the actual second-neighbor mass after deletion.
In particular a newly missing parent need not be a second neighbor.

[SeymourCuts.restricted_support](DirectCH/SeymourCuts.lean) keeps all
original cut tests while requiring the resulting probability to vanish
off $A$. For a cut $X,L$ with $X\not\to L$ and
$w(X)>w(\partial_D X)$, add a vertex with successors $X$ and parents
$L\cap A$ to $G$. Use all tests simultaneously. With a large common
scale on the original prices, an auxiliary vertex cannot be a weighted
Seymour witness, and neither can an excluded row. The latter has no
arc to any auxiliary vertex, so the change in its second neighborhood
costs at most the total auxiliary price. For a row in $A$, any new
two-step contact with an old vertex has its cost bounded by the
original missing-neighbor price.

Minimax on the allowed rows gives the **original** cut law and hence
a coupled probability on $D$. By [the lifting argument](Contact.md),
this probability has full support in a least prime exception.
Thus $A$ must be all vertices. Equivalently, if every changed row has
a strict gain, no row can have a strict gain, including a row with
unchanged first neighbors. See
[Primitive.no_improvement](DirectCH/ContactDeletion.lean).

## A deletion selected by a finite maximum

Fix a root $l$, put $S=O_l$, $Z=Z_l$, and for $H\subseteq Z$ define
\[
       M(H)=\partial_D H\setminus S,\qquad
       g(H)=w(H)-w(M(H)).
\]
Among maximizers choose $H$ with largest cardinality. Delete all arcs
from $S$ to $Z\setminus H$. If $H\ne Z$, the root has a strict gain.

For each changed row $i$ let $T$ be its removed successors and
$B=\partial_G O_G(i)$. Then $T$ is nonempty and contained in
$Z\setminus H$. [SeymourMaxCut](DirectCH/SeymourMaxCut.lean) proves
the two inclusions
\[
\begin{aligned}
 B\cup M(H\cup T)&\subseteq Z_i\cup M(H),\\
 B\cap M(H\cup T)&\subseteq Z_i\cap M(H).
\end{aligned}
\]
Adding the mass bounds and using $g(H\cup T)<g(H)$ gives
$w(B)<w(Z_i)-w(T)=w(O_G(i))$. The preceding contradiction forces
$H=Z$.

Every arc into $l$ belongs to a directed square. Consequently
$M(Z)=I_l$ and
\[
          w(O_l)-w(I_l)=g(Z)\ge g(\varnothing)=0 .
\]
Summing with coefficients $w_l$ gives zero, since each arc contributes
its endpoint product once on each side. All inequalities are equalities.
Reversing the argument handles the other probability $p$. Both now
solve $(I+3A)x=\mathbf 1$ for the adjacency matrix $A$. Its integer
determinant is one modulo three, so $p=w$.

## Inside the outgoing neighborhood

For $i\in S$ take $U_i=O_i\cap Z$. Triangle-freeness gives
$O_i\setminus S=U_i$ and $M(U_i)\subseteq Z_i\setminus S$.
[SeymourLocal](DirectCH/SeymourLocal.lean) proves
\[
       w(Z_i\cap S)-w(O_i\cap S)\le g(U_i)\le 0 .
\]
At an internal equality both inequalities are tight and
$M(U_i)=Z_i\setminus S$ exactly.

## A cycle of local sinks suffices

[ContactSinks](DirectCH/ContactSinks.lean) needs only a nonempty set
on which each vertex $i$ can choose a successor $f(i)$ in that set
with no common successor of $i$ and $f(i)$. Then
$O_{f(i)}\subseteq Z_i$. On a periodic orbit equality of the masses
forces $O_{f(i)}=Z_i$ as sets.

If $i$ and $f^2(i)$ both point to $z$, the pattern repeats after each
even shift. The intervening $f(i)$ is nonadjacent to $z$. A path
$z\to y\to f(i)$ forces $f^3(i)\to y$ and then each successive odd
shift to hit $y$, contradicting $y\to f(i)$ when the orbit returns.
This is [ContactCycle](DirectCH/ContactCycle.lean).
It yields $Z_{f(i)}\subseteq I_i$ and again periodicity gives equality.

Counting one target in every three consecutive rows in
[ContactOrbit](DirectCH/ContactOrbit.lean) forces the length to be one
modulo three for a target on the orbit, and zero modulo three for an
outside target. Thus one orbit covers the graph. Taking the third
iterate in reverse order gives the tight interval labeling.
In particular there must be a minimum-outgoing-mass vertex whose
outgoing neighborhood has no sink at a least prime exception.

## A limit of the direct Hall approach

The stronger requirement $w(U)\le w(O(U)\cap Z_i)$ for every
$U\subseteq O_i$ fails on general 3-free graphs. A Colab search gave
the row masks $(6,576,450,5,11,25,672,816,562,40)$ with zero-based
vertices. For the following choices use $U=O_l\cap O_i$.

| $l$ | $i$ | $U$ | $O(U)\cap Z_i$ | multiplier |
|---|---|---|---|---|
| 2 | 1 | 6 | 5, 7 | 4 |
| 2 | 6 | 7 | 4, 8 | 8 |
| 3 | 0 | 2 | 6, 7, 8 | 28 |
| 5 | 4 | 0, 3 | 2 | 19 |
| 6 | 9 | 5 | 0, 4 | 4 |
| 7 | 8 | 4, 5, 9 | 0, 3 | 18 |

Add $w(O_i)\le w(Z_i)$ for $i=2,3,5,7$ with multipliers
$29,4,12,12$. Left minus right is exactly $\sum_i w_i$, contradicting
normalization. This is a computational control for the stronger
statement. It has no positive law with $w(O_i)=w(Z_i)$, so it leaves
the equality case open.

The remaining task in this route is to exclude the sink-free case
under the full hypotheses. The application to CH still assumes
$n\le 3r$ and $\delta^-\ge r-1$.
