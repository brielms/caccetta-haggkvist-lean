# Equality and uniqueness at cutoff three

For a nonempty 3-free digraph write $O_i,I_i,Z_i$ for the three
sets of successors, parents, and distinct nonneighbors of $i$.
A **positive weak law** means a vector $w>0$ satisfying
$w(O_i)\ge w(Z_i)$ at every vertex. The prices do not have to sum
to one.

## The extremal order

[ContactRegular](DirectCH/ContactRegular.lean) proves the following
all-order statement. If $n\le 3r+1$, every outdegree is at least $r$
and there is a positive weak law, then all of the following hold.

* $n=3r+1$.
* Every outdegree and every indegree equals $r$.
* Every positive weak law is constant.
* The graph has an equal-size interval tree.

An equal-size interval tree is a singleton, or a recursive substitution
into $C_{3d+1}(1,\ldots,d)$ for some $d\ge1$. At each split the classes
have equal size. All joins prescribed by the interval are complete,
and there are no other arcs across the classes. The graphs within
different classes can differ.

In particular, at $n=3r+1$ the assumption that both minimum degrees
are at least $r$ is **equivalent** to this construction, with no price
hypothesis. The two lower bounds make constant prices a weak law.
Conversely, in a class of size $m$ the exterior outdegree and indegree
are both $dm$. Applying the same calculation inside the class makes
both degrees exactly $(n-1)/3$.

## Weighted form

For a positive test vector $z$, the following are equivalent on any
nonempty 3-free graph.

1. A positive weak law exists, and
   $z_i+3z(O_i)\ge\sum_j z_j$ at every vertex.
2. The graph has an interval tree with equal **$z$-mass** classes at
   every split.
3. Both $z_i+3z(O_i)$ and $z_i+3z(I_i)$ are at least the total
   $z$-mass at every vertex.

In each case both bounds in (3) are equalities. Every positive weak
law is proportional to $z$. These are `tree_iff`, `tree_iff_both` and
`rigidity` in [ContactExtremal](DirectCH/ContactExtremal.lean) and
[ContactRegular](DirectCH/ContactRegular.lean).

The proof pairs $z$ with the [weighted certificate](ContactClosure.md#independent-positive-prices-in-place-of-an-indegree-bound).
Equality of the two sums forces the certificate to have full support.
The [prime classification](DirectCH/ContactClosure.lean) gives an
interval tree for it. On this tree the shifted equations hold in both
directions. Invertibility of $I+3A$ identifies the normalized test
vector. [ContactReweight](DirectCH/ContactReweight.lean) shows that
any positive weak law respects the same hierarchy. A weighted Seymour
witness inside each cell compares the two exterior windows of that
cell. The resulting cyclic inequalities force the cell masses to agree,
then the weak law restricts to each cell.

## The two probability tests, including zero entries

Even without a shifted equalizer, a positive weak law gives a single
probability $p$ with
\[
             p_i+3p(O_i)\ge1\ge p_i+3p(I_i).
\]
Both inequalities are strict at zero coordinates of $p$, and both
are equalities at every positive coordinate. This follows from the
incoming certificate and $p(I_i)=p(Z_i)$ everywhere.

[ContactSaddle](DirectCH/ContactSaddle.lean) proves that this is the
**only** probability solving either entire system. For example, let
$z$ be a probability satisfying the outgoing inequalities. Pair with
$p$ and transpose. Equality of the sums forces $z$ to vanish off the
support of $p$ and the shifted equations to be exact on that support.
The restricted integer shift is invertible modulo three, proving
$z=p$. The incoming proof reverses the pairing.

The existence of a positive weak law is an assumption in the
one-sided theorem. The proofs do not establish it for an arbitrary
hypothetical failure of unrestricted CH.
