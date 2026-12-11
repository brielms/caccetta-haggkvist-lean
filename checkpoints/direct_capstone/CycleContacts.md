# Contacts between shortest directed cycles

[Local count](DirectCH/CycleContacts.lean) · [Partition theorem](DirectCH/CyclePartition.lean)

Fix $q\ge3$, write $g=q+1$ and index two directed $g$-cycles $A,B$ by $\mathbb Z/g$. Put
$$
 L(i,j)=[A_i\to B_{j+1}],\qquad M(j,i)=[B_j\to A_{i+1}].
$$
Subscripts refer to the tails of the cycle edges. Write $[x]$ for the residue of $x$ in $\{0,\ldots,g-1\}$.

If $L(i,j)$ and $M(k,l)$ hold with $i\ne l$, then
$$
 [j-k]\le[i-l].
$$
When $j\ne k$, the two contacts together with the intervening cycle segments give a closed walk of length $[i-l]+[k-j]$. This must be at least $g$. For $j=k$ the inequality is automatic.

## Local conditions

The following three conditions suffice for the bound from $A$ to $B$.

1. If $L(i,j)$, then $M(j,k)$ for some $k\ne i$.
2. If $M(j,i)$, then $L(i,k)$ for some $k\ne j$.
3. If $L(i,j)$, then $M(k,i)$ for some $k$.

They follow if the incoming and outgoing neighborhoods of every pair of tails from opposite cycles are incomparable **within the union of the two cycles**. For example, if $L(i,j)$, then $A_i$ and $B_j$ both point to $B_{j+1}$. A successor of $B_j$ missed by $A_i$ must lie on $A$, by chordlessness. It cannot equal $A_{i+1}$. This gives the first condition. On two cycles covering a critical obstruction the required incomparability is automatic.

## At most one extra contact per direction

Call a row $i$ active if some $L(i,j)$ holds. For each active $i$, let $p$ be the preceding active row and put $d=[i-p]$. There are at least two active rows when there is any contact, by conditions 1 and 2. By condition 3 select $s$ with $M(s,p)$. The distance inequality confines row $i$ to $s,s+1,\ldots,s+d$. Call it full if all these positions occur.

The key lemma `Pattern.full_unique` shows that at most one row is full. Here is the argument in the normalized coordinates used in Lean.

* Consecutive contacts $L(i,j),L(i,j+1)$ force $M(j+1,i+1)$. Condition 1 gives a target other than $i$ and the distance inequality leaves only $i+1$.
* If two different rows are full, choose the order so that the second is at forward distance at least two. Rotate the two cycles so that the first row and the start of its interval both have index zero. Thus $L(0,0),L(0,1),M(1,1)$ hold. For each $i\ge2$ every target of row $i$ is in $[1,i]$ in ordinary integer order.
* Let the second full interval begin at $z$ with preceding row $h$. Its width gives $z+[i-h]\le i$, since it cannot wrap through zero. Hence $1\le z\le h$. Comparing $M(z,h)$ to the first two contacts of row zero forces $z=h=1$. The second row now forces $M(2,i+1)$, so $i=g-1$.
* The first interval cannot include 2, since that would force $M(2,1)$ in conflict with $L(g-1,1)$. Its predecessor must therefore be $g-1$. The three contacts $M(0,g-1), M(2,0), M(3,0)$ leave no target at all for row 1, in conflict with $M(1,1)$ and condition 2.

The intervals of cycle **positions** after each preceding active row through the next active row are disjoint. Their lengths sum to at most $g$. Each active row uses at most this length, except for the possible full row which uses one more. Therefore
$$
 \#\{A\to B\}\le g+1=q+2 .
$$

## Any number of cycles

Suppose all vertices are partitioned into $k$ directed $g$-cycles and the three local conditions hold for each ordered pair of distinct parts. The same bound holds on the diagonal since each cycle has exactly $g$ internal arcs. For minimum outdegree at least $r$ and $n=kg$ this gives
$$
 qnr\le q|E|\le k^2q(q+2)=n^2-k^2<n^2 .
$$
Hence $n>qr$. Taking $q=\lceil n/r\rceil$ proves the literal conjecture for this class. The theorem does not assume the cycles cover a bounded number of vertices. It does require the local conditions. With three or more cycles, a distinguishing neighbor supplied by a global antichain may lie on a third cycle.
