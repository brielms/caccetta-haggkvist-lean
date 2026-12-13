# What survives the two path selections

**CH(3) remains open.** The [original path inequality](PathPrune.md)
bounded two families independently after pruning. The new bound keeps
both restrictions on those families at arbitrary real vertex weights.
On one completed prime graph each restriction separately changes the
answer to the payment test. The weights in that example are not a
shifted equalizer.

## A joint comparison

Use a finite 3-free graph with arcs $A$, ordered distinct nonedges $E$
and prices $w\ge0$. Put $m(S)=\sum_{(i,j)\in S}w_i w_j$ and define
$$
 C(X)=\{(j,i)\in A:\exists k,\ (i,k)\in X,\ k\to j\},\qquad
 B(U)=\{(i,k)\in E:\exists j,\ (i,j)\in U,\ j\to k\}.
$$
The saving on a gap selection is $g(X)=m(X)-m(C(X))$. The
deficit on an arc selection is $f(U)=m(U)-m(B(U))$.

For **each** $X,Y\subseteq E$ with $X\cap Y^\top=\varnothing$,
[Copies.reserved](DirectCH/PathReserve.lean) gives two sets $U,W$
on the **original graph** satisfying
$$
 U\subseteq A\setminus C(X),\qquad W\subseteq A\setminus C(Y),
 \qquad B(U)\cap B(W)^\top=\varnothing
$$
and
$$
 \boxed{2(m(A)-m(E))+g(X)+g(Y)\le f(U)+f(W).}
$$
In particular $U,W$ cannot choose opposite arcs on a directed square.

[PathContest](DirectCH/PathContest.lean) calls the two gap selections
winning if $g(X)+g(Y)\ge f(U)+f(W)$ for **every** such reply.
At a first shifted failure, set $w=(I+3A-J)^{-1}\mathbf1$.
Then $m(A)-m(E)=\sum_i w_i>0$. Lean proves that every choice of
masks has a reply beating it by at least twice this total, in both
orientations. Thus winning in either orientation of each completed
first failure through the given order suffices for literal CH at
three. The missing step is to construct winning selections in general.

## Why projecting the arc sets works

[PathPrune.prune_linked](DirectCH/PathPrune.lean) retains the two
restrictions in the underlying finite pruning argument. For positive
integer prices, replace $i$ by $w_i$ independent copies. A selected
first arc from one copy reaches **every copy** of each available
gap endpoint. Thus opposite projected paths would already conflict
in the copy graph, even if their selected tails used different copies.
Also every charged base arc is charged at every pair of copies, since
a witness vertex has at least one copy.

Projecting all arcs at once need not preserve the numerical deficit.
Instead, [Copies.choose_rows](DirectCH/PathReply.lean) maximizes the
weighted deficit separately in each original row over subsets of the
projected arcs. Each copy of a tail does at most as well as that
maximum, since projection accounts for at least as many first heads
and all copies of each reached gap. Summing over copies proves the
claim, and both restrictions persist on subsets.

For real prices use $n_i=\lceil(k+1)w_i\rceil+1$ copies, then divide
pair costs by $(k+1)^2$. The extra one protects witnesses at zero
prices. If all replies lost the required comparison at the limit,
finiteness would make them all lose for sufficiently large $k$.

## A shared allowance and a flow interpretation

Choose $p_{ik}\ge0$ on ordered gaps and row allowances $b_i,d_i$.
For every subset $S$ of the uncharged successors at $i$ on the
first side require
$$
 w_i(w(S)-w(Z_i(S)))\le w_i b_i+\sum_{k\in Z_i(S)}p_{ik},
 \qquad Z_i(S)=O(S)\cap E_i .
$$
Use $d_i,p_{ki}$ on the second side with its own exclusions.
[PathBank.reserve_bound](DirectCH/PathBank.lean) bounds the right
side of the boxed inequality by
$$
 \sum_i w_i(b_i+d_i)+\sum_{(i,k)\in E}p_{ik}.
$$
Each ordered price can be spent by only one side. Taking $p=0$ and
the same allowance on both sides recovers the earlier payment test.

For fixed masks one minimum cut computes the worst reply. Make a left
node for every permitted first arc on side one, a right node for every
permitted first arc on side two, and left and right copies of every
ordered gap. Give a pair node its mass as capacity. Connect the source
to left arc nodes and right arc nodes to the sink at their capacities.
Connect left gap nodes to the sink and the source to right gap nodes
at their capacities. Add the following links with capacity larger than
the sum of all finite capacities.

* Each left arc points to its reached left gaps.
* Each right gap points to every right arc that reaches it.
* Each left gap points to its reversed right gap.

Choose left arcs on the source side and right arcs on the sink side.
The links impose exactly the compatibility requirement. The cut cost
is the total mass of permitted arcs on the two sides minus the reply
deficit, after moving unforced gap nodes to their cheaper sides.
This description is a computational interpretation of the Lean inequalities.

## Exact control

[check_path_contest.py](check_path_contest.py) checks the strongly
connected completed prime graph with masks
$(2,508,536,560,608,704,896,772,1548,1,573)$ at weights
$(13,4,12,3,13,10,16,2,3,13,13)$. The maximum combined saving
is $3132-854=2278$. The checker verifies a flow of value 854 in the
[original saving network](PathPrune.md#why-keep-both-selections) and
exhibits two equal compatible selections attaining the upper bound.

| Test | Combined cost |
| --- | ---: |
| Old independent row deficits, minimized | 2536 |
| Exclude charged arcs only | 2272 |
| Share opposite gap allowances only, even allowing charged arcs | 2272 |

For the third line the unordered pairs and prices, used in both
orders, are $p_{1,9}=172$, $p_{3,6}=15$, $p_{4,8}=169$,
$p_{4,7}=104$ and $p_{6,10}=65$. The two private row costs on each side are
130 at vertex 5 and 481 at vertex 10. All row subsets are checked
by integer arithmetic. The two successful bounds are upper bounds,
with no claim that 2272 is the minimum combined cost.
