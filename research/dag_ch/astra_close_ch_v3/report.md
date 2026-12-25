# CH round 3 · Long common prefixes and a weighted Eulerian bound

## [PROVED] Results and notation

For a digraph with adjacency matrix \(A\), let
\(\beta(A)=\max_w\min_{i:w_i>0}(Aw)_i\), over probability vectors.
A **strict test** at \(b\) means a law whose supported rows all exceed \(b\).
One can maximize on each closed face with all its row constraints and then
discard zero coordinates, so the maximum exists. A graph is \(q\)-free if
it has no positive closed walk of length at most \(q\). This is equivalent
to forbidding cycles that short, by taking a shortest closed subwalk.
All graphs and sets of states are finite. Status tags apply through the
next tagged heading or paragraph.

* **Goal 15, Eulerian conclusion.** On any \(4\)-free graph and probability
  vector with \(Aw=A^\top w\),
  \[
    4w^\top Aw\ \le\ \frac{2(120+\sqrt{3935})}{325}
       (1-\|w\|_2^2).
  \]
  The factor is less than \(9/8\). For a doubly \(d\)-regular graph on \(n>0\)
  vertices we also obtain \(d<5n/18\). Section 1 proves both inequalities.
* **Goal 16, arbitrary window length.** In every coloring of a graph with
  \(\beta>2/(2q+1)\) by the step-\(1,2\) circle on length-\(k\) walks,
  there must be a nonzero alternating rectangle whose two futures **begin
  with the same \(q-1\) edges**. The same holds after any deletion leaving
  such a test. Sections 2–3 prove this with integer intervals of unrestricted
  length. At \(k=2q\) the four remaining paths have only one unit of slack
  in total. Section 3 gives an explicit strongly connected realization.
* **Goal 16, depth as a function of input size.** Section 4 replaces
  \(2(N+3)q\) by an explicit \(O(q(1+\log^*N))\) sufficient depth.
  The dependence on \(N\) is sharp for general embeddings at fixed \(q\).
  Section 5 gives a self-contained coefficient criterion using the new depth.

**[CONJECTURE] Scope.** Full unrestricted CH, the sharp constant \(1\)
in Goal 15, and even the upper bound \(1/q\) at depth \(2q\) remain
unproved here. No claim about the fractional tournament polytope follows
from the binary marked-neighborhood argument below.

## 1. [PROVED] A bound below \(9/8\) for weighted Eulerian CH(4)

### 1.1 [PROVED] Two counts for marked neighborhoods

Let \(A\) be Eulerian and \(4\)-free, of order \(n>0\). Write
\(d_v=|O_A(v)|=|I_A(v)|,\ d=n^{-1}\sum d_v,\ D=\sum d_v^2,\ V=D-nd^2\).
Complete the arcs and endpoints of directed two-step paths to a tournament
\(T\). No diagonal or opposite requirements arise, since they would give
a closed walk of length at most four. Equivalently, mark \(A\) in \(T\)
with at most one mark per cyclic triple. Indeed two marks in such a triple
would violate the two-step rule, and that rule precludes cycles of lengths
three and four in \(A\). Put \(t_v=|O_T(v)|\).

In \(X_v=O_A(v)\) let \(M_v\) count unordered pairs nonadjacent in \(A\),
and \(M=\sum M_v\). Counting fully marked transitive triples at their source
or their sink shows that the reversed graph has the same \(M\), since
the counts of pairs before subtracting gaps are both \(\sum_v\binom{d_v}{2}\).

For a marked arc \(u\to x\), let \(h\) count \(u\to y\to x\) in \(T\),
and \(c\) count \(x\to y\to u\). Subtracting the two tournament outdegrees
after cancelling common successors gives \(c-h=1+t_x-t_u\).
The sum of \(h\) over marked arcs is at least \(\sum\binom{d_v}{2}+M\).
In fact the transitive triples with marked long side and marked first
short side number \(\sum\binom{d_v}{2}\), as do those with marked long
side and marked second short side. Their intersection has size
\(\sum\binom{d_v}{2}-M\). Summing \(c-h\) cancels the degrees by balance.
Each cyclic triple is counted at most once by the marked arcs. The number
of cyclic triples is \(\binom n3-\sum_v\binom{t_v}{2}\), since each
transitive triple has one source. Using \(\sum t_v=n(n-1)/2\) and
Cauchy–Schwarz gives
\[
                   D+nd+2M\ \le\ n(n^2-1)/12.                 \tag{1}
\]

We will use the following ordering fact, the \(m=4\) case of the
feedback arc bound in [Liang and Xu](https://arxiv.org/abs/1204.4516).
Here is a proof to specify exactly the version used. Any \(4\)-free
graph has a linear order with at most half its number of nonadjacent
pairs as backward arcs. Induct on the order. Singletons and the empty
graph are immediate. If the graph is not strongly connected, order the
strong components topologically and recurse inside them. A topological
order exists by repeatedly removing a source in the acyclic condensation.

In a nontrivial strong graph use all root-labelled cuts with the first
two open forward distance layers **last**, and all cuts with the first
two open backward layers **first**. Each cut has two nonempty sides.
In the forward cut at \(v\) a backward edge \(y\to z\) has directed
distances \(d(v,y)=2,d(v,z)=3\). Charge two crossing nonadjacent pairs
in the backward cuts. In the cut at \(y\), charge \(\{v,z\}\), with
\(v\) at incoming distance two and \(z\) an out-neighbor. In the cut
at \(z\), charge \(\{v,y\}\), with \(v\) at incoming distance three
and \(y\) at incoming distance one. Short closed walks exclude reverse
edges and put \(z\) outside the first cut's incoming ball. The stated
distances exclude forward edges in the two pairs. The charges are
injective because the root and the two roles recover the triple. Their
types are disjoint since an out-neighbor cannot be at incoming distance
three. Reverse all arrows to charge the backward cuts' costs to the
forward cuts. Thus some cut costs at most half its crossing gaps. Recurse
on its two sides. The gaps within the sides and across them partition
all gaps, proving the assertion.

### 1.2 [PROVED] The same selected arcs counted at both ends

Choose the preceding order on each \(X_v\). Take its last \(p_v\)
positions, where \(0\le p_v\le d_v\) can be real. The vertex \(x\) with
\(i\) positions after it gets weight \(\alpha_{vx}=\max(0,\min(1,p_v-i))\).
For each mark \(v\to x\) put
\[
 s_{vx}=|X_v\cap O_A(x)|,\qquad l_{vx}=|X_v\cap I_A(x)|,\qquad
 g_{vx}=d_v-1-s_{vx}-l_{vx}.
\]
Write \(w_x=\sum_{v\to x}\alpha_{vx}\), \(P=\sum p_v=\sum w_x\),
\(E=\sum_x d_x(p_x-w_x)\), and \(S,G,L\) for the sums of \(s,g,l\)
weighted by \(\alpha\). Here \(w_x\) is a count of selected incidences,
between \(0\) and \(d_x\). It is unrelated to the probability vector
in the weighted theorem.

The following bounds hold in each orientation.
\[
 \begin{aligned}
  \sum_v p_v(2d_v-t_v)-E&\le S\le \tfrac12\sum_v p_v^2+M/2,\\
  L&\le\sum_x\big[w_x(d_x-\tfrac12)-w_x^2/2\big].
 \end{aligned} \tag{2}
\]
Indeed \(X_v\cup O_A(x)\subseteq O_T(v)\) gives \(s_{vx}\ge d_v+d_x-t_v\).
In the chosen order a vertex has at most \(i\) forward successors and all
backward arcs together cost at most \(M_v/2\). For \(p_v=j+\delta\),
\(j=\lfloor p_v\rfloor\), the weighted sum of \(i\) is
\(j(j-1)/2+j\delta\le p_v^2/2\).
We also need the **combined** estimate
\[
                         S+G\le\tfrac12\sum p_v^2+3M/2.       \tag{3}
\]
To see it, count successors and gaps to later positions together against
\(i\). To earlier positions charge backward arcs at most \(M_v/2\) and
gaps at most \(M_v\), each once. This proves (3) without a bound on \(G\)
alone.

For the last bound in (2), \(l_{vx}\) is the outdegree of \(v\) inside
\(I_A(x)\). Among \(j\) vertices there are at most \(\binom j2\) internal
arcs, and at most \(j(d_x-j)\) arcs to the rest. Thus the largest \(j\)
such degrees sum to at most \(j(d_x-1/2)-j^2/2\). Maximizing a weighted
sum with weights in \([0,1]\) of total \(w_x\) fills the largest entries
first, by exchanging weight. Linear interpolation is bounded by this
concave quadratic, as required.

Average the first bound of (2) with its reversal using the same \(p_v\),
writing a bar for the average over the two choices of orientation and
orders. Since the two tournament degrees sum to \(n-1\), with \(m=n/2\)
we obtain
\[
             \sum_v[p_v(2d_v-m)-p_v^2/2]\le M/2+\overline E.   \tag{4}
\]
In each orientation \(S+G+L=\sum p_v(d_v-1)\). Substituting (3) and the
bound on \(L\) yields
\[
                E+\tfrac12\sum(w_v^2-p_v^2)\le(3M+P)/2.       \tag{5}
\]

### 1.3 [PROVED] Low-degree correction and the constant

Set \(h=11n/50,\ b=15/4,\ p_v=(d_v-h)_+,\ t'_v=(h-d_v)_+\), where
\(x_+=\max(x,0)\). Put \(u_v=w_v-p_v\). Since \(\sum u_v=0\) and
\(d_v-p_v=h-t'_v\), (5) reads
\[
              \sum_v (u_v^2/2+t'_v w_v)\le(3M+P)/2.
\]
Here \(t'_v p_v=0\). Completing squares in \(E=\sum_v(d-d_v)u_v\)
gives
\[
 E\le bV/2+(3M+P)/(2b)-\sum R_v,\qquad
 R_v=\frac{(u_v-b(d-d_v))^2}{2b}+\frac{t'_v w_v}{b}.          \tag{6}
\]
Assume \(d\ge7n/25\), since smaller densities already satisfy the result.
Then \(g=d-h\ge3n/50=m-2h\) and \(bg\ge h\). With
\(\phi_v(p)=p(2d_v-m)-p^2/2\), one has pointwise
\[
             \phi_v(p_v)+R_v\ \ge\ \phi_v(d_v-h).             \tag{7}
\]
This follows from nonnegativity when \(d_v\ge h\). Otherwise put
\(t=h-d_v>0\), so \(p_v=0\) and \(0\le w_v\le h-t\). Exactly
\[
 R_v=tg+(1-1/(2b))t^2+\frac{(w_v-b(g+t)+t)^2}{2b}.
\]
The expression being squared is at most \(-bt\). Thus
\(R_v\ge t(m-2h)+3t^2/2=\phi_v(-t)\).
Dropping the square remainder before removing the positive part would
be invalid, as the case \(d_v=0\) already shows.

Substitute (6)–(7) into (4) and use \(P\le nd\). This gives
\[
 \tfrac32D-(m+h)nd+n(mh-h^2/2)
      \le \tfrac9{10} M+\tfrac{15}8 V+\tfrac2{15}nd .
\]
Multiply by \(20/9\), use (1) to eliminate \(2M\), and write \(z=d/n\).
The resulting inequality is
\[
 n^3\left(\tfrac{13}3z^2-\tfrac85z+\tfrac{161}{1500}\right)
         + V/6+\tfrac{19}{27}nd+n/12\ \le\ 0 .                \tag{8}
\]
The polynomial is negative at \(7/25\) and equals \(41/384000>0\)
at \(9/32\). Its larger root is
\(\rho=(120+\sqrt{3935})/650\). Hence in all cases \(d/n<\rho<9/32\).

If all degrees equal \(d\), then \(E=0\). In (4) take \(p_v=(2d-m)_+\),
which is at most \(d\) since \(2d\le n-1\). This gives
\(M\ge n(2d-m)_+^2\). By (1),
\(d^2+d+2(2d-m)_+^2\le(n^2-1)/12\).
At \(d=5n/18\) the two quadratic terms alone sum to \(n^2/12\),
and they increase thereafter. This proves the regular bound.

### 1.4 [PROVED] Recovering the weighted diagonal

For rational positive Eulerian weights \(w_i=a_i/B\), replace vertex \(i\)
by \(a_i\) independent clones with complete joins for the old arcs.
This preserves \(4\)-freeness by projection and gives each clone equal
in- and outdegrees by \(Aw=A^\top w\). In particular
\(w^\top Aw<\rho\). For real weights, restrict to the positive support
and approximate within the affine equations by positive rational points.
Gaussian elimination over the rationals expresses the dependent
coordinates as rational affine functions of the free ones, proving this
approximation. Continuity gives \(w^\top Aw\le\rho\).

For the stronger statement, iterate substitution of the weighted graph
inside each vertex, with product weights. Each new row gets its old
external mass plus the old vertex's weight times its internal score.
This preserves balance, and a short closed walk would either be internal
or contract to a short closed walk in the outer graph. If \(a=w^\top Aw\)
and \(s=\sum w_i^2\), the density after \(r\) factors is
\(a(1+s+\cdots+s^{r-1})\le\rho\). For \(s<1\) take the geometric limit.
For \(s=1\) all mass is on one vertex and \(a=0\). Thus
\[
           4w^\top Aw\le4\rho(1-s),\qquad
           4w^\top Aw+s\le4\rho-(4\rho-1)s<9/8.               \tag{9}
\]
This improves the Eulerian consequence of the monograph's
\(2/\sqrt3\) estimate. The balancing construction for an arbitrary
binary marking adds a large background of arcs. An estimate with a
multiplicative loss need not survive subtraction of that background.
No such transfer is used here.

## 2. [PROVED] A winding test at arbitrary depth

Fix \(q\ge3,\ p=2q+1,\ b_0=2/p\). Let \(C\) be the directed circle
on \(\mathbb Z/p\) with steps \(1,2\). Vertices of \(L^k(F)\) are walks
of \(k\) edges, with adjacency by a shift along a walk of \(k+1\) edges.
A coloring is a homomorphism \(c:L^k(F)\to C\).
For a history \(h\) of length \(k\) ending at \(v\) and a future \(f\)
of length \(k\) starting there, let \(T(h,f)\) sum the \(k\) integer
color steps as the window slides through \(hf\). Define
\[
   \Delta(h,h';f,f')=T(h,f)+T(h',f')-T(h,f')-T(h',f).
\]
It is an integer multiple of \(p\), since \(T(h,f)\equiv c(f)-c(h)\).

**Theorem.** If all these differences vanish whenever \(f,f'\) share
their first \(\min(k,q-1)\) edges, then \(\beta(F)\le b_0\). The
conclusion also holds for \(F^\mathrm{op}\). There is no bound on
\(k\), nor a requirement that the history colors miss a point of the circle.

The next two subsections give the proof. Its main distinction from a
cyclic mask argument is that distinct states may have overlapping
integer intervals and may differ by many full turns. We only compare
actual lifts. A mass transfer must preserve the synchronization
hypothesis, which requires care when changing the underlying graph.

### 2.1 [PROVED] Intervals and maps that become constant

Write \(W([a,b])=[a-2,b-1]\). Intervals in this section have integer
endpoints, with no upper bound on their lengths. Consider graphs
equipped with the following data.

1. Each vertex \(v\) has a finite nonempty state set \(D_v\) and each
   state \(i\) an interval \(I_{vi}\).
2. An edge \(e:v\to w\) gives a map \(\sigma_e:D_v\to D_w\) and
   shifts \(a_e(i)\in p\mathbb Z\) satisfying
   \[
             I_{vi}+a_e(i)\subseteq W(I_{w,\sigma_e(i)}).       \tag{10}
   \]
3. Every walk of length \(l=q-1\) has constant composite state map.

These data imply \(q\)-freeness. On a positive closed walk of length
\(j\le q\), the state self-map has a constant power by item 3, hence a fixed
state (apply the self-map on either side of that power). Starting there,
(10) gives \(I+a\subseteq W^j(I)\) with \(a\) a multiple of \(p\).
Comparing endpoints forces \(-2j\le a\le-j\), impossible.

We prove the \(b_0\) bound for this whole class. Choose a graph of
smallest order passing a strict test, if one exists. We can restrict to
the positive support and then a terminal strongly connected component,
renormalizing its mass. All remaining vertices have positive in- and
outdegree. We may require every state to be hit by an incoming edge
from some state. Indeed, in the graph of states and their transitions
keep just states reachable by arbitrarily long walks of states. These
are nonempty over each vertex because there are arbitrarily long walks
ending there and the fibers are finite. They are preserved by every
transition. Each retained state has a retained predecessor by finiteness.

For an infinite future \(f\) from \(v\), lift its states by translating
each \(I_{vi}\) by the sum of shifts along the first \(l\) steps starting
at \(i\). Write \(H_v(f)\) for the smallest integer interval containing all
the resulting intervals. We may translate the entire family by any
common multiple of \(p\). Taking more steps than \(l\) has just this
effect, by item 3. Consequently we can pull a specified lifted family
back along an arbitrary prefix by adding the shifts along that prefix.
For an edge this puts each source interval in the window of its lifted
image, and a length-\(j\) prefix puts the pulled hull inside \(W^j\)
of the terminal hull.

**Containment exclusion.** For \(u\ne w\), no translated \(H_u(f)\)
can be contained in any one \(I_{wi}\). Otherwise redirect every
incoming edge of \(u\) to \(w\) and delete \(u\), moving its mass to
\(w\). A redirected edge has constant state map with value \(i\).
For each of its source states add to the old shift the lift translation
of its old target state at \(u\), including the common translation.
This proves (10) for the new edge. Any length-\(l\) walk using a new
edge has constant composite, and all others inherit the property.
In case of duplicate edges keep the old one. A loop cannot be created
by the preceding closed-walk argument. Every remaining row score is
preserved or increased, contrary to minimality. This proof takes
minimality over all graphs satisfying items 1–3, so it does not assume
that an arbitrary redirection preserves a particular window coloring.

**Opposite translations.** Suppose two futures at a vertex give different
lift translations modulo a common additive constant. Whenever prepending
an incoming edge retains this difference, prepend it to both futures.
The process stops in fewer than \(l\) steps since a common prefix of
length \(l\) makes the two lifts differ by only a constant. At the
stopping vertex \(v\), call the lift translations \(F_i,G_i\).
Normalize \(\min_i(F_i-G_i)=0\) and put
\(\max_i(F_i-G_i)=mp\), \(m\ge1\).
Every incoming edge has image in a single difference level, by the
pullback formula and the stopping rule. Choose \(P\to v\) at the
maximum level and \(Q\to v\) at the minimum, possible by the state
trimming above.

Let \(A_F,A_G\) be the two lifted hull minima at \(v\).
At step \(l\) of each future the images are single states. Choose
translated intervals \([s_F,e_F],[s_G,e_G]\) there compatible with the
specified lifts at \(v\). Lift \(P\) using the first future and \(Q\)
using the second. Denote their hull endpoints by \(P_\pm,Q_\pm\).
In (10), a source left endpoint is at least its target left endpoint
minus two, and its right endpoint is at most the target right endpoint
minus one. Thus
\[
 \begin{array}{lll}
 P_-\ge A_G+mp-2, & s_G\le A_G+2l, & e_G\ge Q_++1+l,\\
 Q_-\ge A_F-2,    & s_F\le A_F+2l, & e_F\ge P_++1+l .
 \end{array}                                                        \tag{11}
\]
In particular \(P_->s_G+(m-1)p\) and \(Q_->s_F-p\), since \(p-2-2l=1\).
The respective opposite terminal vertices are reached in precisely
\(l+1=q\) steps, so neither comparison is with the same vertex.
Containment exclusion now gives
\[
       P_+\ge e_G+(m-1)p+1,\qquad Q_+\ge e_F-p+1 .
\]
Adding and using (11) forces
\(0\ge 2(q+1)+(m-2)p\ge1\). This contradiction handles the
multi-turn case as well as \(m=1\).

Thus each vertex has just one lifted hull up to translation. Along every
edge \([a,b]\to[c,d]\) of these hulls we can choose lifts satisfying
\(c\le a+2,\ d\ge b+1\). This interval graph has no loop since a loop
would require \(1\le jp\le2\). If one interval fits inside another in
some lifts, transfer its mass to the container and drop it. Every
incoming edge persists and the container could not have pointed to
the deleted vertex. This also deals with coincident hulls. On the
resulting antichain any edge satisfies \(a<c\le a+2\), since otherwise
there would be containment. Mapping intervals to their left endpoints
modulo \(p\) is a homomorphism to \(C\). Homomorphisms preserve strict
tests under pushforward, because each old out-neighborhood maps into
the new one.

Finally, in a supported circle law with no supported sink, send each
occupied site to its farthest occupied successor within two steps.
On a cycle of that choice map of length \(r\) making \(h\) turns,
\(2r\ge ph\). The successive arcs, excluding their left and including
their right endpoints, cover every site \(h\) times and capture all
occupied successors of their starts. Their scores sum to \(h\), which
cannot exceed \(2r/p\). So a strict test is impossible. A supported
sink already proves the bound. This completes the proof for the
interval data.

### 2.2 [PROVED] From walk colors to the interval data

It suffices to consider positive in- and outdegrees, by the terminal
component reduction. For \(k=0\) the coloring already maps to the
circle. Otherwise use infinite futures and truncate to the first \(k\)
edges when evaluating \(T\). Fix an integer lift of each color. Define
\[
                   g_v^f(h)=\widehat c(f)-T(h,f).
\]
This is congruent to \(c(h)\). Two histories at \(v\) are equivalent if
\(g_v^f(h)-g_v^f(h')\) is independent of \(f\). It is an equivalence
relation by subtraction. Take these classes as states. Fix one reference
future at each vertex, and take the interval hull of the reference
values within each class. Changing the future translates a whole
class by a multiple of \(p\).

For \(e:v\to w\), write \(h_e\) for the one-edge shift of \(h\) and
\(\epsilon(h,e)\in\{1,2\}\) for its first color step. Counting \(k+1\)
shifts in two ways gives
\[
       g_w^f(h_e)=g_v^{ef}(h)+\epsilon(h,e)+B(e,f).
\]
Here \(B(e,f)=\widehat c(f)-\widehat c(ef)-\epsilon_{\rm last}\)
is a multiple of \(p\), with the last step from the \(k\)-prefix of
\(ef\) to that of \(f\). It is independent of \(h\). Subtraction shows
that equivalent histories shift to equivalent histories. Using the
reference future at \(w\) in this formula shows (10), since the change
from the reference at \(v\) to \(ef\) is constant on each source class.

After a common walk of length \(l=q-1\), the differences between any
two shifted histories are independent of the subsequent future. Indeed
iterate the formula and subtract. Only the original difference evaluated
on futures sharing that walk can depend on the continuation, and this
dependence vanishes by the assumed rectangle condition. This proves
item 3 of the interval hypotheses. The reverse conclusion follows from
the general equality \(\beta(A)=\beta(A^\top)\) proved in §3.2.

### 2.3 [PROVED] Consequences at the transition

When the two futures agree on \(r\le k\) edges, the first \(r\) shifts
cancel from the alternating sum. Thus
\[
                         |\Delta|\le 2(k-r).                     \tag{12}
\]
For \(k\le2q-1\), taking \(r=\min(k,q-1)\) makes (12) strictly less
than \(p\), recovering the previous depth range. For \(k=2q\), any
strict test at \(b_0\) forces a common prefix of exactly \(q-1\) edges
with \(|\Delta|=p\). Swap two histories if necessary to get \(\Delta=p\).
Of the four remaining strings of \(q+1\) steps each, compare the two
positive terms with all twos and the two negative terms with all ones.
The total count of exceptions is \(2(q+1)-p=1\). In particular three
strings are completely prescribed. This is a necessary condition for
**every** coloring of such a support.

## 3. [PROVED] How much of the graph must see the obstruction

### 3.1 [REFUTED / OBSTRUCTION] The one-exception pattern is realizable

Here is a family showing why the last unit in (12) matters. It also
tests whether the overlap of adjacent windows alone prohibits the
pattern. Put \(D_0=4q+2,\ k=2q\). Use one vertex at each phase
\(0,\ldots,q-1\), followed by two disjoint paths of vertices at phases
\(q,\ldots,D_0-1\), returning to phase zero. All edges increment phase
by one modulo \(D_0\). This graph is strong and \(q\)-free. Its supported
value is exactly \(1/D_0\). Indeed any positive strict test must visit
every phase by following supported successors. Each phase mass bounds
the score at the preceding phase, so the minimum is at most \(1/D_0\).
Uniform mass on one cycle attains this.

Take the phase-zero site as time zero. Call the preceding path \(i\)
and the next path \(j\), each in \(\{0,1\}\). Color windows by their
ending time. At \(q-1\) use \(iq\), and at \(2q\) use \(1+jq\), modulo
\(p\). Use these \(q+1\) intervening steps.
\[
\begin{array}{c|cc}
       & j=0 & j=1\\\hline
 i=0   & \text{all 2} & \text{all 1}\\
 i=1   & q\text{ ones, then 2} & \text{all 2}
\end{array}
\]
The sums have the required residues. At each strictly intermediate time
the window sees both path choices, and at the endpoints only the needed
one is used. From \(2q\) until the next \(q-1\) there are
\(g=D_0+q-1-2q=3q+1\) steps. Use \(x\) twos then \(g-x\) ones, with
\(x\in[0,p-1]\) congruent to \(jq-(1+jq)-g\) modulo \(p\).
This is possible since \(g\ge p-1\), and the window sees path \(j\)
throughout this interpolation. All rules are therefore functions of
the window and match at every junction. The alternating sum on the
four branches is \(p\), with the common prefix from phase zero to
phase \(q-1\). This refutes automatic vanishing at \(2q\), while giving
no violation of the mass bound.

### 3.2 [PROVED] Minimal supports and simultaneous weighted costs

We use a short linear argument to treat both orientations. In any
smallest induced support passing a strict test at \(b>0\), write
\(K=A-b\mathbf1\mathbf1^\top\). There is \(u>0\) with \(Ku>0\).
If \(Kv\ge0\) and \(v\) has a negative entry, increase \(t\) from zero
to the first vanishing entry of \(u+tv\). This vector is nonnegative,
has strictly positive image and is nonzero. Its support contradicts
minimality. Thus \(Kv\ge0\) implies \(v\ge0\). Testing both signs on
the kernel gives invertibility and then \(H=K^{-1}\ge0\).
With \(L=\mathbf1^\top H\mathbf1>0\), put
\[
 x=H\mathbf1/(1+bL),\quad y=H^\top\mathbf1/(1+bL),\qquad
 Ax=A^\top y=\mathbf1,\quad \sum x=\sum y=s=L/(1+bL)<1/b.       \tag{13}
\]
Both vectors are positive since the inverse has no zero row or column.
Also \(A\) is nonsingular, since \(Av=0\) would imply
\(v=-bH\mathbf1\sum v\), forcing \(\sum v=0\) and then \(v=0\).
Consequently neither the rows nor the columns are comparable by
inclusion, by positivity in (13) and nonsingularity. A proper terminal
component is impossible by restriction. Applying (13) to a smallest
strict support transfers a strict test to the reverse graph, and
reversing again proves equality of the two supported values.

Now take any support as in (13) at \(b=1/q\), and **any** window
coloring. Put \(\delta=1-b_0s>1/p\). Let \(B\) be any edge set
intersecting every nonzero rectangle with a common \(q-1\)-edge prefix,
anywhere in its four walks. In particular we can insist on hitting just
the shared segment. For both \(z=x\) and \(z=y\),
\[
 \sum_{(i,j)\in B} z_i z_j\ \ge\ \frac{\delta^2}{2(1-b_0)},\qquad
 z(S)\ge\frac{\delta}{1-b_0}                                    \tag{14}
\]
where \(S\) is any vertex set meeting all such rectangles. Both
statements use the same coloring. To prove them delete \(B\). The
surviving graph inherits the coloring and has supported value at most
\(b_0\) in both orientations by §2. In the orientation with row weights
\(z\) and original scores one, after deleting vertices of mass \(u\)
there is a remaining row with surviving internal score at most
\(b_0(s-u)\). Its original internal score is at least \(1-u\), so its
internal deleted-edge score is at least
\((\delta-(1-b_0)u)_+\). Delete this row successively and charge this
quantity times its mass. Each edge is charged at most once, and the
sum dominates the integral of the decreasing function from zero to
\(s\), giving (14) since \(s\ge1\). For a rectangle-hitting vertex
set delete it outright and use \(1-z(S)\le b_0(s-z(S))\) on the
remainder. The empty remainder also works since \(s\ge1\).

The improvement over a bound for all nonzero rectangles is the smaller
family that must be hit. At \(k=2q\) it suffices to hit just the
one-exception patterns of §2.3, even just on their common segments.

### 3.3 [PROVED] Compression from common prefixes, independent of window length

Say a coloring has **prefix length at most \(r\)** if all differences
vanish for futures sharing \(r\) edges, with the condition automatic
when \(r\ge k\). This property is monotone in \(r\). Suppose \(F\)
is strongly connected with positive degrees and directed diameter \(D\).
Then for every such coloring,
\[
                       L^{D+2r}(F)\ \longrightarrow\ C.         \tag{15}
\]
Indeed label each \(r\)-edge walk by the hull of the lifted history
values \(g^f\) at its initial vertex, using any continuation of that
walk. The hull is independent of the continuation up to common
translation by \(p\), since all pairwise differences are fixed.
The shift formula in §2.2 shows that adjacent labels satisfy the interval
edge rule (10) with a single interval at each walk. For \(k=0\) one
can use singleton colors at the initial site instead.

The **span** of \([a,b]\) is \(b-a\). Along an interval edge it can
decrease by at most one. The directed diameter of \(L^r(F)\) is at
most \(D+r\), by joining the first walk's end to the second's start
and appending the second walk. Thus the largest and smallest spans
differ by at most \(D+r\). Subtracting the minimum span from every
right endpoint preserves the rule. All spans are now in \([0,D+r]\).

For completeness, if a graph has such interval labels of maximum
span \(m>0\), label its line graph as follows. For each edge \(I\to J\)
choose compatible lifts and an interval \(J'\subseteq J\) of span
at most \(m-1\) with \(I\subseteq W(J')\). Only when \(J\) has
span \(m\) is trimming needed, and then \(I\) cannot use both ends
of the span-\(m+1\) window. Trim the unused end. Consecutive edge
labels still satisfy the rule since the first was trimmed inside the
original middle interval. Repeating \(D+r\) times, leaving singletons
unchanged if necessary, gives (15). This argument also shows that
\(L^r(F)\) admits an ordinary proper coloring with at most
\(p(D+r+1)\) colors, by its normalized intervals, since the interval
rule allows no loop.

### 3.4 [REFUTED / OBSTRUCTION] Winding cannot be removed by increasing the memory

For \(a\ge1\) let \(F_a=C_{qa+1}^{1,\ldots,a}\), the circle with all
positive steps up to \(a\). It is \(q\)-free, strong, and has directed
diameter \(q\). Its supported value is exactly \(a/(qa+1)\), attained
only on the full uniform law. In fact the farthest-successor proof
of §2.1 with bound \(a\) gives \(ar\ge(qa+1)h\) on the choice cycle.
Equality of the supported lower bound forces equality here. Coprimality
then gives \(r=qa+1\). Full support and summing the row scores give
constant scores, and subtraction of consecutive equations yields
\(w_{i+a}=w_i\), hence uniformity.

Write \(B_0(t)=t,\ B_{j+1}(t)=2^{B_j(t)}\). A proper \(t\)-coloring of
\(L(G)\) gives a proper \(2^t\)-coloring of \(G\) by sets of outgoing
edge colors. The color on \(u\to v\) occurs at \(u\) and cannot occur
on any edge out of \(v\). Since \(F_a\) contains a transitive clique
of order \(a+1\), §3.3 implies
\[
               a+1\ \le\ B_r\big(p(q+r+1)\big).                \tag{16}
\]
Thus for every fixed \(q,r\), taking \(a\) larger forces a nonzero
rectangle with the prescribed common prefix in **every** window
coloring, no matter how long the window. Such colorings exist by §4.
The example has bounded diameter and a unique optimum, and approaches
\(1/q\) from below. For example, \(a=3\) already gives
\(\beta=3/(3q+1)>2/(2q+1)\), so no all-depth proof can simply continue
the old exact constant. Equation (16) rules out any fixed prefix cutoff
as a universal recoloring principle even with unbounded auxiliary memory.

## 4. [PROVED] A shorter universal embedding

### 4.1 [PROVED] The host and an explicit depth

Write \(G_0=C,\ G_{k+1}=R(G_k)\). In \(R(G)\) take all pairs
\((T,U)\) maximal under enlargement subject to \(T\times U\subseteq E(G)\),
including empty sides when maximal. The edge to \((T',U')\) means
\(U\cap T'\ne\varnothing\). For any \(F\),
\[
                 F\to G_k\quad\Longleftrightarrow\quad L^k(F)\to C.
\]
For one step take incoming and outgoing edge colors at each vertex
and enlarge the resulting complete pair. Conversely choose an element
of the intersection on each edge. Consecutive choices are adjacent.
Iteration proves the equivalence. Any closed walk lifts to one of the
same length in each line graph, so every \(G_k\) is \(q\)-free.
A coloring at any depth extends to larger depths by using the initial
subwalk of the required length.

Let \(t(N)\) be the number of replacements
\(M\gets2\lceil\log_2 M\rceil\), starting at \(M=N\), until \(M\le6\).
For \(M\ge7\) this strictly decreases, as can be checked on each
dyadic interval. Define
\[
 \begin{aligned}
 R_*&=3(q+1)(t(N)+10)+2q+1,\\
 K(q,N)&=2\min\{(N+3)q,\ R_*\}.
 \end{aligned} \tag{17}
\]
Every \(q\)-free graph of order at most \(N\) maps to \(G_{K(q,N)}\).
Here \(t(N)=O(1+\log^* N)\), with iterated base-two logarithms to
reach at most one. Indeed two replacements at \(M\ge 2^{16}\) give
at most \(2\log_2(2(\log_2 M+1))+2\le\log_2 M\), by checking the
endpoint and derivatives. Below that threshold the remaining number
is bounded.

### 4.2 [PROVED] Local thinning on walks

A walk is a word whose labels at positive distances at most \(q\)
are distinct. For \(N\ge q+1\), any such finite word can be extended
to a bi-infinite word with this property by avoiding the preceding or
following \(q\) symbols. The extension need not be a graph walk. If
\(N\le q\), there is no walk of the required length and the conclusion
is vacuous on the line graph.

Initially select all sites of the bi-infinite word. At a stage with
successive selected distances in \([r,2r-1]\), starting at \(r=1\),
put \(R=\min(2r,q+1)\). Join consecutive selected sites when their
distance is less than \(R\), directing edges to the right. This graph
has at most one predecessor and one successor at a site. The original
labels give it a proper \(N\)-coloring.

In one round replace each color by the first bit position in which it
differs from its successor, paired with **its own** bit there. For no
successor use position one and its own bit. Two adjacent outputs
differ, since equal positions would compare different bits of the
two input colors. Numbering the old palette from zero gives at most
\(2\lceil\log_2 M\rceil\) colors. Repeat \(t(N)\) rounds using the
prescribed palette bounds. Next process the at most six colors in
order, keeping a site if it has no previously kept neighbor. Sites of
one color can be processed simultaneously. This constructs a maximal
independent set, at additional radius at most
\((t(N)+6)(R-1)\) relative to the old selection. Finding neighbors only
requires inspection to distance \(R-1\).

Kept sites are at least \(R\) apart because two nonconsecutive old
sites are at least \(2r\) apart. Every old site is within \(R-1\)
of a kept one, so kept sites extend in both directions. A kept gap
\(g\) has length at most \(2(R-1)+2r-1<4R\). Indeed all old sites
in the gap must be within \(R-1\) of one of its ends, and consecutive
old sites are at most \(2r-1\) apart. For \(g\ge2R\) insert its lower
integer midpoint. The two new distances are between \(R\) and
\(2R-1\). This costs at most \(4R\) additional radius, and restores
the invariant with \(r=R\).

Iterate to \(q+1\). The sum of all successive \(R\)'s is at most
\(3(q+1)\), by the doubling series followed by at most one truncated
step. Give each final mark color zero. In each gap \(g\in[q+1,p]\)
use \(p-g\) twos followed by \(2g-p\) ones, making one turn.
Finding the bracketing marks costs radius at most \(p\), so the total
radius is at most \(R_*\). The color of the middle site of a walk of
\(2R_*\) edges is independent of its extension. Extending the union of
two adjacent windows shows the two colors differ by an allowed step.

For the other option in (17), process the original \(N\) labels
greedily, keeping each position with no earlier mark within \(q\).
Equal labels cannot interfere. The total radius is at most \(Nq\)
for this scan and \(p\) for the same gap coloring, within \((N+3)q\).
This proves (17) in full.

### 4.3 [REFUTED / OBSTRUCTION] Fixed depth cannot embed all strong graphs

Here is a lower bound which also tracks the factor \(q\). For integer
\(a\ge2\), start with the step-\(1,\ldots,a-1\) circle of order
\(3(a-1)+1\). It is strong, has girth at least four by step sums,
and contains a transitive clique of order \(a\). Subdivide every arc
into \(r=\lceil q/2\rceil\) edges with distinct internal vertices.
This gives a strong \(q\)-free graph \(F\) of order
\[
             N=(3(a-1)+1)(1+(a-1)(r-1)).
\]
Every cycle must traverse whole subdivisions and \(4r>q\).
If \(L^k(F)\to C\), put \(m=\lceil k/r\rceil\). Color each length-\(m\)
walk of the starting graph by the initial \(k\)-window of its expansion.
Adjacent walks differ by \(r\) shifts in the common expanded walk,
so the advance is in \([r,2r]\). This works also for \(k=m=0\), by
expanding the joining arc. Since \(3r\le p\le5r\), both circular
distances are at least \(r\). Grouping consecutive residues into at
most five blocks of at most \(r\) points gives a proper five-coloring.
The outgoing-color-set argument of §3.4 yields
\(a\le B_m(5)\), hence
\[
                   k>r(\log^*a-\log^*5-1).
\]
At fixed \(q\), \(N\) grows quadratically in \(a\), so this matches
the order in \(N\) of (17). This lower bound is for universal embeddings,
without a near-extremal density hypothesis.

### 4.4 [PROVED] Two-sided estimates at the compressed depth

Let \(\beta_*(q)\) be the supremum of supported values over all finite
nonempty \(q\)-free graphs. For \(N\ge q+1\), \(a=\lfloor(N-1)/q\rfloor\)
and \(k=K(q,N)\), the following estimates hold simultaneously.
\[
 \frac1q-\frac{1}{q(qa+1)}
       \ \le\ \beta(G_k)\ \le\ \beta_*(q)\
       \le\ \beta(G_k)+\frac1N+\sqrt{\frac{\log(2N)}{2N}} .
\]
The left inequality embeds the circle from §3.4. The middle one is
\(q\)-freeness. To prove the last one, take a law with supported scores
at least \(b\), draw \(N\) independent labels, and use their empirical
law. Conditional on any one draw, its hits among the other \(N-1\)
draws are independent Bernoulli variables of mean at least \(b\).
For a Bernoulli variable \(X\), the function
\(\log\mathbb E e^{t(X-\mathbb EX)}\) and its derivative vanish at zero.
Its second derivative is the variance of a Bernoulli variable under
exponential reweighting, at most \(1/4\). Thus it is at most \(t^2/8\).
Multiplying these bounds and applying Markov's inequality at
\(t=-4u/(N-1)\) bounds the probability of a downward deviation by at
least \(u\) by \(\exp(-2u^2/(N-1))\). Taking
\(u=\sqrt{N\log(2N)/2}\) and a union bound gives a positive probability
that all empirical scores are at least \(b-1/N-u/N\). Here the loss of
the selected draw itself costs at most \(1/N\). Repeated labels simply
combine their masses. Embed the at most \(N\) labels by (17), then take
the supremum over \(b\). This is a rate for approaching the unknown
extremal value. Replacing that value by \(1/q\) would require CH.

## 5. [PROVED] A smaller family of word inequalities equivalent to CH

Here is a formulation that keeps the word length and the factor-two
margin of the supplied [Round 1 criterion](../astra_full_ch_sovereign/report.md)
and changes the required depth. It also discards matrices that cannot
support the long common-prefix obstruction. We retain the Capstone determinant sign and prove the needed sign lemma below.

For \(N\ge q+1\), set \(k=K(q,N)\), \(B=2N+1,\ t=1/B,\)
\(m=64B^3\lceil\log_2 B\rceil\). Take induced matrices \(A\) of
\(G_k\) of orders \(1\le h\le N\) with the following restrictions.

* They are strongly connected, satisfy \((-1)^{h+1}\det A>0\), and have pairwise
  incomparable distinct rows and pairwise incomparable distinct columns
  as sets of neighbors.
* The solutions of \(Ax=A^\top y=\mathbf1\) (two separate equations)
  are positive. Write \(s=\sum x_i=\sum y_i\), equal by pairing.
* For every coloring at depth \(k\), a nonzero rectangle with a common
  prefix of \(q-1\) edges exists. For every hitting set as in (14), the
  bounds (14) hold with \(\delta\) replaced by \(1/p\).

There are finitely many tests at each \(N\). With \(d_i=\sum_j A_{ij}\),
put
\[
 Z_m(A,t)=[z_1^m\cdots z_h^m]\prod_{i=1}^h
                    (d_i+t-\textstyle\sum_j A_{ij}z_j)^{-1}.
\]
**Equivalence.** Literal CH at \(q\) holds if and only if every matrix
above satisfies
\[
                        Z_m(A,t)(1+t)^{q(m+1)}\le1.             \tag{18}
\]
If CH fails at order \(n\), some such test exceeds \(2\) with
\(N=n(q+1)\). The row and column conditions imply the usual host
antichain conditions, since inclusion of first sets implies column
inclusion and inclusion of second sets implies row inclusion.

**Proof.** The literal statement says every nonempty \(q\)-free graph
has a vertex with \(qd^+<n\). A strict supported test at \(1/q\) would
yield a literal counterexample by approximating the positive weights
by rationals, preserving strict inequalities, and replacing each vertex
by an independent set proportional to its numerator with complete joins.
Conversely, in a literal counterexample replace each vertex by a directed
\((q+1)\)-cycle and each old edge by a complete join. Any short closed
walk using a join would project, after removing internal steps, to a
forbidden walk. The new graph has order \(N=n(q+1)\) and minimum
normalized outdegree at least \(1/q+1/N\).

The integral identity used in both directions is
\[
 Z_m=\int_{u_i\ge0} e^{-t\sum u_i}
           \prod_j e^{-v_j}v_j^m/m!\,du,\qquad v=A^\top u .    \tag{19}
\]
Indeed write each reciprocal as the integral of
\(e^{-(d_i+t)u_i}\exp(u_i\sum_j A_{ij}z_j)\) over \(u_i\ge0\).
At each fixed multidegree only finitely many terms contribute, and
\(\int_0^\infty e^{-a u}u^jdu=j!/a^{j+1}\) by parts for \(a>0\).
Collecting the letters gives (19).

If CH holds, (13)'s strict-test interpretation gives \(s\ge q\)
directly from \(Ax=\mathbf1\). Since no column is zero and the entries
are binary, each \(x_i\le1\). With \(x^\top v=\sum u_i\), changing
variables and enlarging the image cone to the positive orthant gives
\[
 |\det A| Z_m\le\prod_j(1+t x_j)^{-m-1}\le(1+t)^{-q(m+1)} .
\]
The second inequality uses concavity of \(\log(1+t x)\) on \([0,1]\);
the nonzero integer determinant has magnitude at least one.

If CH fails, embed the strictified graph by (17), push its uniform
law forward, and take a smallest induced support passing the strict
test at \(b=(1+1/(2N))/q\). All required properties follow from (13),
§2, (14) and the sign lemma in §5.1, since \(s<1/b=q(1-t)\). On the box
\(m y_i\le u_i\le m y_i+1/h\), every \(v_j\) lies in \([m,m+1]\).
For \(m\ge1\), \(\log m!\le\int_1^m\log x\,dx+\log m\) gives
\(e^{-v_j}v_j^m/m!\ge e^{-2}/m>1/(9m)\).
Here \(e<3\) follows by the exponential series. The box has volume
\(h^{-h}\). Substituting in (19) and using
\(\log(1+t)\ge t-t^2/2\) by differentiation gives
\[
 \log\!\left(Z_m(1+t)^{q(m+1)}\right)
         \ge mqt^2/2-h\log(9hm)-t.
\]
For \(l=\lceil\log_2 B\rceil\) the positive term is \(32qBl\).
Since \(h,l\le B\), \(9hm\le576B^5\), so
\(\log(9hm)\le(10+5l)\log 2\le15l\). The right side exceeds
\(\log 2\). This proves the equivalence and the margin.

### 5.1 [PROVED] Sign lemma for the restricted test

Here are details of the determinant step used in selecting the minimal
support. This is the signed-cone argument from the supplied first round,
included to make the criterion independent of any formal imports.
Let \(A,x,y,s\) be as in (13), minimal at \(b\), so \(1/s>b\).
For \(S\subseteq\{1,\ldots,h\}\) form \(M_S\) with column \(j\) equal
to \(A_{:j}\) on \(S\) and \(e_j\) otherwise. Consider the bounded
signed sum
\[
 f(z)=\sum_{\det M_S\ne0}(-1)^{|S|}\operatorname{sgn}(\det M_S)
                           [z\in M_S\mathbb R_{\ge0}^h].
\]
For \(r>0\), integrate against \(e^{-r^\top z}\) on the positive
orthant. Changing variables in each nonsingular term gives the sum of
\((-1)^{|S|}\det M_S/\prod_j(r^\top M_S)_j\). Adding singular terms
changes nothing since all columns are nonnegative and nonzero. By
multilinearity this sum is
\[
 \det\!\left(\operatorname{diag}(1/r)
               -A\operatorname{diag}(1/(A^\top r))\right)=0
\]
because \(r^\top\) annihilates the matrix. Differentiate \(j\) times
in each variable, set every rate equal to \(j\ge1\), and normalize.
Differentiation under the integral follows by domination by a polynomial
times an exponentially decreasing function near each positive rate.
Thus the expectation of \(f\) vanishes under independent coordinates
with densities proportional to \(z^j e^{-jz}\) on \(z\ge0\). Integration
by parts gives mean \((j+1)/j\) and variance \((j+1)/j^2\), so the
expectations tend to \(f(\mathbf1)\) if it is locally constant there,
by the second moment bound and boundedness.

Membership of \(\mathbf1\) in a cone for nonempty \(S\) gives a
nonnegative vector \(a\) supported in \(S\), with \(Aa\le\mathbf1\)
and equality on \(S\). Pairing with \(y\) gives \(\sum a_i\le s\).
Hence the normalized vector scores at least \(1/s>b\) on its support,
excluding all proper nonempty \(S\). The finitely many nonsingular
cones are closed by invertibility. The empty and full cones contain
\(\mathbf1\) in their interiors by \(\mathbf1>0\) and \(x>0\).
This gives local constancy and
\(0=f(\mathbf1)=1+(-1)^h\operatorname{sgn}(\det A)\), as needed.

**[CONJECTURE] Remaining gap.** The unproved assertion is (18) on
this restricted family. Equivalently, it suffices to exclude \(s<q\)
on the same family, since such an \(x/s\) would itself pass a strict
test. The proof gives no upper bound on \(N\) uniform in the possible
excess. The long-prefix obstruction has positive cost in both measures,
but we have no upper bound on that cost contradicting (14).

## 6. [NUMERICALLY TESTED] Exact finite verification and limits

Run from the repository root with

~~~bash
python3 -B -W error research/dag_ch/astra_close_ch_v3/verify_close_v3.py
~~~

The run printed **PASS**, exited with code 0 and emitted no warnings.
All checks use integers, bit sets or rational arithmetic. Seeded choices
select some test inputs and tournament completions. There are no
floating-point searches or numerical eigenvalue inferences.

| Test | Scope of the recorded run |
|---|---|
| Local orders | All 59,809 labelled oriented graphs of orders 1 through 5, including direct construction and cost checks on the 29,877 that were 4-free |
| Eulerian counts | 139 marked inputs, including circulants, cycle deletions and nonuniform substitutions, with 2,892 positive suffix incidences in both orientations combined |
| Clipping | 13,668 rational triples of mean, vertex degree and selected incoming count, including the boundary mean 7/25. The script also checks the failure of dropping the remainder at degree zero |
| Opposite lifts | 7,150 endpoint tests for cutoffs 3 through 54 with differences of 1, 2, 3, 7 and 97 turns and varying predecessor lengths |
| Transition | 24,128 window shifts in the two-path example, with repeated windows checked for consistent colors. Also 9,072 mixed differences in delayed circle colorings |
| Projection | 2,189 choice cycles on circle supports and 52,295 interval trimmings with maximum span up to 30 |
| Embedding | 2,016 thinning phases on periodic inputs for cutoffs 3 through 31, checking proper color reductions, spacing and interpolation |
| Words | Nine exact signed determinants and 27 base-circle coefficient bounds, with interleaving counts checked against cyclic matrix products for exponents 0, 1, 2 |

**The six-level calculation at cutoff three.** Starting with the seven
base sites, at each iteration the script takes all intersections of
out-neighborhoods, then the full set of left vertices seeing each
nonempty right set. It discards pairs with an empty side and uses this
reduced graph in the next iteration. Edges are counted from actual
witness intersections. The resulting active construction has the
following sizes.

| Depth | Vertices | Arcs |
|---:|---:|---:|
| 1 | 14 | 56 |
| 2 | 21 | 126 |
| 3 | 28 | 231 |
| 4 | 49 | 588 |
| 5 | 196 | 6,083 |
| 6 | 22,299 | 9,612,344 |

**[PROVED] Why this reduction suffices for supported values.** The
one-step adjunction of §4 works with both sides nonempty when the
input has positive in- and outdegrees, since the incoming and outgoing
color sets are then both nonempty. Every line iterate of such an input
also has positive in- and outdegrees. Thus a strong positive-degree
input maps to the reduced construction if and only if it maps to the
full one. Any positive strict test can be restricted to such an input
by taking a terminal strong component of its support. Pushforward then
gives the same strict-test thresholds in both constructions.

**[CONJECTURE] Scope of the count.** The table does not optimize over
supports or laws. In particular it proves neither equality with 2/7
nor the upper bound 1/3 at depth six. The proofs here are mathematical
arguments with separate finite checks. No formal replay is claimed.
