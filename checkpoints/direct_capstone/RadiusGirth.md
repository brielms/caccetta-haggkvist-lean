# A directed cycle within ten of the ceiling

Let $G$ be a loopless digraph on $n>0$ vertices with minimum outdegree
at least $r>0$. Then $G$ contains a directed cycle of length at most
\[
                         \left\lceil n/r\right\rceil+10 .
\]
[RadiusGirth](DirectCH/RadiusGirth.lean) proves this as
`girth_add_ten` using the literal definitions in
`LeanCH.BR.CH.Conjecture`. The additive term is uniform in both
parameters. Removing it remains open here.

The proof gives a weighted result. Suppose there is no closed directed
walk of positive length at most $q$, with $q\ge1$. Give each vertex a
positive price $w_i$, put $W=\sum_i w_i$ and assume that all vertices
have outgoing weight at least one. Then
\[
                 (q-10)W+\sum_i w_i^2<W^2.                     \tag{1}
\]
In particular $w_i=1/r$ gives $qr+1<n+10r$. Apply this with
$q=\lceil n/r\rceil+10$ to get the cycle statement.

## Two degree floors

For disjoint sets $H,L$, work in the induced graph on their nonempty
union. Let $A=w(H)$ and $B=w(L)$. Suppose the outgoing weight $d_i$
is at least one on $H$ and at least $\delta$ on $L$, where
$0<\delta\le1$. We prove
\[
             q\le cA+3B/\delta,\qquad c=\frac{157}{80}.          \tag{2}
\]
The point is the strict improvement $c<2$ for the high vertices.
The bound can still be used when $q$ is close to $2A$.

We use the reciprocal outdegree estimate of Aharoni, Berger, Chudnovsky,
Guo and Zerbib, [Theorem 2.2, pp. 4–5](https://arxiv.org/pdf/2110.11183#page=4).
[Reciprocal](DirectCH/Reciprocal.lean) proves the finite deletion
argument, then uses independent copies and approximation to obtain
\[
                  q+1\le 2\sum_i w_i/d_i .                       \tag{3}
\]
This gives $q+1\le 2A+2B/\delta$ and proves (2) when $q\le52$.
Also, in every nonempty subset $S$ there is a vertex with internal
outgoing weight at most $2w(S)/(q+1)$, by (3) or by taking a sink.

### Removing a set with a common destination

Induct on $q$. Suppose $q\ge53$. For $k=1$ or $2$, take a high vertex
$v$ and a set $R\subseteq H$ whose vertices can reach $v$ within $k$
steps. If $cw(R)\ge k+1$, delete $R$. Give each vertex losing an
exit all the original exits of $v$. Those exits lie outside $R$,
so the affected vertices retain outgoing weight at least one.

The new graph has no closed walk of positive length at most $q-k-1$.
In a proposed walk with shortcuts keep the original edges before
the first shortcut and after the last. Replace the middle by a walk
through $R$ and $v$ from the tail of the first shortcut to the head
of the last. It costs at most $k+2$ steps and replaces at least one.
This would give a forbidden walk in the old graph. Induction now
proves (2). See [RadiusShortcut](DirectCH/RadiusShortcut.lean) and
[RadiusRates](DirectCH/RadiusRates.lean). The radius-one operation
uses the redirection idea in the Chvátal–Szemerédi bound, described in
[Bang-Jensen and Gutin, Theorem 8.4.4](https://www.math.ucdavis.edu/~saito/data/digraphs/bang-jensen-gutin_digraph-book.pdf#page=350).

### When neither removal applies

Write $O_i$ for the successors of $i$. For $i\in H$ put
\[
 f_i=(1-w(O_i\cap H))_+,\quad
 g_i=\sum_{j\in O_i\cap H}w_j f_j,\quad
 b_i=w(B_2^+(i)\cap H)
\]
where $B_k^+(i)$ consists of vertices reachable in one through $k$
steps. Paths may use the original graph even if only the endpoints
are priced. Set $F=\sum_{i\in H}w_i f_i$. Counting the two radii by
their endpoints gives
\[
        \sum_{i\in H}w_i b_i\le 3A/c,\qquad
        \sum_{i\in H}w_i g_i\le 2F/c .                            \tag{4}
\]

Fix $i$ and put $T=O_i\cap H$. In each nonempty $S\subseteq T$
choose a vertex $j$ with internal outgoing weight at most $w(S)/27$.
All its high exits outside $S$ are counted by $b_i$ outside $S$.
Hence $f_j\ge 1-b_i+(26/27)w(S)$. Peel these vertices one at a time.
For any $0\le s\le w(T)$ this gives
\[
             g_i\ge s\left(1-b_i+\frac{26}{27}(w(T)-s/2)\right).
\]
Indeed take the first $s$ units of weight removed, taking only part
of the last vertex if needed. The average remaining weight just before
removal is at least $w(T)-s/2$. [RadiusPeel](DirectCH/RadiusPeel.lean)
proves this by finite induction. Taking $s=(1-f_i)/3$ and using
$1-f_i\le w(T)\le b_i$ gives
\[
                      \frac{146}{243}(1-f_i)\le b_i/3+g_i .
\]
Sum and use (4). [RadiusColumns](DirectCH/RadiusColumns.lean) gives
\[
         F\ \ge\ \frac{146/243-1/c}{146/243+2/c} A
           \ \ge\ \frac{9}{160} A .
\]

Now raise the prices on $L$ by a factor of $3/2$. Each high row
has new outgoing weight at least $1+f_i/2$. Its term in (3) before
doubling is at most $w_i(1-f_i/3)$ because $0\le f_i\le1$.
The low rows cost at most $3B/(2\delta)$ before doubling.
[RadiusPrice](DirectCH/RadiusPrice.lean) therefore gives
\[
          q+1\le 2A-\tfrac23 F+3B/\delta\le cA+3B/\delta .
\]
This completes the induction.

## Growth through half the cutoff

Fix a root in a graph with unit floor. Write $x_j=w(B_j^+)$ and
$\ell_j=x_j-x_{j-1}$, so $x_0=0$ and $\ell_1\ge1$.
Within $B_j^+$ all rows in $B_{j-1}^+$ retain their full exits.
The last layer loses at most $\ell_{j+1}$. If $\ell_{j+1}<1$, apply
(2) and (3) with $A=x_{j-1}$, $B=\ell_j$ and
$\delta=1-\ell_{j+1}$. Whenever $x_{j-1}<q/2$,
\[
 1-\ell_{j+1}\le \ell_j\min\left\{
               \frac{2}{q-2x_{j-1}},\frac{3}{q-cx_{j-1}}\right\}.
\]
This also holds if $\ell_{j+1}\ge1$.

Sum through $j=k-1$ for $2k\le q+1$. If $x_{k-1}>q/2$ then
$x_k>k-5$ already. Otherwise charge each step $[x_{j-1},x_j]$
at the first increasing rate up to $12q/25$ and the second rate
thereafter. This bounds $k-x_k$ above by
\[
           \log 25+\frac{240}{157}\log(232/75)
          \le \frac{323}{100}+\frac{240}{157}\frac{57}{50}<5 .
\]
[RadiusLog](DirectCH/RadiusLog.lean) uses the inequality
$\log u-\log v\ge (u-v)/u$ and finite sums for the exponential.
[RadiusGrowth](DirectCH/RadiusGrowth.lean) proves $x_k>k-5$ at
**every** root, with a loss below five across all layers combined.

Take $a=\lfloor q/2\rfloor$, $b=q-a$. An ordered pair connected
within $a$ steps cannot be connected in reverse within $b$ steps.
Neither ball contains the root. Thus the sum over roots of the two
ball weights times the root weight is at most $W^2-\sum w_i^2$.
The two growth bounds give (1).

## Checks and limitations

The [rational checker](check_radius_girth.py) covers both degree floors,
the logarithm estimates, tight intervals and alternating blocks. On
the latter, the two-ball of a singleton has weight $2-1/12$ at unit
floor, so exact growth by one at every layer would be false. On a
directed cycle of order $12001$, artificially multiplying the claimed
floor by $1.001$ breaks (1). The altered prices fail its hypothesis.

An additional Colab run checked 1,660 weighted examples at cutoffs
three through seven, normalizing by the actual minimum outgoing
weight. The 27-vertex nine-outdegree control contains a directed
triangle and lies outside the three-free hypothesis. The additive
bound has slack on that control. No computation is a premise of
the Lean proof.
