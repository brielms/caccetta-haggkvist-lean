# Independent arc prices at cutoff three

[ArcChoice](DirectCH/ArcChoice.lean) connects the two directions of
one prime first shifted failure to the Hall argument in
[Q3ArcHeadClosure](DirectCH/Q3ArcHeadClosure.lean).
**The last weighted comparison is open.** All statements below use
the same graph in both directions. Recompute the weights and rates
after reversing the arcs.

Write $w=(I+3A-J)^{-1}\mathbf1$, $W=\sum w_i$ and
$D_j=w(I_j)-w(O_j)$. Here $I_j,O_j$ denote predecessors and
successors and $Z_j$ denotes the distinct nonneighbors of $j$.
On a completed first failure, $w_i>0$ and $w_i+3w(O_i)=W+1$.
The proof of `of_first` extends a proposed positive weight on a
proper induced subgraph by zero and applies the boundary condition.
This supplies `ShiftCore` without choosing a second minimal graph.
The reverse uses the transpose inverse on the same vertices.

## The comparison

Use the forward coverage rates $h_{ij}>2/3$ and put
$$
 q_{ki}=\max_{\ell:k\to\ell\to i} 1/h_{k\ell}.
$$
On $i\to j$ set $U_{ij}=\max(0,\max_{k\in Z_i\cap O_j}(1-q_{ki}))$
and $N_{ij}=\max(0,\max_{k\in Z_i\cap O_j}(q_{ki}-1))$.
Empty maxima in these formulas contribute zero. For $t\ge0$ define
$$
 C_j(t)=\sum_{i\to j}w_i
  \big((t-h_{ij})_+ U_{ij}+(h_{ij}-t)_+ N_{ij}\big)
     -t(2D_j+1).
$$

The Hall proof only used $\sum w_j\gamma_j=W$ at the last step.
Keeping the term $-\sum w_j\gamma_j$ coming from
$w(Z_j)-w(I_j)=-2D_j-1$ gives `pure_arc_bound`.
[ArcSavings](DirectCH/ArcSavings.lean) groups this bound by the
head of each arc. For **every** nonnegative price vector,
$$
       W\le \sum_j w_j C_j(\gamma_j).
$$
In particular it holds for the independent minima over
$K_j=\{0\}\cup\{h_{ij}:i\to j\}$. No search over a common multiplier
is needed. `literal_CH3_of_arc_choices` reduces literal CH(3) to
showing $\sum_jw_j\min_{t\in K_j}C_j(t)<W$ in either direction on
every such prime first failure. This finite test needs no assertion
that $K_j$ contains a minimizer over the entire half-line.

## Two choices

Let $m_j$ be the least incoming rate, or zero if there is none. Set
$$
 P_j=\sum_{i\to j}w_iN_{ij},\qquad B_j=\sum_{i\to j}w_i h_{ij}N_{ij}.
$$
On $[0,m_j]$ the cost is $B_j-t(2D_j+1+P_j)$.
Pick $m_j$ when the parenthesis is positive and zero otherwise.
[ArcCheapest](DirectCH/ArcCheapest.lean) proves that a first failure
must satisfy
$$
  W+\sum_j w_j m_j(2D_j+1+P_j)_+\ \le\ \sum_jw_j B_j.
$$
Thus it suffices to reverse this inequality strictly in either
orientation. The upper prices $U_{ij}$ have disappeared. An even
stronger sufficient condition, homogeneous in the weights, is
$$
  \sum_jw_j \big[B_j-m_j(2D_j+P_j)_+\big]\le0.
$$
The last condition is the numerical target below.

## Exact controls

Run `python check_arc_savings.py --attempts 2000` on Colab.
The [checker](check_arc_savings.py) uses rational arithmetic, including
the piecewise linear allocation of the normalized mass. It drops the
two unit margins, so the costs use $-2tD_j$ and the target is zero.
The controls have $w_i+3w(O_i)=c<W$. They are outside `ShiftCore`.

The first graph is specified by row masks in `NEAR`. Each subsequent
row substitutes the previous graph into one vertex of a directed
four-cycle. Scores are divided by $W(W-c)$ and rounded here.

| vertices | normalized minimum | zero or least | best in $K_j$ | $2/3$ if $D_j\ge0$, else zero |
|---:|---:|---:|---:|---:|
| 15 | -0.549894 | -0.788686 | -0.840928 | -0.036235 |
| 18 | -0.962253 | -0.902482 | -0.926043 | +0.337228 |
| 21 | -0.956686 | -0.930870 | -0.947624 | +0.539961 |

The normalized minimum can beat the finite test on a control when
a price can continue decreasing the cost past the last incoming rate.
The normalized theorem remains available.

Across ten seeded runs there were 550 eligible visits, including 456
with a positive reverse equalizer. The normalized, two-choice and
finite tests each had zero positive scores. The fixed rule had one.
The generator deduplicates within a seed. These are finite tests and
give no proof of the open comparison.

## Keeping the signed credit

For each arc put $p_{ij}=\max_{k\in Z_i\cap O_j}q_{ki}$, with
empty maximum zero. Define the two incoming sums
$$
 T_j=\sum_{i\to j}w_i p_{ij},\qquad
 Y_j=\sum_{i\to j}w_i h_{ij}(p_{ij}-1).
$$
The signed version uses $p_{ij}-1$ even when it is negative.
The following comparisons do not require a minimal counterexample.

* `peak_cap` gives $T_j\le w(Z_j)$ for any 3-free graph and
  positive weights. For each $i\to j\to k$ the reciprocal square
  inequality gives $q_{ki}\le g_{ji}$, where $g$ consists of the
  reverse coverage rates computed with the **same weights** $w$.
* `peak_compare` assumes also that all forward rates are positive
  on arcs. It proves, for every $t\ge0$,
  $$
  Y_j+t(w(I_j)-w(Z_j))\le
  \sum_{i\to j}w_i[(t-h_{ij})_+U_{ij}+(h_{ij}-t)_+N_{ij}].
  $$
  Indeed the bracket dominates $(t-h_{ij})(1-p_{ij})$.
  On the shifted equalizer this reads $Y_j\le C_j(t)$.
* `peak_floor` assumes positive rates and that every ordered gap
  can be reached in two steps. It gives
  $$
   \sum_i w_i(w(O_i)-w(Z_i))\le\sum_jw_jY_j .
  $$
  For a fixed row $i$ take $M$ large enough to keep the two functions
  in the next display nonnegative. Whenever $i\to j\to k$ and $k\in Z_i$,
  $$
    1/h_{ij}+M-p_{ij}\ \le\ q_{ik}+M-q_{ki}.
  $$
  Transfer this inequality from the heads with masses $w_j h_{ij}$
  to the gaps with masses $w_k$ by the coverage cuts. Both totals
  are $w(Z_i)$, so $M$ cancels. Multiply by $w_i$ and sum rows.
  The term $w_i w_k(q_{ik}-q_{ki})$ cancels with its reverse.

Thus on a first shifted failure one has the entire chain
$$
 W\le\sum_jw_jY_j\le\sum_jw_j C_j(\gamma_j)
 \quad\text{for every }\gamma\ge0.
$$
The old price comparison now follows from the signed one.
`literal_CH3_of_signed_peaks` asks for either
$\sum_jw_jY_j<W$ or some $w(I_j)+T_j\ge2w(O_j)$, in either
orientation. The local alternative contradicts `peak_cap` since
$w(I_j)+w(Z_j)=2w(O_j)-1$. It is useful when testing extensions
to controls. The universal claim remains open.

### When clipping loses the sign

Use a directed four-cycle of blocks of orders $20,22,21,1$.
Inside the first three take cyclic steps $\{1,2,3,5,11\}$,
$\{1,2,3,5,6,9\}$ and $\{1,2,5,6,12\}$ respectively. Put weight
one on the first 63 vertices and 22 on the last one. The checker
verifies a completed 3-free graph with $W=85$, $c=82$ and all
rates strictly above $2/3$. Every vertex in a given block has the
same $D_j$, respectively $0,-1,0,1$.

For the homogeneous comparison the clipped two-choice and finite
tests both have score $+2$. Normalized prices give $-128$, while
$\sum_j w_jY_j=-255=W(c-W)$. The reverse two-choice score is
negative. This refutes a one-direction extension of the homogeneous
finite test to all positive equalizers. It does not address prime
first failures. When comparing with the pointwise theorem, retain
the term $t(c-W)$ on the left of the homogeneous comparison.


### Testing the signed extension

With $\delta=c-W$, the cap reads $T_j+w(I_j)-2w(O_j)\le-\delta$.
Thus to extend the test to controls one can use the score
$$
 \sum_j w_j \left[Y_j-m_j(T_j+w(I_j)-2w(O_j))_+\right].
$$
A nonpositive score is sufficient. Either the subtracted credit is
positive somewhere, which satisfies the local alternative, or the sum
of the signed charges is nonpositive. The credit is zero on a first
failure. It amounts to choosing between zero and $m_j$ before dropping
the margin. The checker verifies this score never exceeds the clipped
two-choice score on each tested graph.

The signed sum alone was positive on five of the 550 visits. The first
had row masks `6, 12, 24, 336, 480, 67, 129, 259, 33`. The score with
the local alternative had no positive values. These are the same
visits as above. The local alternative can simply detect a negative
shifted margin on these graphs, so this evidence alone cannot establish
the comparison needed for CH(3).

### Why switching the two equalizers alone also falls short

This last test is on paper and in the checker. Let $b$ be the reverse
equalizer scaled to total $W$, so $b_i+3b(I_i)=c$. Define
$Y(D;u,v)$ by computing $h$ with endpoint costs $u$ and head demands
$v$, then summing $u_i v_j h_{ij}(p_{ij}-1)$ over the arcs. The same
Hall argument, multiplying row $i$ by $u_i$, gives
$Y(D;u,v)\ge u^\top Av-u^\top Eu$ for positive rates and full
coverage. Here $E$ indicates the ordered gaps. Adding the two
directions and substituting the equalizer equations gives
$$
 Y(D;b,w)+Y(D^\top;w,b)-\tfrac13\|b-w\|^2\ \ge\ 2W(c-W).
$$
Indeed $3b^\top Aw=Wc-b^\top w$, and
$3w^\top Ew=3W^2-2Wc-\|w\|^2$, with the analogous identity for $b$.

The table uses scores divided by $W(W-c)$, rounded here. Both graphs
are prime, with positive forward and reverse equalizers. The signs are
checked exactly by `paired_controls`.

| vertices | $Y(D;w,w)$ | paired sum after subtracting the allowance |
|---:|---:|---:|
| 9 | +0.023858 | -1.087177 |
| 18 | -0.115170 | +0.255053 |

The single sum has the same sign on the reverse of each graph, using
the reverse equalizer there. The paired sum passed all 456 visits with
positive reverse weights in the original sample. The 18-vertex graph
came from a separate search perturbing a 25-vertex substitution.
Neither global sign rule extends alone to all prime controls. The
signed two-choice test passes both examples in both directions.
