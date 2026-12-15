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
