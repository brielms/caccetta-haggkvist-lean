# Two bounds on the same deletion

**CH(3) is open.** The lower bound below holds at every vertex of
a first shifted failure. The upper bound comes from the smaller-order
theorem and a fractional cover on the deletion. Together they exclude
the cases in the first section. The general problem is to force
a sufficiently cheap cover, or to obtain the required price by
another argument.

## Direct comparison

Let $D$ be a first shifted failure, $H=I+3A_D-J$,
$P=H^{-1}$ and $w=P\mathbf1$. In these units $Hw=\mathbf1$.
Delete any vertex $k$ to obtain $G$. Put
$$
 X=O_D(k),\qquad L=I_D(k),\qquad
 r=w_k-P_{kk}=\sum_{j\ne k}P_{kj}>0 .
$$
No vertex in $X$ points to a vertex in $L$. Use $B=I+3A_G$
on the surviving labels.

Let $d\ge0$ be nonzero and give every old parent at least one
unit among its surviving successors. Write $M=\sum_j d_j$.
[ThirdBounds](DirectCH/ThirdBounds.lean) proves
$$
                       \boxed{1<r(M-1).}                         \tag{1}
$$
Thus a cover of cost at most $1+1/r$ at just one vertex suffices
to contradict a first failure. The proof works in either orientation.

* If two surviving targets suffice, $r>1$ by `two_targets`.
* If one $a\in L$ receives from all other members of $L$ and has a
  surviving successor $b$, then $r>3/2$ by `sink_floor`. This strengthens
  the earlier $w_k\ge3/2$ in
  [Q3DualCouplingCore](DirectCH/Q3DualCouplingCore.lean).

For the second example the cover is measured by $B$, so a vertex
can contribute to itself. Put $1/3$ on $a$ and $2/9$ on $b$.
Other parents send to $a$, and $a$ has load at least
$1/3+3(2/9)=1$. The load at $b$ strictly exceeds its requirement.

Here is the limitation of the first test. Suppose $|L|=m>1$ and
no surviving target receives from every old parent. Then
$m\le(m-1)M$ by summing the demands. If $r>m-1$, every such cover
automatically satisfies (1). A proof on that range needs more than
this particular cover test.

## Where the two bounds come from

Delete row and column $k$ from **the inverse** $P$ and call the
remaining matrix $R$. Put
$$
 z=R\mathbf1,\quad p=R^\top\mathbf1,\quad
 T=\sum z=\sum p,\quad s=\sum_{i\ne k}P_{ik}.
$$
[ThirdCenter](DirectCH/ThirdCenter.lean) proves
$$
 3z(X)=3p(L)=T,\qquad
 Bz=(T+1+r)\mathbf1-3r\mathbf1_L,\qquad
 B^\top p=(T+1+s)\mathbf1-3s\mathbf1_X .                      \tag{2}
$$
Indeed $w-P_{\cdot k}$ has shifted slack one except at $k$, where
it is zero. Its value at $k$ is $r$. Dropping this value removes
$3r$ from exactly the loads in $L$. The equality at $k$ gives
$3z(X)=T$. Apply the argument to the transpose for $p$.
All entries of $z,p$ are strictly positive. This puts both
[one-third tests](DegreeThird.md) at their boundary on the same child.

Order minimality supplies a probability $q$ on $G$ with
$B^\top q\le\mathbf1$. Write $e=\mathbf1-B^\top q\ge0$.
For **this same** $q$, [ThirdPressure](DirectCH/ThirdPressure.lean)
proves the following identity and bound, where $Bf\ge\mathbf1_L$.
$$
\begin{aligned}
  3r q(L)&=1+r+z^\top e,\\
  q(L)&\le\sum_j f_j-f^\top e.
\end{aligned}
$$
The first line uses (2). The second follows by pairing $Bf$ with $q$
and requires no information about the parent inverse.
They give
$$
  1+r+(z+3rf)^\top e\le 3r\sum_j f_j .
$$
Even signed $f$ can be used when $z+3rf\ge0$. For nonnegative $f$
with strict surplus in at least one row, the comparison
$1+r<3r\sum f$ is strict. If some slack is positive this follows
from $z>0$. If every slack vanishes then $q>0$ by the reduction of
$I+3A_G^\top$ modulo three in [RowBalance](DirectCH/RowBalance.lean),
so a strict surplus cannot disappear in the pairing. Taking $f=d/3$
gives (1), since any positive coordinate supplies a strict self term.

## A second expression for the exact gap

For a signed $q$ on $G$ of total one with $3q(L)\le1$, cap
$B^\top q$ by $a$ on $X$ and by $b$ elsewhere.
[ThirdClash](DirectCH/ThirdClash.lean) gives
$$
    T+1\le q^\top Bz\le (a+2b)T/3.
$$
Hence $a+2b\ge3+3/T$. The probability $p/T$ from (2)
attains equality. This is `cap_optimum`.

To use `literal_CH3_of_third_clash` one may find either a cover
contradicting (1) or caps with $a+2b\le3$ in either orientation.
The cap condition has a direct interpretation on the full graph.
Extend $q$ by the signed value $b-1$ at $k$. Its total becomes $b$.
The old columns in $X$ now cost at most $a+3(b-1)\le b$, the other
old columns at most $b$, and the restored column at most
$b-1+3q(L)\le b$. This explains why the algebra alone cannot supply
the desired upper bound.

[The exact Colab checks](check_third_clash.py) distinguish two limits.

* Deleting vertex 3 of the [ordered nine-vertex graph](DiagonalCuts.md)
  forces any single common cap to be at least $235/234$, even for
  signed $q$. Two caps work with $a=301/434$, $b=486/434$ and
  $a+2b=1273/434<3$.
* On $C_{27}(1,\ldots,9)$ the two positive vectors from the inverse
  still satisfy (2), with a strictly positive gap. That graph contains
  directed triangles, has an edge from $X$ to $L$, and its inverse has
  negative entries. It is a control for the algebra, outside the theorem's
  hypotheses.
