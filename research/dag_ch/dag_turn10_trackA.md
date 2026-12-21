# Turn 10 · Track A · Two-price cores, exact state prices and interval substitutions

**OPEN.** I do not prove CH(3) or full CH. I obtain an exact two-price reduction at every cutoff, a countermodel to its near-tight relaxation, failures of the state-price LP including on a saturated prime, a complete branching certificate for individual graphs, and two substitution theorems. The unrestricted variable-minimum and third-step questions remain open here.

## 1. PROVED · What price collapse actually implies

Use outgoing rows on a finite oriented graph without directed cycles of lengths at most $q$, $q\ge3$. Put $h=q-2$, $B=I+qA$, $K=B-\mathbf1\mathbf1^T$, $F=\mathbf1\mathbf1^T-I-A-A^T$. For equalizers write $p=B^{-1}\mathbf1$, $r=B^{-T}\mathbf1$ and $\Pi=\sum p=\sum r$. The determinant of $B$ is one modulo $q$, so these vectors always exist. Positivity is a separate hypothesis. Write $O_v,I_v,F_v$ for the successors, predecessors and distinct nonneighbors of $v$.

First assume outdegree $d$, $n=qd+1$, $p=\mathbf1/n$, $r>0$, $c_v=|I_v|-d$ and $|c_v|\le\epsilon d$. Then $\Pi=1$. For $0<a<1$ set $S=\{i:nr_i\ge a\}$, $L=V\setminus S$. We have $r(L)\le a|L|/n$ and
$$
 q r(I_v\cap S)=1-r_v-q r(I_v\cap L)
 \ge 1-r_v-(1+\epsilon)a(1-1/n).                              \tag{1}
$$
For $v\in L$ the stated raw lower bound $[1-(1+\epsilon)a]/q$ follows. For $v\in S$ it is the **closed** score $r_v+qr(I_v\cap S)$ that directly has the lower bound $1-(1+\epsilon)a$. One cannot simply omit $r_v$. To obtain the raw conclusion on all vertices in a conditional reduction, first ask for collapse at $a/2$. Use the bound $r(I_v\cap\{a/2\le nr<a\})\le a\xi$ from (15c) at $a/2$, taking $\xi<1/(4q)$ and maximum atom below $a/4$. The construction below has only two values, so no intermediate labels are necessary.

For $u\in S$ and $v\in I_u$ no arc from $O_u$ to $v$ is allowed, and $u$ cannot enter $v$. Thus the whole left side of (1) comes from $S\setminus(O_u\cup\{u\})$. More generally every predecessor in $S$ of $v$ avoids the ball reachable from $u$ in at most $q-2$ steps. Closing such a walk with the two arcs back to $u$ would violate girth. Section 3 gives a simultaneous matrix constraint on these exclusions.

For any two probability laws let $\mathcal O=\sum\min(p_i,r_i)$ and $\omega=\sum\sqrt{p_ir_i}$. Then
$$
 \mathcal O\le\omega\le\sqrt{\mathcal O(2-\mathcal O)}
$$
by Cauchy–Schwarz on the smaller and larger entries. On the uniform class, $|S|<\xi n$ implies $\mathcal O\le a+\xi$. Conversely $\mathcal O\ge a|S|/n$. These facts and [Turn 8, (15c)](dag_turn8_dagt.md) explain the sufficiency of any uniform positive overlap bound. We can now replace the concentration assertion by an exact distribution.

## 2. PROVED · Two price values suffice at every cutoff

**Theorem A.** Fix $q$. If CH fails, then for arbitrarily small positive tolerances on the relative indegree deviation, the heavy fraction and the light price, there are arbitrarily large strong, prime, $q$-free, $d$-outregular graphs of order $n=qd+1$ with the following simultaneous properties.

* There are just two normalized prices $nr_i=H$ on $S$ and $nr_i=\ell$ on $L$. With integers $K_0\equiv1\bmod q$ and $J_0>0$ as large as desired, put
$$
 f=\frac1{qK_0+1},\quad g=1-f,\quad \ell=\frac1{qJ_0+1},
 \quad b=g\ell,\quad H=\frac{1-b}{f}.
$$
Then $s=|S|=fn$, $l=|L|=gn$, $r(S)=1-b$, $\mathcal O=f+b$ and $\omega=\sqrt{f(1-b)}+\sqrt{gb}$. The maximum atom can be arbitrarily small.
* The heavy core is internally **inregular** of degree $u$ with $1+qu>s$. The light graph is internally **outregular** of degree $v$ with $1+qv>l$. Both strict excesses divided by their respective orders can be made arbitrarily small. The arcs from $L$ to $S$ are biregular. Every heavy vertex has the same strictly negative $c_i$.
* The whole graph admits simultaneous regular safe additions of positive linear degree for fixed parameters. All imbalances are divisible by $J_0(qK_0+1)$ and every light imbalance is nonzero.

Conversely either strict subgraph already gives a CH failure, reversing the heavy core. Thus this is a reduction to a special class. No smaller-order CH hypothesis on either subgraph is available after the enlargement.

### Proof by two directed blocks

A strict ordinary counterexample can be taken outregular of degree $D$ on $m$ vertices with $1+qD>m$ and $m\equiv1\bmod q$. Indeed discard extra exits to equalize the degrees. For initial order $m_0$ and degree $D_0$, substitute the same tight cyclic interval of order $w\equiv1\bmod q$ at each label. Its internal degree is $(w-1)/q$. The new closed degree is $(1+qD_0)w$, so even an initial excess of one becomes excess $w$. Projection preserves girth. Delete between zero and $q-1$ vertices to get order $1\bmod q$, keeping $w>q(q-1)$. Each row loses at most $q-1$ exits. Equalize again. Denote this adjacency by $A_0$. Strong connectivity of this seed is unnecessary.

Write $\mathcal R_q$ for the rationals with denominator coprime to $q$, also for composite $q$. Both $f,g$ belong to this ring, $f$ is a unit and $g/q=K_0/(qK_0+1)$ is a unit. Use $m$ heavy types with mass $f/m$ each and $qm$ light types with mass $g/(qm)$ each. The corresponding left masses are $(1-b)/m$ and $b/(qm)$. Denote the full vectors by $w,y$.

Let $A_1=A_0\otimes(\mathbf1_q\mathbf1_q^T)$, with the tensor interpreted as replacing every supported entry by the all-ones $q$ by $q$ block. Choose $a_H,a_L\in q\mathcal R_q\cap(0,1)$ so that
$$
 \alpha_H=\frac m{1-b}-qDa_H\in(0,1),\qquad
 \alpha_L=\frac{qm}{g}-q^2Da_L\in(0,1).
$$
For sufficiently small $f,\ell$ this is possible since integrality gives $qD\ge m$. The corresponding target row sums are strictly below $1+qD$ and $1+q^2D$ respectively. Each open interval meets the dense set $q\mathcal R_q$. No equality is taken at a limiting density.

Define
$$
 C_H=\alpha_H I+q a_H A_0^T,\qquad C_L=\alpha_L I+q a_L A_1,\qquad
 U=\frac{1-b}{m}C_H\mathbf1,\qquad V=\frac g{qm}C_L^T\mathbf1 .
$$
Both $U$ and $V$ have mean one, since $C_H$ has constant column sum $m/(1-b)$ and $C_L$ has constant row sum $qm/g$. For the block from heavy to light put
$$
 Z_{ij}=\frac{1-fU_i-bV_j}{qg(1-b)},\qquad
 C_0=\begin{pmatrix} C_H&q Z\\0&C_L\end{pmatrix}.
                                                                    \tag{2}
$$
All entries of $Z$ are strictly between zero and one for small $f,\ell$. Indeed the finite seed bounds $U,V$ uniformly for the indicated density ranges, and the displayed values approach $1/q$. Taking row and column averages in $Z$ gives exactly
$$
                 C_0 w=\mathbf1,\qquad C_0^T y=\mathbf1.          \tag{3}
$$
For example the heavy row is $fU_i/(1-b)+(1-b-fU_i)/(1-b)$. The light column is $bV_j/g+(1-f-bV_j)/g$. The other two equations are the prescribed internal sums.

**Arithmetic detail.** The numerator in (2) is $g(1-\ell)-f(U_i-1)-b(V_j-1)$. Here $U_i-1\in q^2\mathcal R_q$ since the row deviation uses $qa_H$, and $V_j-1\in qg\mathcal R_q$ since the incoming deviations of $A_1$ are multiples of $q$. Also $1-\ell\in q\mathcal R_q$ and $1-b$ is a unit. Since $g/q$ is a unit, $Z_{ij}\in\mathcal R_q$. This is why the light side uses $qm$ types. The off-diagonal support is $q$-free, by projection on each side and the one-way cut between them.

### External interval and integral realization

Take $N=qk+1$ exterior layers, each with a copy of (2) and masses $w/N,y/N$. Between consecutive layers at offsets $1,\ldots,k$ use constant density $\eta=1-1/(qM+1)$, with $M$ large. Within each layer multiply $C_0$ by $\lambda=N-(N-1)\eta>1$. For fixed $N$, take $M$ sufficiently large that all positive internal densities and diagonals remain strictly below one. They belong to $\mathcal R_q$. Equation (3) persists since $\lambda+(N-1)\eta=N$. The exterior makes the support strong and preserves girth.

For clarity, realize the data as in [Turn 2, Theorem D](dag_turn2.md). Take arbitrarily large $n\equiv1\bmod q$ clearing the type weights and making each type order $n_i=nw_i/N$ divisible by every density denominator. All divisors required are coprime to $q$. Realize density $a/b'$ by equal partitions into $b'$ classes, each class reaching $a$ successive classes. If $\alpha$ is the final diagonal on a type, give it the interval of width $(\alpha n_i-1)/q$. This is an integer by the row equation, positive for large $n$, and $q$ times this width is less than $n_i$. A short mixed cycle would project to a forbidden walk. The degree is $(n-1)/q$, and the left weight per copy is $y_i/(Nn_i)$. In particular the two desired prices are exact.

For primeness, a module inside one type is excluded by primeness of the interval. Indeed a consecutive arc entering a proper module puts it inside one successor window, and the furthest successor of its last member distinguishes that member from the first if there are two. A module meeting a type partially and another type at all contradicts the two crossing directions in the first strong interval, since the foreign type cannot have both directions with it. A proper union of whole types is distinguished by partial biregular incidence on some supporting pair across the cut. Increasing every internal width by $\min_i\lfloor(1-\alpha_i)n_i/q\rfloor$ gives a simultaneous regular safe extension of linear degree for fixed type data.

The normalized imbalance on type $i$ is
$$
             c_i/n=\frac{\lambda}{qN}\big[(C_0^Tw)_i-1\big].     \tag{4}
$$
Thus $N$ can first be made large enough for any prescribed degree tolerance, then $\lambda$ kept below two. On all heavy types the bracket is $f/(1-b)-1<0$. The internal closed degrees in the two induced graphs satisfy
$$
 \frac{1+qu}{s}=\frac{\lambda/(1-b)+(N-1)\eta}{N}>1,\qquad
 \frac{1+qv}{l}=\frac{\lambda/g+(N-1)\eta}{N}>1 .                \tag{5}
$$
The inherited light-to-heavy arcs occur only between layers and are biregular. The remaining arithmetic conclusions follow from (6) below. This proves Theorem A for every integer cutoff.

**PROVED · Relation to first variation.** For a light head $j$, $v=B^{-1}e_j-r_jp$ has sum zero. The scores at $p+\tau v$ are $1-\tau r_j$ with an extra $\tau$ at $j$. Every closed row can avoid $j$. Thus at every radius at least one, for small positive $\tau$, the exact functional is $\tau[1-(q-1)\ell]/n+\tau^2v_j$ by [Turn 8, (15a)](dag_turn8_dagt.md). The linear coefficient is strictly positive for the chosen small $\ell$. This single two-price family would therefore break all proposed radii simultaneously if CH failed.


## 3. PROVED · The exact two-scale cut and its short-cycle constraints

### A congruence and a signed count

Allow outregular order $n=T+\Delta$, $T=1+qd$, with positive left equalizer. The normalized law is $\nu=r/\Pi$ where $\Pi=n/T$. Suppose $n\nu$ has values $H,\ell$ on $S,L$ with $H>\ell$. For $k_i=|I_i\cap S|$, expanding $B^T(n\nu)=T\mathbf1$ and $1=\ell+(H-\ell)s/n$ gives
$$
 \boxed{\quad q k_i+[i\in S]-s
    =-\Delta s/n-\frac{q\ell}{H-\ell}c_i.\quad}                 \tag{6}
$$
In Theorem A the first term vanishes and $(H-\ell)/(q\ell)=J_0(qK_0+1)$. Thus the exact integer equation is
$$
 c_i=J_0(qK_0+1)\big(s-[i\in S]-q k_i\big).
$$
Since $s\equiv1\bmod q$, the bracket is $1\bmod q$ throughout $L$. There are no balanced light vertices. On $S$ the common negative imbalance is equivalent to strict reverse excess in (5). In particular the light and heavy conclusions concern exact integer counts, even at arbitrarily small relative imbalance.

There is another exact distinction from a limiting dominator. Put $A_S=A[S,S]$, $A_L=A[L,L]$, $C=A[S,L]$, $D=A[L,S]$. In Theorem A the density of $D$ is $\rho=(d-v)/s$. By (5), $\rho<1/q$. The incoming density on the other cross block at a light column $j$ is
$$
 \frac{k_j}{s}=\frac1q-\frac{c_j}{q s J_0(qK_0+1)} .
$$
Its mean is $\mu=(d-u)/l<1/q$ since the light imbalance has positive mean. Both cross densities approach $1/q$ when the exterior width increases and the internal parameters are fixed. The column deviations above are pointwise, whereas $\rho$ is exactly constant on each row and each column of $D$ after normalization by the opposite order.

### Simultaneous mixed moments and a singular-value obstruction

**PROVED.** Suppose $A_S$ has constant indegree $u>0$, $A_L$ has constant outdegree $v>0$, and $D$ is biregular with $0<\rho<1$, $0<\mu<1$. Set $P=A_S/u$, $Q=A_L/v$, and $J_{sl}=\mathbf1_s\mathbf1_l^T$. For all $a,b\ge0$ with $a+b\le q-2$,
$$
 \langle D^T,P^a C Q^b\rangle_F=0,\qquad
 \mathbf1_s^TP^a C Q^b\mathbf1_l=\mu sl .                         \tag{7}
$$
A summand in the first expression would close a walk with one arc of each cross orientation. The second follows from $\mathbf1^TP=\mathbf1^T$ and $Q\mathbf1=\mathbf1$. At three these are the direct cut, the excluded two-step route through the heavy core and the corresponding route through the light complement.

Write $H_j=I_j-\mathbf1_j\mathbf1_j^T/j$ for centering in dimension $j$. Let $Z$ be **any affine combination**, even with signed coefficients, of the matrices $P^a C Q^b$ in (7). With $D_0=D^T-\rho J_{sl}$, double centering gives
$$
 \langle D_0,H_s ZH_l\rangle_F=-\rho\mu sl,\qquad
 \boxed{\quad \|H_s ZH_l\|_F^2\ge\frac{\rho}{1-\rho}\mu^2 sl .\quad} \tag{8}
$$
Indeed $D_0$ has zero row and column sums and squared norm $\rho(1-\rho)sl$. This is a joint constraint on all the moments. Averaging them cannot make the doubly centered cross array small.

There must also be a macroscopic singular direction in the light-to-heavy incidence,
$$
 \boxed{\quad
 \frac{\|D_0\|_2}{\rho\sqrt{sl}}\ \ge\
 \sqrt{\frac{\mu}{1-\mu}\max\{u/s,v/l\}} .\quad}                \tag{9}
$$
Use (7) first with $PC$. Since $D_0H_l=D_0$, the pairing has absolute value at most $\|D_0\|_2\|P\|_F\|CH_l\|_F$ by matrix Cauchy–Schwarz. Here $\|P\|_F^2=s/u$, and $\|CH_l\|_F^2\le sl\mu(1-\mu)$ by the row mean square inequality and binary entries. With $CQ$ instead, center the left factor and use $\|Q\|_F^2=l/v$. This proves both estimates. Biregularity makes the numerator the largest singular value after the constant pair is removed. In (5) the right side is strictly larger than $\sqrt{\mu/[q(1-\mu)]}$. Thus any proof based on mixing across this cut must contend with a compulsory failure of uniform mixing.

**PROVED · Two independent transitive-boundary costs at three.** Apply [Turn 9, (23)](dag_turn9_datg.md) to the reversal of $S$ and to $L$. For their own transitive triples with unit weights, there are nonnegative fillings with nonnegative boundary, of masses at least
$$
 \frac{s}{2}(3u+1-s)(3u+2-s),\qquad
 \frac{l}{2}(3v+1-l)(3v+2-l).
$$
The bounds use the integer convex lower estimate in that theorem. Reversing all triangles and arcs of the first filling preserves the two positive legs and the negative shortcut, so both give actual circulations on the original graph with disjoint supports. In addition the full graph has the imbalance bound of (23). The last cost need not add to the two internal ones. No upper bound contradicting these simultaneous requirements is established here.

## 4. BARRIER / KILLED · Dropping exact tightness loses the overlap bound

There are actual strong prime $q$-free outregular graphs with positive equalizers, exactly two normalized prices, regular simultaneous safe additions, arbitrarily small relative imbalance, $n/(qd+1)>1$ arbitrarily close to one, and overlap arbitrarily close to zero. In particular the infimum is zero on this near-tight relaxation for every cutoff, even though each graph is finite. No graph below is an exact tight counterexample.

**PROVED · Integer construction.** Choose $t,M\ge2$, $k\ge1$ and put
$$
 N=qk+1,\quad s_0=2qt,\quad l_0=M s_0,\quad W=(M+1)s_0 .
$$
Make $N$ layers. Each has a heavy interval of order $s_0$ and width $t$, and a light interval of order $l_0$ and width $(M+1)t$. Partition the layer into $s_0$ packets consisting of one heavy label and $M$ light labels. From heavy label $i$ enter all light labels in packets $i,\ldots,i+t-1$ cyclically. There are no reverse internal cross arcs. Each layer has outdegree $(M+1)t$, and indegree deviations $-Mt$ on heavy labels and $t$ on light ones.

From each layer enter the next $k$ layers completely except pairs of equal packet index. Each such transition contributes $E=(M+1)(s_0-1)$ in each direction. Consequently
$$
 n=NW,\qquad d=kE+(M+1)t,\qquad
 \Delta=n-1-qd=q(M+1)(k+t)-1>0 .
$$
The inner interval widths are strictly less than their orders divided by $q$, the inner cross arcs are one-way and the exterior is a tight interval. Projection proves $q$-freeness even after restoring all equal-index exterior pairs, a regular safe addition of degree $k(M+1)$. Each individual heavy or light interval is strong and prime. Every supporting pair between these types has strictly partial biregular incidence. Their support is strong, so the module argument of §2 applies.

Put $R=1+q(M+1)t$. The prices on the two classes, normalized to mean one, are
$$
 H=\frac R{1+qt},\qquad \ell=\frac1{1+qt},\qquad
 \boxed{\ \mathcal O=\frac{1+M/(1+qt)}{M+1}.\ }                 \tag{10}
$$
Here the overlap is between the normalized laws. Each packet has total price $M+1$. The closed incoming score in price units is $(1+qt)H$ internally at a heavy label and $R\ell+qtH$ at a light one, both $R$. The exterior adds $qkE$ everywhere. Thus $B^T(n\nu)=T\mathbf1$ exactly. The unnormalized equalizer overlap is $(n/T)\mathcal O$, also arbitrarily small.

For $t=M=k=m$ we have $d=2q(m+1)m^2$, $\max|c|/d=1/[2q(m+1)]$, $\Delta/n<1/(qm)$ and $\mathcal O<(1+1/q)/m$. These bounds allow any prescribed tolerances at a finite $m$. Every label receives exactly $t+k(s_0-1)$ heavy predecessors. In particular the raw heavy incoming probability is $H[t+k(s_0-1)]/n$ everywhere, approaching $1/q$, while the heavy fraction is $1/(M+1)$. Yet for a heavy vertex the internal excess $1+q[t+k(s_0-1)]-Ns_0=1-qt-qk$ is negative. The order defect in (6) is decisive.

**OPEN.** The construction satisfies the mixed exclusions (7)–(9). It rules out a dimension-free overlap argument using only girth, near-regularity, primeness, two uniform price levels and arbitrarily small *relative* order slack. On the exact class the strict signs in (5) survive. I do not rule them out.


## 5. PROVED · Exact prices, their failure and a complete finite repair

For radius $k\ge1$ put $S_i^{(k)}=\{j:\operatorname{dist}(i,j)\le k\}$, $t=Bx$, $m_i=\min_{j\in S_i^{(k)}}t_j$ and
$$
 J_{q,k}(x)=x^T(t+h m)-(q-1)(\mathbf1^Tx)^2 .
$$
The one-step version is $J_q$. Here and below minima include the holding state. It suffices to test probability weights. A strict weighted CH obstruction has all scores greater than one, hence positive functional at every radius.

Use the states $(i,j)$ with $j\in S_i^{(k)}$ and the symmetric integer matrix from [Turn 8, §4](dag_turn8_dagt.md),
$$
 G_{(i,j),(a,b)}=B_{ia}+h B_{ja}+B_{ai}+hB_{bi}.
$$
For a state probability $y$ let $x,w$ be its tail and head marginals. Write $U=B^T(x+h w)$. Then $(Gy)_{ij}=t_i+h t_j+U_i$. The pricing objective and its dual are
$$
 V=\min_y\max_e(Gy)_e=\max_z\min_e(Gz)_e.                        \tag{11}
$$
Both domains here are the full state simplex. This is ordinary finite linear minimax. In contrast the first-order obstruction to the functional also requires complementarity.

### Exact anatomy of a winning price

**PROVED.** Write $T_i=\max_{j\in S_i^{(k)}}t_j$. The test at a proposed level $c$ is equivalent to two probability marginals $x,w$ admitting transport on allowed states and satisfying
$$
                B^T(x+h w)\le c\mathbf1-t-hT .                   \tag{12}
$$
Transport means $w(J)\le x(\{i:S_i^{(k)}\cap J\ne\varnothing\})$ for every head set $J$, by the finite flow theorem. Thus the price trades a nonconstant score against its incoming charge. For positive equalizers let $s_i=c-t_i-hT_i-U_i$. Pairing with $p$ gives the exact budget
$$
 c\Pi= (q-1)+p^T(t+hT)+p^Ts.                                    \tag{13}
$$
In particular $c=2(q-1)/\Pi$ with flat $t$ forces zero slack and $w=((q-1)r-p)/(h\Pi)$. This recovers the earlier equalizer price. Allowing variation in $x$ changes the score term and the individual column budgets together. At an optimum any maximizing dual probability $z$ uses only states with $s_i=0$ and $t_j=T_i$, since $z^TGy=c$. Its heads are maximizing for the **price's** scores. They need not minimize for its own scores.

The following are exact minima of (11) for the requested three-cutoff controls. The middle columns count positive marginals and labels attaining $\max t$ for one optimum. The last column counts negative entries of $2r-p$. The lab prints every nonzero price as integers over one denominator, and also reconstructs a dual matching the displayed value.

| Graph | $V$ | Tails | Heads | Top scores | Negative targets |
|---|---:|---:|---:|---:|---:|
| Mirror14 | $13890699/3580768$ | 12 | 8 | 9 | 4 |
| Best14 | $2001918687/524252842$ | 9 | 10 | 7 | 2 |
| Prime10 | $880794/226697$ | 9 | 6 | 7 | 3 |
| $\mathbb Z_{31}$ | $100/31$ | 31 | 31 | 31 | 0 |
| $\mathrm{base10}[1\gets S_5]$ | $212367/59246$ | 10 | 3 | 6 | 11 |
| $C_1(C_2(C))$ on 28 labels | $842395388689752/210626637361003$ | 23 | 12 | 18 | 11 |

All six have positive $p,r$. Five fail the equalizer price already on single coordinates. For the crown substitution the price uses just heads $11,13,17$ with masses $(22854,23969,12423)/59246$ in zero-based order. For the 28-label graph, $4-V=111160754260/210626637361003$ by subtraction. The score plateau there contains 18 labels even though the optimizer uses only 12 heads. These are concrete examples of (12)'s extra freedom. The prime example below shows its limit.

### BARRIER / KILLED · Prices can fail even at a saturated prime

The lower witness of [Turn 8, §4](dag_turn8_dagt.md) already proves $V>4$ on masks $(4,17,8,2,5)$. The exact value is $349/86$. For a stronger example take
$$
                  D_6=(2,8,11,16,33,7)
$$
in outgoing bit masks with bit zero the first vertex. It is strong, saturated, prime and 3-free. The lab checks girth, saturation and pair-generated modules. Strength also follows by following $0\to1\to3\to4\to5\to2\to0$. Its equalizers multiplied by 485 are respectively $(-142,209,8,92,131,260)$ and $(8,260,-142,131,92,209)$.

Use the following sparse state vectors, unlisted entries zero. Each triple gives tail, head and integer numerator.
$$
 \begin{aligned}
 94y:\ & (1,3,6),(2,1,8),(2,3,18),(3,4,24),\\
       & (4,0,17),(4,4,1),(5,0,1),(5,1,19),\\
 846z:\ & (0,1,190),(1,1,17),(1,3,200),(3,3,52),\\
       & (3,4,156),(4,5,211),(5,2,5),(5,5,15).
 \end{aligned}
$$
Multiplication gives $\max Gy=\min Gz=381/94>4$. Thus a universal state price fails even with strong primeness and saturation.

For a maximizing $z$ in (11), now take its own marginals $x,w$ and scores $t,m$. Put $a=z^T(Gz-V\mathbf1)$ and $b=h\sum z_{ij}(t_j-m_i)$. Then
$$
                    2J_{q,k}(x)=V-2(q-1)+a-2b .                 \tag{14}
$$
This follows by expanding $z^TGz$. Both $a$ and $b$ are nonnegative. At $D_6$ they are $75925/357858$ and $23855/178929$, giving $J_3=-115/178929$. On the five-label example they are $33/172$ and $1/8$, giving zero. Discarding complementarity can therefore reverse the test's conclusion.

### BARRIER / KILLED · An all-radius family

Replace a vertex of the directed $(q+1)$-cycle by an arc $a\to b$, with both endpoints inheriting the incident exterior arcs. At every radius $k\ge1$ this saturated $q$-free graph has $V>2(q-1)$. To see this, on the cycle remaining after deleting $a$, take a state law with half its probability uniform on holds and half uniform on cycle arcs. Its two marginals agree, with mass $1/(q+1)$ at each surviving label. For this law $t=1$ and $U=q-1$ on the cycle, while $t_a=2q/(q+1)$ and $U_a=q(q-1)/(q+1)$. Hence $Gz\ge2(q-1)$ everywhere with strict inequality on heads equal to $a$.

If a winning upper price existed, every state with positive $z$ would have equality in its upper bound. In its own scores, equality on adjacent holds and moves makes $t$ constant around the surviving cycle. At the predecessor of the split block, choosing $a$ instead of $b$ requires $t_a\le t_b$. But $t_a-t_b=x_a+(q-1)x_b$. Thus $x_a=x_b=0$. Restriction to the cycle would give a constant score and probability mass one there, forcing uniform mass by invertibility, a contradiction. Saturation follows since the exterior cycle is saturated and every exterior blocking path lifts. Section 7 proves that the functional nonetheless passes on the entire family at the repaired radius and hence at larger radii.

### PROVED · Signed prices on complementary branches

At a maximum on a nonempty support $T$ of vertices, retain **all** allowed heads of these tails, even outside $T$. Write $E$ for that state set and restrict $G$ to it. There exists a state probability $y$ with the maximizing tail marginal, with
$$
 Gy\ge2\lambda\mathbf1,\qquad (Gy)_e=2\lambda\ \text{if }y_e>0,
 \qquad\lambda=J_{q,k}(x)+q-1 .
$$
Indeed the functional is a finite minimum of selector quadratics. At an interior maximum relative to this face the active gradients restricted to the tangent space have zero in their convex hull, or a separating direction increases all active values. Average the selectors accordingly and multiply each row by $x_i$ to obtain $y$. Only minimizing heads are used. The common derivative of the unsubtracted quadratic is $2\lambda$ by homogeneity. This proves the conditions including the inequalities on unused heads.

Scale by $2\lambda>0$ to get $v=y/(2\lambda)$. At a node let $C\subseteq E$ be the still permitted columns and $R\subseteq C$ the rows already required to have equality. The relaxation is
$$
 v_C\ge0,\qquad G_{E,C}v_C\ge\mathbf1,\qquad G_{R,C}v_C=\mathbf1 .
$$
A terminal proof is any vector $z$ satisfying
$$
 \boxed{\quad z_{E\setminus R}\ge0,\quad
        G_{E,C}^T z\le\mathbf1,\quad
        \mathbf1^T z\ge1/[2(q-1)] .\quad}                         \tag{15}
$$
Indeed its pairing puts $\sum v_C$ at least at the threshold, excluding positive $J$. On equality rows the price may be **negative**. If the certificate is unavailable, split any undecided state $e$ into deleting column $e$ or imposing row $e$ as an equality. These branches cover every complementary solution and each removes one undecided state. An empty column set is infeasible. At a fully decided node, a below-threshold feasible vector gives a genuine positive functional after normalization on its positive tails, since $Gy$ differs within a row only through allowed head scores. This gives a complete finite alternative by LP duality. For an infeasible relaxation the separating dual ray can be scaled to (15). Feasible relaxations with optimal sum at least the threshold have an attained dual certificate.

**PROVED · All weights, including every face.** The lab proves (15) recursively on every nonempty tail set for the following graphs. Counts include all faces. Each terminal certificate is evaluated rationally. Branch decisions may use approximate optimization since exhaustiveness depends only on the disjunction.

| Graph | Nonempty faces | Nodes | Largest depth | Leaves | Leaves using negative prices |
|---|---:|---:|---:|---:|---:|
| Five-label example | 31 | 37 | 1 | 34 | 3 |
| $D_6$ | 63 | 83 | 2 | 73 | 10 |
| Prime10 | 1023 | 1343 | 4 | 1183 | 160 |
| Mirror14 | 16383 | 18407 | 7 | 17395 | 1012 |

Consequently **$J_3(x)\le0$ for every $x\ge0$ on each of these four inputs**. The two named controls now have face-complete proofs beyond Turn 8's interior tests.


## 6. PROVED · Necessary anatomy of a smallest positive $J_3$

Assume a first order with a positive value. Maximize on that order, then maximize the arc count among maximizers, then the number of **all** active incidences among those optima. Deleting zero masses cannot decrease the remaining minima. Thus $x>0$. Smaller-order weighted CH is available since a strict witness has positive functional. The SCC estimate of [Turn 6, (117)](dag_turn6.md) gives strength. By [Turn 8, (9)–(10)](dag_turn8_dagt.md) a safe insertion $i\to j$ requires $m_i>t_j+3x_j$, and every proper nontrivial module of mass vector $u$ must have $u^TK_Hu>0$. In particular no gap is safe in both directions.

### Equality components, forest flows and curvature

Join a tail copy of $i$ to a head copy of $j$ whenever $t_j=m_i$ and $j\in\{i\}\cup O_i$. Call this bipartite graph $\mathcal A$. Each connected component containing edges has a single head score $\theta$, also the common minimum of its tails. Its heads have no prescribed relation to the tails of the **same label** unless their holding pair is active. In the stationarity system of §5, writing $w$ for the head law, every tail in this component satisfies
$$
 t_i+[B^T(x+w)]_i=2\lambda-\theta .
$$
The total $x$ on its tails equals total $w$ on its heads. Removing alternating cycles of positive flow preserves both marginals, the score equations and the stationarity inequalities. Thus the positive support can be a forest with at most $2n-1$ edges. In a tree the flow on edge $i\to j$ equals the tail mass minus the head mass on the side containing tail $i$ after cutting this edge. In particular a leaf tail sends its entire mass, and a leaf head receives its entire mass, through that edge. A star centered at one head assigns it the sum of all its tail masses. These are exact signed cut tests on a proposed support.

Let $b$ be the number of head equivalence classes under sharing active tails, including isolated heads, and $\ell_0=n-b$. The tie-preserving subspace is
$$
 U=\{u:\mathbf1^Tu=0,\ Bu\text{ constant on each head class}\}.
$$
Before the zero-sum restriction the dimension is $b$ by invertibility. Since $Bx$ is class-constant and $\sum x=1$, $\dim U=b-1$. For **every** deterministic selector $P_\sigma$ on active pairs we have
$$
 \boxed{\quad u^T(I+P_\sigma)Bu<0\qquad(0\ne u\in U).\quad}       \tag{16}
$$
For small steps of either sign all active ties persist, strict comparisons remain strict, and the functional agrees with this selector quadratic on the line. Its derivative vanishes and the quadratic coefficient is nonpositive. A zero coefficient lets us move along a constant segment until the first coordinate vanishes or a new incidence ties. A vanishing coordinate contradicts first order by deletion, and a new tie contradicts the last tie-break. This proves strictness. Using just the smaller positive forest to define $U$ would be unjustified.

In particular $u=p-\Pi x$ belongs to $U$ even for a signed equalizer. Expanding with the averaged stationary selector gives curvature $2\Pi-\lambda\Pi^2$, since $Bp=\mathbf1$ and the gradient of the unsubtracted functional is $2\lambda\mathbf1$. If scores are nonconstant, $\Pi<0$ or $\Pi>2/\lambda$. The case $\Pi=0$ is impossible by (16).

**PROVED · A mandatory tie.** If $m$ is a holding minimizer and $g\in F_m$, the direction $e_m-e_g$ cannot preserve all active ties. Choose $\sigma_m=m$. On that direction the quadratic in (16) equals
$$
             3+[\sigma_g=g]-B_{\sigma_g m}\ \ge0.
$$
The worst term would be a selected two-step return $g\to\sigma_g\to m$. Each vertex of a nontrivial strong triangle-free graph has a gap. Otherwise its nonempty outset cannot exit to that vertex or its inset. A globally minimum label can hold, so at least one head tie is compulsory. For two gap tails sharing a minimizing head choose that same head at both. The selected part cancels and the curvature is 2. Such a pair must also be separated by a tie.

More generally, let $I$ be an independent set such that no selected two-path $i\to\sigma_i\to j$ joins distinct members. For $u$ supported on $I$ the form in (16) is $\sum_{i\in I}(1+[\sigma_i=i])u_i^2$. Thus $|I|\le\ell_0+1$ by dimension. This applies to independent subsets of holding labels and of any one minimizing fiber. At the opposite extreme $b=1$ forces constant scores, $x=p/\Pi$ and $\Pi<1$, already a strict CH obstruction. The remaining nonconstant tied case has $2\le b\le n-1$.

### A quantitative deletion condition that uses the triangle tensor

Set $\delta=J_3(x)>0$, $i_v=x(I_v)$, and let $M_v$ be the mass on gaps $g$ without a two-path from $g$ to $v$. Write $J_{-v}$ for the value after deleting $v$ without renormalizing. For $k\ne v$ let
$$
 d_{kv}=\min_{j\in S_k^{(1)}\cap I_v}(t_j-m_k),\qquad
 e_{kv}=\min_{j\in S_k^{(1)}\setminus(I_v\cup\{v\})}(t_j-m_k)
$$
with empty minima infinite. The exact change in the $k$th minimum is $\min(d_{kv}-3x_v,e_{kv})$. At least the holding choice remains. Expanding every term gives
$$
 J_{-v}=\delta-x_v(t_v+m_v)-3x_vi_v+4x_v-2x_v^2+
   \sum_{k\ne v}x_k\min(d_{kv}-3x_v,e_{kv}).
$$
Only tails in $I_v$ or two-step incoming gaps can have a decreased minimum. Indeed a genuine two-path from a successor of $v$ would close a triangle. Bounding the loss by $3x_v$ per unit of such mass and using $t_v=x_v+3x(O_v)$ yields
$$
 \boxed{\qquad m_v+3i_v\ \ge\ 1+3M_v+\delta/x_v .\qquad}          \tag{17}
$$
Here $J_{-v}\le0$ by minimality. If $g\in F_v$ is counted in $M_v$, $v\to g$ is safe, hence $t_g+3x_g<m_v$. The missing-path mass is therefore confined to a strict lower score range. In particular a holding label of globally minimum score has $M_v=0$.

The stationarity equation at $v$ gives the sharper competition requirement
$$
 \sum_{k\ne v}x_k(3x_v-d_{kv})_+
 \ge \delta(1-2x_v)+x_v(w_v-x_v)+3x_v w(I_v).
$$
Substitute $t_v+m_v=2\lambda-[B^T(x+w)]_v$ in the deletion identity and bound the final sum from below. For a unique globally minimum head $v$, $w_v=x_v+i_v$. These inequalities test the scores of alternative heads even if their forest flows are zero.

**OPEN.** These restrictions do not exclude every tied support. A proof from (16) must account for all ties, and one using (15) must handle branches with negative equality prices. The exact price computations in §5 address finite instances only.

## 7. PROVED · A substitution theorem for the repaired radius

Let $k=\lfloor(q-1)/2\rfloor$. For an inner graph $H$ with weights $u$ put $W=\sum u$, $a=\min B_Hu$, and let $m$ denote its internal radius-$k$ minima. Define
$$
 \Gamma(H,u)=u^TK_Hu+\frac hq(u^Tm-W^2)
                   -\frac{h(q-1)}{2q}(W^2-a^2).                  \tag{18}
$$
This quantity accounts for receiving mass from other blocks that can choose the cheapest inner head. The following estimate includes unequal block masses, zeros and non-tight exteriors.

**Theorem B.** Let $D=C_N^{1,\ldots,r}[H_i]$, $N\ge qr+1$, $r\ge1$. Denote inner data by subscripts and set
$$
 w_j=\frac{q-1}{q}
 \begin{cases}
 2&2j<q-1,\\
 1&2j=q-1,\\
 0&2j>q-1
 \end{cases}\qquad(0\le j<q).
$$
Then
$$
 \boxed{\
 J_{q,k}(D,x)\le
  \sum_i\Gamma(H_i,x^i)
  -\frac12\sum_i\sum_{j=1}^k w_j(W_{i-jr}-a_i)^2 .\ }           \tag{19}
$$
For the quotient scores $T_i=W_i+q\sum_{\ell=1}^r W_{i+\ell}$ use [Turn 8, (6)](dag_turn8_dagt.md). Its upper quadratic is $\sum_{ij}W_i w_j T_{i+jr}-(q-1)(\sum W_i)^2\le-\frac12\sum_{i,j>0}w_j(W_{i-jr}-W_i)^2$. The same upper bound holds for larger $N$ by the nonincreasing offset coefficients and nonnegative masses.

For the actual direct score in block $i$ the difference is $u^TK_Hu$. For the residual holding coefficient $w_0-1=h/q$, use internal minimizing paths. This adds $(h/q)(u^Tm-W_i^2)$. For $j\ge1$, the path of $j$ exterior steps of width $r$ can choose any member of the destination block. Thus the corresponding term changes by $-w_j W_{i-jr}(W_i-a_i)$. Combining with the quotient square uses
$$
 -\tfrac12(x-W)^2-x(W-a)=-\tfrac12(x-a)^2-\tfrac12(W^2-a^2).
$$
Sum and use $\sum_{j>0}w_j=h(q-1)/q$. This proves (19).

### The inner inequality on DAGs and on graphs with a sink

**PROVED.** If $H$ has a sink and every nonempty successor set induces a graph satisfying weighted CH at the given restricted weights, then $\Gamma(H,u)\le0$. In particular this is unconditional for every acyclic $H$. Consequently **all substitutions of arbitrary acyclic graphs into any such interval satisfy the repaired functional at every cutoff**, including one-step $J_3,J_4$.

Write $G_0=\sum_{\{i,j\}\text{ gap}}u_i u_j$, and $Z$ for the sinks. For a nonsink $i$, smaller CH on $O_i$ gives a successor with restricted score at most $u(O_i)$. Its additional exits can only be two-step gaps from $i$ by triangle exclusion. Thus
$$
 u^Tm\le\sum_{i\to j}u_i u_j+q b_q G_0+\sum_{i\in Z}u_i^2 ,
 \qquad b_3=2,\quad b_q=1\ (q\ge4).
$$
At four and above both two-step directions on one gap would give a forbidden square. The internal minimum over longer paths is no larger. Direct expansion gives
$$
 \frac{2q}h\Gamma
 =2u^Tm+(q-1)a^2-W^2-q\|u\|^2-\frac{2q^2}hG_0
 \le(q-1)a^2-(q+1)\|u\|^2+2\sum_{i\in Z}u_i^2
       -2(1+q^2/h-q b_q)G_0 .
$$
The gap coefficient in parentheses is positive. Since $a$ is at most the mass at any sink, the expression is nonpositive. In a DAG each induced successor set has a sink as well, proving the needed smaller fact. The split-cycle family of §5 is covered.

**OPEN.** For a nonsink inner graph the displayed inequality still gives a sufficient norm and gap condition, but $a$ need not be bounded by a single atom. Neither a universal sign for (18) nor a universal proof of $J_3,J_4,J_{q,k}\le0$ follows.


## 8. PROVED · A hereditary lower bound for the persistent third-step bracket

Use unnormalized units $Bw=t\mathbf1$, $\sum w=t+d$, with $w>0$ and $d\ge0$. The letter $d$ in this section is a mass excess. Put
$$
 D^0=(hI+qF)w-ht\mathbf1,\quad
 \mathcal F=B\operatorname{diag}(w)D^0,\qquad c=\frac{q^2}{q+2}.
$$
With $m=q+1$, $a=(-q)^m$, $\kappa=ma/(a-1)$, $\lambda_j=(a-(-q)^{m-j})/(a-1)$ and $U=\sum_{j=1}^{q-2}\lambda_j$, the bracket of [Turn 8, (25)](dag_turn8_dagt.md) is
$$
 \mathcal B_i=\mathcal F_i+c\,td+b_q d^2,\qquad
 b_q=\frac{U\lambda_1+c\kappa/m}{1-m^{-2}}>c/2 .                 \tag{20}
$$
Here $b_q$ is a new coefficient unrelated to the gap multiplicity in §7. Indeed $\lambda_j>0$ for $j>0$ and $a/(a-1)>1/2$. At positive excess the scaled persistent-label limit of $z_i(T^3(1/z))_i-1$ is $-\mathcal B_i/h$. This assertion concerns fixed old labels under further single-occupied-block cycle wraps.

**Theorem C.** For every outer $C_N^{1,\ldots,k}$, $N\ge qk+1$, and arbitrary inner positive right equalizers of nonnegative excess, the quantity
$$
                \mathcal F_i+c_0(td+d^2/2)                       \tag{21}
$$
is nondecreasing along an inherited label for **every** $c_0\ge0$ in common mass units. In particular if (21) is nonnegative with $c_0=c$ on all leaves, every positive-excess graph constructed by any finite nesting of such intervals has strictly positive (20) at all labels. Widths, slack and the number of nonsingleton blocks may vary.

### Proof

The positive substitution equalizer exists by [Turn 1, Theorem B](dag_foundation.md). Use $x_j$ for the block mass, $y_j$ for its internal closed score, $d_j=x_j-y_j\ge0$, $D=\sum d_j$, $t'$ for the global closed score, and $d'=\sum x_j-t'$. Put $s=N-qk-1$ and $e_j=\sum_{r=1}^s x_{j-r}$. The row equations give
$$
 y_j+q\sum_{r=1}^k x_{j+r}=t',\qquad
 (qk+1)d'=D+s t',\qquad
 x_j+e_j=d'+\frac1q\sum_{\ell=0}^{q-1}y_{j+\ell k}.
$$
The second equation sums all rows, and the third sums the $q$ windows starting at spacing $k$. They cover every position other than $j$ and the $s$ preceding positions. In particular $d'\ge0$. Multiply the last equation by $y_j$ and sum, using $\sum y_j=t'+d'-D$ and invariance of sums under shifts. This gives
$$
 \boxed{\
 t'd'=\sum_j y_j d_j+
 \frac1{2q}\sum_j\sum_{\ell=1}^{q-1}(y_j-y_{j+\ell k})^2+
 \sum_j y_j e_j+d'(D-d').\ }                                    \tag{22}
$$
If $D\ge d'$ all corrections are nonnegative. If $D<d'$ use $\sum y_jd_j\le t'D<t'd'$ directly. Thus in all cases $t'd'\ge\sum y_j d_j$.

Fix an inner block $j$. If $d_j\le d'$ this already implies $t'd'+d'^2/2\ge y_jd_j+d_j^2/2$. Otherwise put $b=d_j-d'>0$. The row identity gives
$$
 q(b+e_j)=\sum_{\ell=1}^{q-1}(y_{j+\ell k}-y_j).
$$
By Cauchy–Schwarz the square term in (22) is at least $q(b+e_j)^2/[2(q-1)]>b^2/2$. Also $d'(D-d')\ge d'b$. Their sum pays $(d_j^2-d'^2)/2$. This proves the claimed excess inequality in both cases.

Finally Turn 1, (8)–(10) gives $\mathcal F'_{jv}\ge\mathcal F^j_v$ after multiplication by the square of the global score, measuring the inner label in units $y_j$. The residual is a sum of nonnegative squares and excess terms. The two preceding inequalities therefore prove (21). A change of mass units multiplies (21) by a positive square, so its sign propagates down an arbitrary finite construction. Equation (20) is strictly above (21) at $c_0=c$ for positive excess.

**PROVED · The difficult seed.** In units $t=1$ for $\mathrm{base10}[1\gets S_5]$ one has
$$
 \min_i\mathcal F_i/d=-6382134024283/20939448592550,\qquad
 \min_i\{\mathcal F_i+c(d+d^2/2)\}=203678025225402/897713354278225>0 .
$$
Singletons have zero potential. On an in- and outregular leaf of order $n_0\ge1+q d_0$ and degree $d_0$, take constant atom weight $u$. Then $t=(1+qd_0)u$, $d=(n_0-1-qd_0)u$ and $D^0=qd\mathbf1$. This includes independent blocks and the actual auxiliary circulants of [Turn 3, §1](dag_turn3.md), of order $3s+2$ and steps $1,\ldots,s-1,s+1$. At three these have $d=u$ and $\mathcal F_i=3tu$. Hence **all permitted roundings at every depth** of that seven-cycle construction, including the depth-3,578 core and its further width-one wraps, have positive bracket at every label. Width-one, width-two and asymmetric multiblock interval tests all fall under the same theorem provided the leaves satisfy its hypothesis.

**OPEN.** The theorem excludes a mechanism for an eventual third-step violation. It does not establish the third-step inequality at each finite depth from a limiting sign. It also gives no sign for a new noninterval seed violating (21). The positive bracket on the retained noninterval search inputs is a finite result.

## 9. PROVED · Reproducibility and exact finite scope

Run [the verification and search lab](dag_turn10_trackA_lab.py) in this directory with

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn10_trackA_lab.py
~~~

The program uses the local graph constructors and exact routines of earlier turns. The final run completed with exit code 0. No remote service or file output is needed. Float calculations choose moves, LP bases, branches and weight proposals. Every sign or optimum reported below is replayed with rational arithmetic or integers.

### Overlap and core checks

**PROVED.** For the following small tight sizes the minimum overlap is exactly one, even before imposing primeness or near-regularity on the strong inputs. The lab performs a covering enumeration. Label a root zero and expose rows in discovery order. Unseen successors of each exposed row receive consecutive fresh labels, with all subsets of previously seen permitted targets considered. An arc closing a path of length at most $q-1$ is skipped. New arcs from the same row cannot combine in a simple cycle, so this pruning is sound. A strong graph has such an exploration from any root. Counts are complete labeled descriptions in this order and may repeat isomorphism types.

| $q$ | $d$ | $n$ | Strong descriptions | Balanced |
|---:|---:|---:|---:|---:|
| 3 | 2 | 7 | 4 | 4 |
| 3 | 3 | 10 | 48 | 48 |
| 4 | 2 | 9 | 5 | 5 |
| 5 | 2 | 11 | 6 | 6 |

Each size has the tight interval, which is prime. No larger-order lower bound is inferred. The two edited short-cycle controls from Turn 8 give normalized overlaps $768673/973468$ and $2401179551/3033520287$ at three and four. Upper rounding of each square root on a $10^8$ grid gives affinity bounds $97185817/10^8$ and $4858421/5000000$. At power 1000 the overlap in each case is below $10^{-12}$ by multiplicativity of affinity. The exact two-price algebra (2)–(6) is tested at $q=3,\ldots,8$ using **forbidden** strict seeds to exercise the premise. These computations do not assert the existence of a $q$-free strict seed.

The admissible near-tight controls of §4 are expanded at $(t,M,k)=(2,2,1)$ at three and four. The lab checks adjacency, strength, prime pair closures, girth before and after the simultaneous additions, the full price equation, and the mixed-moment and centering identities used for (8)–(9). Their orders are 144 and 240 with overlaps $3/7$ and $11/27$. The much larger examples use integer packet degrees directly. At $(1000,1000,1000)$ the exact overlaps are $4001/3004001$ and $5001/4005001$ at three and four. This uses no matrix allocation at those orders.

### State and weight checks

For (11) the lab takes independent tight rows of the proposed basis in each orientation, solves over the rationals and checks nonnegativity, normalization and matching primal and dual extrema. The state-price tables and the complete proof trees in §5 concern the original adjacency, including all heads allowed on a face. For (15) a floating LP only proposes a signed price. After direct fraction recovery or independent-row reconstruction, every terminal node must satisfy all three exact inequalities. A split needs no claim about the optimality of the numerical proposal. The deletion identity and (17)'s intermediate lower bound are checked independently of optimality. The interval estimates are checked with nonconstant rational block weights.

A separate search used active-row projected ascent and auxiliary-variable constrained quadratic refinement. Each cutoff used 3,600 joint graph/weight proposals with resaturation, occasional deletions, asymmetric weight noise and restarts. The structured inputs include paths, tournaments, intervals with and without order slack, and heterogeneous substitutions. A retained proposal is rounded to nonnegative integers on a $10^8$ scale and divided by its actual total. The lab checks girth and recomputes the minima and value from scratch. These are individual tests and may revisit graphs.

| $q,k$ | Structured | Substitutions | Saturated joint | Other joint | Exact zeros | Largest strictly negative replay |
|---|---:|---:|---:|---:|---:|---:|
| 3,1 | 48 | 100 | 278 | 130 | 102 | $-6241/10^{16}$ |
| 4,1 | 48 | 100 | 265 | 143 | 94 | $-8281/5000000000000000$ |
| 5,2 | 48 | 100 | 266 | 142 | 93 | $-3/25000000000000$ |
| 6,2 | 48 | 100 | 267 | 141 | 97 | $-28/136986298630137$ |

The maximum was zero in all four groups. None of the 2,224 retained vectors broke the proposed radius. This is distinct from the universal weight proofs in §§5 and 7.

### Third-step checks

There were 3,250 graph proposals and 420 substitution proposals at each cutoff. The search targeted the bracket divided by the excess, avoiding a preference for tiny positive values caused just by rescaling. The retained pool includes named seeds, interval chains and the best proposals in the specified batches. The lab solves both equalizers, checks girth and evaluates the actual bracket, the stronger potential, and $1-\max_i(C^3\mathbf1)_i$ with $C=B\operatorname{diag}(hp/z)$, $z=(hI+qF)p$. The latter is the finite third-step margin by diagonal similarity.

| $q$ | Retained | Minimum bracket at $t=1$ | Minimum $\mathcal F_i/d$ | Floor of minimum third-step margin times $10^{18}$ |
|---|---:|---:|---:|---:|
| 3 | 38 | $643176844385894735710177914/864859743740589012975410449916328125$ | $-6382134024283/20939448592550$ | 694962417 |
| 4 | 12 | $3029383207857872696/1105701112089919042929$ | $2663110144/186683779675$ | 2209498371486435 |

All 50 retained seeds had positive stronger potential. The window and excess identities are also replayed for $3\le q\le9$, widths one through three, and order slacks zero, one and three.

## 10. OPEN · Remaining closure problem

The sharpest remaining overlap question here is whether a $q$-free graph satisfying Theorem A can realize the integer cut (6), the two strict internal signs (5), and the cross exclusions (7) simultaneously. A positive lower bound on overlap **restricted to the exact two-price family** already suffices. The near-tight countermodel shows exactly where a proof discarding the order defect would lose that distinction. On the functional side, complementarity repairs pricing in finite examples and (19) covers a large substitution class. No order-independent argument excludes every nonconstant tied maximum. The third-step question still needs a global sign outside the hereditary class or a certified violating seed.

