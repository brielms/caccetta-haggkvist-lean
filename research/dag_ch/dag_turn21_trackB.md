# Turn 21 · Track B · Sharp A3 with local sinks and the first branching order

**PROVED.** At three, a positive right equalizer satisfies sharp A3 whenever every nonempty support out-neighborhood has a sink. This permits cyclic out-neighborhoods and arbitrary admissible partial densities. The order bound is six at three and \(q+2\) at every other cutoff. The stronger moment bound holds on continuous directed cycles, on the interval trees of Turn 18, Theorem 5, and on strong systems of order at most \(q+2\) at \(q\ge5\). Section 8 also proves a fixed-cutoff A2 result for small positive excess.

**BARRIER / KILLED.** The flow-variation sufficient condition fails by an unbounded factor at every cutoff on finite strong primes with both equalizers positive and \(P\downarrow1\). The moment bound and sharp A3 survive that construction.

**OPEN.** I do not prove CH at three or in general. For cuts I obtain two certificates that do not use the four-cycle marking hypotheses, including cases with sinkless exceptions. The unrestricted cut and global one-sided signs remain open. See the [report](turn21_trackB_report.md) and [exact lab](dag_turn21_trackB_lab.py).

## 1. PROVED · Normalizations and moment tests

Take \(q\ge3,\ h=q-2\). The continuous matrix \(K\) has entries in \([0,1]\), diagonal at most \(1/q\) and oriented off-diagonal support of girth greater than \(q\). The ordinary graph convention is \(K=I/q+A\). Throughout, unless explicitly stated, assume only \(Kw=\mathbf1,\ w>0\). Set
\[
 p=w/q,\quad W=\sum w=qP,\quad \delta=W-q,\quad
 R=K\operatorname{diag}w,\quad c=K^Tw,\quad z=W-1-c,\quad
 \mu=W-2,\quad l=\min z,\quad Q=\mu-l.
\]
Thus \(R\) is stochastic, \(z=(\mathbf1\mathbf1^T-K-K^T)w>0\), and \(w^Tc=W\). Put
\[
 \Delta_i=w_i(1-c_i)=w_i(z_i-\mu)=w_i-(w^TR)_i,\qquad
 L=\tfrac12\sum|\Delta_i|,\qquad S=qV=\sum_i\Delta_i^2/w_i
   =\sum_i w_i c_i^2-W .                                     \tag{1}
\]
In particular \(\sum\Delta_i=0\). The variance is a third-degree expression in the masses for fixed \(K\), after using the equalizer. Write \(\tau=\mu+S/(WQ)\) if \(Q>0\), and \(\tau=\mu\) otherwise. The [Turn 18](dag_turn18_trackB.md) identity gives
\[
 \Phi=1-\frac hq\sum_i w_i/z_i,\qquad
 B_{\rm mom}=\frac{2\delta-hS/(l\tau)}{q\mu},\qquad
 \Phi-B_{\rm mom}=\frac hq\sum_i\frac{w_i(z_i-l)(z_i-\tau)^2}{l\tau^2z_i}.       \tag{2}
\]
The zero-variance case has zero remainder. Each nonnegative sign implies \(P\ge1\). Neither a left equalizer nor an inverse is used.

### Lemma 1 · PROVED · Three useful bounds

As \(-Q\le z_i-\mu\le1\), the two signs in (1) give
\[
 S\le(1+Q)L,\qquad S\le WQ,\qquad
 J:=\sum w_i(z_i-\mu)^2/z_i\le \mu L(1/l-1/(\mu+1)).          \tag{3}
\]
For the second inequality average \((1-(z_i-\mu))(Q+z_i-\mu)\ge0\). For the last, the two extremal ratios of absolute deviation to height are \(1/(\mu+1)\) and \(Q/l\). Since \(q\mu^2\Phi=2\delta\mu-hJ\), the proposal killed below is
\[
 h L(1/l-1/(\mu+1))\le2\delta.                               \tag{FV}
\]
There is a separate large-mass test for the **moment** sign. At fixed \(W,l\), \(S/\tau\) increases with \(S\). Substituting \(WQ\) and canceling \(\mu>0\) proves
\[
 (2W-q)l\ge hW\quad\Longrightarrow\quad B_{\rm mom}\ge0 .     \tag{4}
\]
For \(Q>0\) the exact test is also
\[
 \big(h-2\delta l/(WQ)\big)S\le2\delta l\mu.                 \tag{5}
\]

## 2. PROVED · Sharp A3 for all local sinks at three

### Theorem 2

In a finite oriented graph without directed triangles, suppose every nonempty out-neighborhood has a sink in its induced orientation. For **every** positive right equalizer, \(\Phi\ge0\).

By Turn 18, Theorem 6, passing to a terminal component can only increase \(\sum w/z\). Such a component retains its full exit sets. The singleton is immediate. In a nontrivial strong component write \(p_i<1/3\) by a predecessor equation, \(g_i=p(F_i)\) for gap mass and \(o_i=(1-p_i)/3\) for outgoing mass. Choose a sink \(\sigma i=j\) in \(O_i\). Then \(O_j\subseteq F_i\) and
\[
 r_i=z_i-1=p_i-p_j+u_i,\qquad u_i=3p(F_i\setminus O_j)\ge0.    \tag{6}
\]
The next estimate controls how often many vertices may use the same head.

### Lemma 2.1 · PROVED · Subsets of a single fiber

For **any** nonempty \(B\subseteq\sigma^{-1}(j)\), let \(t=p_j,\ m=p(B)\), \(m_i=p(O_i\cap B),\ g_i'=p(F_i\cap B)\), \(D=\sum_{\{i,k\}\subseteq B}p_ip_k\), \(U=\sum_B p_i u_i\). With \(\kappa=24/17,\ \gamma=2-\kappa=10/17\),
\[
 U\ge\kappa D+\gamma\sum_B p_i\min(p_i,m-p_i),\qquad
 U+\sum_Bp_i^2\ge3m^2-6(1/3-t)m .                           \tag{7}
\]
Indeed \(O_j\) misses \(B\), so \(u_i\ge3g_i'\). For \(i\to k\) in \(B\), the exits of \(k\) outside \(B\) missed by \(i\) are gaps of \(i\) outside \(O_j\), since \(k\) also chooses \(j\). Subtract the row equations to obtain
\[
 u_i\ge3g_i'+p_i+3m_i-p_k-3m_k .
\]
If \(m_i>0\), apply [Turn 15, Lemma 5](dag_turn15_trackB.md) with \(8/13\) to \(O_i\cap B\). Some \(k\) there satisfies \(p_k+3p(O_k\cap O_i\cap B)\le15m_i/13\). Its remaining exits in \(B\) are gaps of \(i\). Thus \(u_i\ge p_i+24m_i/13\). Mix with \(3g_i'\) in proportions \(13/17,4/17\) to obtain
\[
 u_i\ge \kappa m_i+(\kappa/2)g_i'+(13/17)p_i .
\]
If an internal successor is a sink of \(B\), the stronger \(u_i\ge3g_i'+p_i+2m_i\) holds by using that successor. After weighting by \(p_i\), the baseline \(\kappa m_i+(\kappa/2)g_i'\) pays \(\kappa D\). Each nonsink retains at least \(\gamma p_i^2\). Each sink receives \(\gamma p_i(m-p_i)\) from the extra coefficient \(2-\kappa\) on its incoming edges and the unused coefficient \(3-\kappa/2\) on its own gaps. These payments are disjoint. For the second bound use \(U\ge6f(B)\), where \(f\) is unordered gap mass, and \(m_i\le1/3-t-p_i/3\). This proves (7) without any sink assumption **inside** the fiber.

Taking whole fibers, with \(v_j=\sum_{\sigma i=j}p_i\), gives
\[
 3P(P-1)=\sum_i p_i r_i=\tfrac12\|p-v\|^2+\sum_j(U_j-D_j)\ge0 .
\]
If \(W\ge6\), (6) gives \(l\ge2/3\) and (4) finishes. It remains to handle \(1\le\mu\le4\).

### Lemma 2.2 · PROVED · Reduction to ordered scalar costs

Let
\[
 \lambda=1/(3P)=1/(\mu+2),\quad A_*=(1-\lambda)/2\ge1/3,
 \qquad H(r)=r/(1+r)-\lambda r.
\]
Then \(\Phi=\sum_i p_iH(r_i)\). It suffices to prove for each head
\[
 \sum_{\sigma i=j}[p_i^2-p_iH(r_i)/A_*]_+\le t^2.             \tag{8}
\]
Only \(r_i<1/3\) can give positive cost. In fact \(r_i\le\mu-p_i\) by the diagonal of \(K\). Concavity reduces the other range to \(H(1/3)\ge A_*/3\) and \(H(\mu-p)\ge A_*p\). The latter is
\(2(\mu-p)(1+p)\ge p(\mu+1)(\mu+1-p)\). After subtraction the difference decreases with \(p\le1/3\) and is concave in \(\mu\), so check \(p=1/3,\ \mu=1,4\).

Retain only positive costs. Normalize \(x_i=p_i/t,\ y_i=(p_i+u_i)/t\), sort by increasing \(y_i\), and put \(M_i=\sum_{k<i}x_k\). Define
\[
 y_i^*=x_i+\kappa M_i+\gamma\min(x_i,M_i).
\]
For \(t>3/10\) add to \(y_i^*\) the term
\[
 \frac9{10x_i}\big[(M_i+x_i-21/50)_+-(M_i-21/50)_+\big].     \tag{9}
\]
Then every prefix satisfies \(\sum x_i y_i\ge\sum x_i y_i^*\). Without (9) this is the first inequality of (7), since the other mass in the prefix dominates \(M_i\). For \(t>3/10\), \(p_i\le1-3t\) implies \(x_i\le1/3\). At prefix mass \(X\) the original starred sum is at most
\((12/17)X^2+(15/17)\sum x_i^2\le(12/17)X^2+(5/17)X\).
The second inequality of (7) gives at least \(3X^2-2X/3\) for the actual sum. The difference covers \((9/10)(X-21/50)\) above \(21/50\) by value and derivative there.

Set \(m_t(s)=2s+3ts^2/(1-ts)\) on \(-1/(3t)\le s\le1\), extending constantly to the left. The function \(f(y)=m_t(1-y)\) is convex and nonincreasing on \(y\ge0\). This follows by differentiating before the flat extension. From \(H(r)=2A_*r-r^2/(1+r)\), \(r_i=t(y_i-1)\) and \(A_*\ge1/3\), the sum in (8) divided by \(t^2\) is at most \(\sum x_i[x_i+f(y_i)]\). By convexity this is at most \(\sum x_i[x_i+f(y_i^*)]\). Indeed the supporting slopes at the ordered actual arguments are nonpositive and nondecreasing, so their dot product with \(x_i(y_i-y_i^*)\) is nonpositive by the prefix comparison and summation by parts. Taking positive parts termwise only increases the last bound.

### Lemma 2.3 · PROVED · A telescoping inequality and its rational certificate

Write \(M=M_i,\ x=x_i,\ b=1+x-y_i^*\). The cost to cover is \(F=x[x+m_t(b-x)]_+\). Always
\[
 F\le(b_+)^2.
\]
For \(0\le b\le1\), before either clipping the expression equals
\(b^2-(x-b)^2(1-3tx/(1+t(x-b)))\). Use \(2tx+tb\le1\). At the flat extension the cost vanishes since \(m_t(-1/(3t))=-5/(12t)\) and \(x\le1/(3t)\). For \(b<0\) use monotonicity from zero.

For \(t\le3/10\) put \(T=3/10,\ k=\kappa-1-T-3T^2/4,\ a=1/\kappa\). For \(t>3/10\) put \(T=1/3,\ k=1/30,\ a=11/20\). Define
\[
 G(u)=\frac{u^2+Tu^3+3T^2u^4/4+ku^5}{\kappa},\qquad
 P_*(M)=G(1-\kappa M)+1-G(1)\quad(0\le M\le a),
\]
and set \(P_*(M)=0\) for \(M>a\). This is nonnegative and nonincreasing, with \(P_*(0)=1\), by checking \(P_*(a)\). We prove \(F\le P_*(M)-P_*(M+x)\).

When \(M+x\le a\), discard the decrement from (9). Write \(u=1-\kappa M,\ v=1-\kappa(M+x),\ s=u-\gamma\min(x,M)-x\). Here \(s\ge-1/8\), since \(s\ge(\kappa-1-\gamma)x,\ x\le1/\kappa\). Replace \(t\) by \(T\), which increases \(m_t(s)\). The required polynomial sign is
\[
 \left[\frac{G(u)-G(v)}x-x-2s\right](1-Ts)-3Ts^2\ge0.          \tag{10}
\]
For an exact certificate let \(D_*=1+2a_0+b_0\) and substitute
\((M,x)=(a_0,a_0+b_0)/(\kappa D_*)\) and its reverse, with \(a_0,b_0\ge0\). These parametrize the two order triangles with \(M+x<1/\kappa\). Multiply by \(D_*^5\) after cancellation. In the two orders the counts of nonzero coefficients at \(T=3/10\) are 21 and 17, with respective minima \(539/16320,5027/68000\). At \(T=1/3\) they are 20 and 16 with minima \(25/432,1/18\). The lab expands these four polynomials over the rationals. The missing boundary follows by continuity.

For \(t\le3/10,\ M+x>a\), if \(x\ge M\), then \(b=1-2M\) and \(P_*(M)\ge(1-2M)_+^2\). The lab checks nonnegative coefficients after \(M=a_0/(1+2a_0)\) and multiplication of the difference by \((1+2a_0)^5\). If \(x\le M\), then \(b\le(1-\gamma/\kappa)(1-\kappa M)=7(1-\kappa M)/12\) below cutoff, and \(P_*(M)\ge(1-\kappa M)^2/\kappa\). Above cutoff \(b\le0\).

Finally let \(t>3/10,\ M+x>11/20\). If \(M\ge21/50\), (9) subtracts \(9/10\) from \(b\) so \(b<0\). Otherwise \(x\le1/3\) implies \(M>11/20-1/3\) and \(x>13/100\). The decrement exceeds \(351/1000\). Hence
\[
 b<1-\kappa(11/20-1/3)-\gamma(13/100)-351/1000<29/100.
\]
But \(P_*(M)\ge P_*(21/50)>9/100>(29/100)^2\). This finishes the scalar estimate. Summing consecutive differences proves (8), and summing (8) proves Theorem 2.

**OPEN.** At higher cutoffs (6) changes and the two-parameter scalar proof does not apply directly. At three any strong A3 failure must have a nonempty sinkless out-neighborhood, hence at least one out-neighborhood containing a directed cycle of length at least four.

## 3. PROVED · Sharp A3 through the first branching order

### Theorem 3

For every continuous system of order at most \(q+2\), \(\Phi\ge0\). No invertibility, column compression or left law is required.

**Support classification.** Reduce to a terminal component by Turn 18, Theorem 6. A shortest cycle is chordless. If it spans, use the cycle result in §4. Otherwise there is a \((q+1)\)-cycle and one extra label. Let \(I,O\) be the nonempty sets of predecessors and successors of that label on the cycle. For \(i\in I,j\in O\) the return path from \(j\) to \(i\) forces \(i\in\{j-1,j-2\}\) cyclically. Thus each set has size at most two and if either has size two the other is a singleton. These are exactly the possibilities obtained, up to rotation and relabeling, by splitting position 0 of the cycle \(0,1,\ldots,q\) into \(a,b\), allowing
\[
 q\to a,b,\qquad a\to b,\qquad a,b\to1
\]
and retaining the path \(1\to\cdots\to q\). Only strong subgraphs are meant. For example if the extra label sees the next two positions, use the first of those as \(b\) and the extra label as \(a\). The reverse case is obtained by reversing and exchanging \(a,b\). One predecessor and one successor give either a parallel path or a subdivision with the original arc retained. Conversely every cycle in the full template takes at least \(q+1\) steps.

Write \(A=w_a,\ B=w_b,\ x_0=A+B,\ x_i=w_i\) elsewhere, \(\omega=q/(q+1)\), with cycle indices modulo \(q+1\). Put
\[
 D_i=x_i-1+x_{i-1}/q,\qquad U_i=D_i-[i=1]A/q.
\]
The entry caps and the row of \(b\) give \(U_i\ge0\), including at position 1. Also
\[
 \sum U_i+A/q=(1+1/q)\delta,\qquad A\le(q+1)\delta .
\]
Writing \(d_i=x_i-\omega\) yields \(d_i=D_i-d_{i-1}/q\), so \(\sum d^-\le\sum d^+/q,\ \sum d^+\le q\delta/(q-1)\). More precisely,
\[
 x_0\le\omega+\frac q{q-1}\delta-A/q                         \tag{11}
\]
by \(D_0\le(1+1/q)\delta-A/q\) and \(-d_q/q\le\delta/[q(q-1)]\).

For the **full** template define
\[
 Z_i=W-1-w_i/q-\sum_{j\in I_i^{\rm full}}w_j\le z_i .
\]
For position \(i\), taking either split label at 0, \(Z_i\) is at least the sum of \(x_{i+2},\ldots,x_{i+h+1}\) plus \((x_{i+1}-1)_+\). For a regular position the remaining amount is \(x_{i+1}-1+(1-1/q)x_i\). At \(b\) it is \(x_1-1+(1-1/q)B\), and at \(a\) it is \(x_1-1+B+(1-1/q)A\). All claims follow from the corresponding \(U\) bounds. Iterating \(d_i=D_i-d_{i-1}/q\) gives
\[
 Z_i\ge h\omega-\frac{1-(-1/q)^h}{(q+1)^2}.                  \tag{12}
\]
Indeed each \(D\) in the window has a positive alternating geometric partial sum as coefficient. The initial deviation \(x_{i+1}-\omega\) has coefficient \(-(1-(-1/q)^h)/(q+1)\), whose absolute value is below one. The extra positive part pays above \(x_{i+1}=1\).

At three use \(l_*=2/3\), at four \(l_*=7/5\), and above use \(l_*=h-E\) with \(E=h/(q+1)+1/q^2\). Inequality (4) closes the range \(\delta\ge3\) at three and four, and \(\delta\ge3/2\) above since \((q+3)E\le3h/2\) for \(q\ge5\).

### 3.1. PROVED · An integer polynomial certificate for \(q=3,4\)

There is a compulsory height correction
\[
 \begin{split}
 J_0&=\sum_i w_i(z_i-Z_i)
 =\sum_i w_i(w_i/q+\sum_{j\in O_i^{\rm full}}w_j-1)\\
 &=\sum_{i=0}^q x_i D_{i+1}+(1-2/q)AB .
 \end{split}
\]
Since \(0<Z_i\le z_i\le W-1\), \(\sum w_i/z_i\le\sum w_i/Z_i-J_0/(W-1)^2\). Put \(Q_0=\prod_i Z_i\). It suffices to prove
\[
 (W-1)^2\left[(q/h)Q_0-\sum_i w_i Q_0/Z_i\right]+J_0Q_0\ge0. \tag{13}
\]
Interpret \(Q_0/Z_i\) as the product omitting that factor.

For \(\delta\le3\) relax to the simplex \(U_i,A\ge0,\ \sum U_i+A/q\le3/\omega\), cut by \(B=x_0-A\ge0\). The \(x_i\) are affine by the cyclic recurrence. Start with the origin and each single-coordinate vertex \(U_i=3/\omega\). The remaining vertex \(A=3(q+1)\) has negative \(B\). Add the \(B=0\) intersections between it and each of the preceding vertices having positive \(B\). Keep all the original \(U\)-vertices, even those with negative \(B\). Their convex hull with these added points contains the clipped simplex, because any other new vertex is on an edge between retained vertices. Only polynomial coefficients are checked on this enlarged cone. The reciprocal comparison is used on the original feasible systems.

The function **split_polynomial** in the lab computes these generators by solving the cyclic recurrence over the rationals. Homogenize with an extra coordinate for 1, and scale each generator by \(q\) times the least common denominator of its coordinates. Expand \(hq\) times (13) on their nonnegative linear combinations. The total degree is \(q+4\), so packing each monomial exponent in four bits is exact. The lab counts every monomial and verifies nonnegative integer coefficients.

| \(q\) | generators | degree | coefficients | zero coefficients |
|---:|---:|---:|---:|---:|
|3|9|7|6,435|1|
|4|11|8|43,758|1|

This is a finite certificate for the full continuum at these cutoffs. The zero coefficient belongs to the pure power of the tight origin.

### 3.2. PROVED · The exact branching correction and \(q\ge5\)

For clarity set \(a_0=R_{bb},\ a_i=R_{ii}\) elsewhere, \(b_i=1-a_{i-1},\ s_i=x_i-b_i,\ t_i=x_i/q-a_i\). Then \(s_i,t_i\ge0,\ \sum(s_i+t_i)=(1+1/q)\delta\). At the split let \(b_{0v}=R_{qv},\ s_{0v}=w_v-b_{0v}\) for \(v=a,b\). The baseline divergences are
\[
 d'_i=x_i b_{i+1}-x_{i-1}b_i\quad(i\ne0),\qquad
 d'_{0v}=w_v b_1-x_q b_{0v}.
\]
Their positive variation is at most \(\sum s_i+\sum|b_i-\omega|\le(q+1)\delta/(q-1)\). Indeed the regular expression is \(b_i(b_{i+1}-b_{i-1})+s_i b_{i+1}-s_{i-1} b_i\), and the two split expressions use \(b_{0v}(b_1-b_q)+s_{0v}b_1-s_qb_{0v}\). The combined multiplier \(b_0\le1\). Sum the positive parts and use \(\sum(b_{i+1}-b_{i-1})_+\le\sum|b_i-\omega|\) and \(b_i-\omega=t_{i-1}-d_{i-1}/q\).

The true divergence is \(d'+e\), where \(e\) is zero except at \(a,b,1\), with values
\[
 A(a_0-R_{aa}),\qquad -A R_{ab},\qquad A(R_{aa}+R_{ab}-a_0).
                                                                    \tag{14}
\]
This follows by counting the exits into each column. In particular
\(qV=\sum_i(d'_i)^2/w_i+\sum_{i=a,b,1}(2d'_ie_i+e_i^2)/w_i\).
The extra positive variation is at most \(A(B+A/q)\), since \(R_{ab}\le B,\ R_{aa}\le A/q,\ a_0\le B/q\). Thus by (11),
\[
 L\le\frac{q+1}{q-1}\delta+A(M-A),\qquad M=\omega+\frac q{q-1}\delta .
\]
The incoming caps give \(c_i-1\le\sum d_i^++(1-1/q)A\), with the extra predecessor correction only needed at \(b\). Hence \(l\ge h-\delta/(q-1)-(1-1/q)A\ge h-(q+1)\delta\).

Let \(v=(q+1)\delta,\ \beta=q/(q^2-1),\ M=\omega+\beta v\) and define
\[
 f(v)=\begin{cases}M-v&2v\le M,\\ M^2/(4v)&2v\ge M,\end{cases}
 \qquad
 C(v)=(q+1)h\left(\frac1{h-\min(v,E)}-\frac1{h+1+v/(q+1)}\right).
\]
Maximizing \(A(M-A)\) over \(0\le A\le v\) gives \(L/v\le1/(q-1)+f(v)\). The pieces of \(f\) have matching derivatives and the second has nonnegative second derivative. Thus \(f\) is convex, while \(C\) increases. It suffices by (FV) to show \(C(v)(1/(q-1)+f(v))\le2\). Here \(v>0\) since \(A>0\).

* For \(q=5,6\) take the 32 equal intervals of \([0,1]\) followed by the breakpoints \((q+1)/2,q+1,3(q+1)/2\). The lab verifies \(C(b)(1/(q-1)+\max(f(a),f(b)))<2\) on each interval \([a,b]\).
* For \(q\ge7,\ v\le1\), upper-bound \(M\) by \(1+7v/48\), \(1/(q-1)\) by \(1/6\), and \(C(v)\) by \((1+9v/8)(8/6)/(1-v/5)\) by subtracting the fractions. Use the same check on eight equal intervals.
* For \(v\ge1,\ \delta\le1\), \(E\le1,\ E/h\le13/100\). Hence \(C\le(8/7)3/(1-13/100)\). By convexity \(f\) is at most the maximum of \((1+7/48)^2/4\) and \((1+7/6)^2/32\) at the two ends. For \(1\le\delta\le3/2\), use \(C\le(8/7)(7/2)/(1-13/100)\) and endpoint bounds \((1+7/6)^2/32,(1+7/4)^2/48\). In each case the product after adding \(1/6\) to the bound for \(f\) is strictly below two.

This proves the claimed all-order-\(q+2\) extension. **OPEN.** The extra correction (14) does not cover arbitrary interacting branch points. The strong-component problem with \(q+3\) labels remains in general.

## 4. PROVED · The moment law on cycles and interval trees

### Theorem 4 · Continuous cycles

On every directed cycle of length \(n\ge q+1\) with arbitrary feasible diagonal and edge densities, \(B_{\rm mom}\ge0\). This assertion concerns the cycle itself. The terminal deletion theorem used for A3 need not preserve the variance summary.

Use \(a_i=R_{ii}, b_i=1-a_{i-1},s_i=w_i-b_i,t_i=w_i/q-a_i\). Put \(\omega=q/(q+1)\), \(g_i=w_i b_{i+1}\). Then \(\Delta_i=g_i-g_{i-1}\), \(\sum(s_i+t_i)=(1+1/q)W-n\), and
\[
 w_i-\omega=-(w_{i-1}-\omega)/q+s_i+t_{i-1}.
\]
Exactly as for the baseline in §3.2,
\[
 L\le\sum s_i+\sum |b_i-\omega|\le (q+1)\delta/(q-1).
\]
Also \(z_i\ge w_i-2a_i+s_{i+1}+\sum_{j=2}^{h+1}w_{i+j}\). The disjoint gaps can be summed using \(w_k\ge1-w_{k-1}/q\), giving \(l\ge l_0=h-(q-1)/(q+1)\), or the sharper recurrence floor (12).

For \(q\ge5\), \(l_0>1\) gives \(S\le\mu L\) and \(h(q+1)/[(q-1)l_0]<2\). The latter difference has positive numerator \(k^3+9k^2+20k+4\) at \(q=5+k\). Use \(\tau\ge\mu\). At four use \(l\ge25/16\) from (12). For \(\mu\le5\),
\[
 \frac{hS}{\delta l\tau}\le
 \frac{10}{3}\left(\frac{16}{25}-\frac{9}{25\mu}\right)<2
\]
when \(\delta>0\). For larger mass use (4). At three with \(n\ge5\) there are two successive gaps whose sum is at least \(1+2w_{i+2}/3\ge13/9-2s_{i+1}/9\). Thus \(l\ge13/9\), and \(S\le\mu L\) suffices. The case \(\delta=0\) has \(L=0\) throughout.

**The four-cycle.** We will use the sharp variation bound
\[
 L\le6\delta/5.                                               \tag{15}
\]
First take \(w_i=\max(3a_i,1-a_{i-1})\). Cut the unit four-cube by the four planes \(3a_i+a_{i-1}=1\). On each of the sixteen closed cells \(w\) is affine. At two cell vertices \(u,v\) form
\[
 G_i=w_i(u)(1-v_i)+w_i(v)(1-u_i).
\]
The integer certificate checks
\(5\sum_i|G_i-G_{i-1}|/2\le6(\delta(u)+\delta(v))\).
All vertices arise from four independent active equations among the cube faces and the four planes. The lab enumerates the 47 distinct vertices and 1,298 unordered pairs with repetition counted cell by cell, including diagonal pairs. For any convex combination, the flow \(g\) is the corresponding mixture of \(G/2\) with product weights. Convexity of variation proves (15). Equality occurs, for example, at holds \((1/3,2/9,7/27,0)\). The closed-cube example may be approached by interior holds. Finally increasing weights at fixed \(R\) by total mass \(s\) increases the variation by at most \(s\), since one flow coordinate increases by at most its added mass. Thus (15) holds without compression.

Resolving the recurrence over four steps gives \(w_i\ge3/4-9\delta/20\) since the worst coefficient of \(s_i+t_{i-1}\) is \(-1/[3(1-3^{-4})]\). Hence \(z_i\ge2/3+4w_i/9\ge1-\delta/5\) as well as \(z_i\ge2/3\). For \(0<\delta\le1\), \(l\ge4/5\) gives \(S\le(6/5)\delta(\mu+1/5)<2\delta l\mu\). For \(1\le\delta\le3\),
\[
 \frac{2\delta l}{WQ}\ge\frac{4\delta/3}{(3+\delta)(\delta+1/3)}\ge1/5,\qquad
 S\le(6/5)\delta(\mu+1/3)\le(7/5)\delta\mu
\]
when \(Q>0\). Equation (5) closes this range. Above it use (4). This proves Theorem 4.

### Theorem 5 · Tight interval substitution, with slack leaves

At each internal node of the interval trees in Turn 18, Theorem 5, the stronger sign \(B_{\rm mom}\ge0\) holds. The leaves need only \(P_i\ge1,\ V_i\le\kappa(P_i-1)\), \(\kappa=8/(q+2)\). They need not be flat. As there, require positive equalizers at the nodes.

Let the exterior have width \(r\), order \(n=qr+1\), block masses \(x_i\), scales \(y_i=x_i/P_i\), \(d=P-1,\ d_i=x_i-y_i\). Write \(Y=\sum y_i=1-qr d\), and \(S_r\) for shift by \(r\). The window calculation of Turn 18, (9)–(12), gives
\[
 x_i=d+q^{-1}\sum_{j=0}^{q-1}y_{i+jr},\quad
 l\ge h(1-1/q),\quad A=dY-\sum y_i d_i=
 \frac1{2q}\sum_{j=1}^{q-1}\|y-S_r^j y\|^2,
\]
\[
 V\le x_{\max}\|y-S_r^{q-1}y\|^2+\kappa\sum y_i^2 d_i,
 \qquad \|y-S_r^{q-1}y\|^2\le q\kappa A.
\]
In particular \(V\le\kappa d\) propagates since \(y_i\le x_i<1/q\). At \(q\ge4\), \(\kappa\le 2h(1-1/q)\) and \(\tau\ge h\) prove \(hV\le2d l\tau\).

At three it suffices to prove \(V\le4d/3\). For \(r=1\) on four positions,
\(\|y-S_r^2 y\|^2\le2\|y-S_r y\|^2\), by expanding or the four Fourier modes. Thus \(\|y-S_r^2 y\|^2\le4A\), and \(x_{\max}\le1/3,\ \kappa y_i\le8/15\) give the assertion. For \(r\ge2\), let \(m=\max y_i\). A position of value \(u\) has next two positions in shift order summing to at least \(3u-3d\), since \(y_i\le x_i\). At the maximum both following positions are at least \(m-3d\). More precisely, writing their shortfalls from \(m\) as \(a,b\ge0\), we have \(a+b\le3d\). At the second following position the next two shortfalls sum to at most \(3b+3d\). The first five positions are distinct because \(\gcd(r,n)=1\). Therefore \(Y\ge5m-15d\), and in particular
\[
 x_{\max}Y\le Y(m+d)\le Y(Y+23d)/5
 \le Y(23-17Y)/30\le529/2040<5/18.
\]
Here the slightly looser bound uses \(d\le(1-Y)/6\). The preceding variance estimate is at most \(3\kappa x_{\max}dY\) since \(y_i\le x_{\max}\). This is less than \(4d/3\) for \(d>0\). The induction is complete.

## 5. BARRIER / KILLED · Flow variation fails arbitrarily close to tightness

### Theorem 6 · PROVED · Unbounded relative failure at every fixed cutoff

Start with two independent labels and repeatedly put the previous graph at label zero of a directed \((q+1)\)-cycle, using singleton blocks elsewhere. Denote this graph after \(k\) steps by \(D_k\), of order \(2+kq\). All nontrivial stages are strong, have girth greater than \(q\), and have positive equalizers on both sides. They satisfy \(B_{\rm mom}\ge0\) by Theorem 5. Nevertheless
\[
 \frac{hL}{2\delta}(1/l-1/(\mu+1))\longrightarrow+\infty,
 \qquad \delta\downarrow0.                                    \tag{16}
\]
In particular a one-sided search cannot use (FV) as a necessary condition even on fully compressed systems.

Here is the exact recurrence. Write \(n=q+1\), let \(d=P_{\rm child}-1\), and put
\[
 b=(I+qA_{\rm cycle})^{-1}e_0,\quad
 H_i=b_i-[i=0]=-\alpha(-1/q)^i,\quad
 \alpha=(1-(-1/q)^n)^{-1}.
\]
The expression follows from the cyclic row equations. With \(y=y_0\) the scale on the child, set \(D=yd\). The parent masses and scales are
\[
 y=\frac1{n(1+\alpha d)},\qquad x_i=1/n+Db_i,\qquad
 y_i=1/n+DH_i,\qquad d_{\rm parent}=D/n.
\]
They are positive for \(0\le d\le1\) by the displayed expressions. Reversal gives the same conclusion on the left. Since \(d\) starts at one and contracts by at least the factor \(1/n^2\), the successive \(d\)'s are summable.

The deviations of the block means from the parent mean are \(D r_i\) with \(r_i=H_{i-2}-H_i\) cyclically. In particular \(r_0>0\) and \(r_3=\alpha(1/q-1/q^3)>0\). Inside block zero each child's deviation is scaled by \(y\) before adding \(Dr_0\). Its positive part therefore contributes at least \(y^2 L_{\rm child}\). The singleton at position 3 adds \(q x_3 D r_3\). Divide by \(\delta_{\rm parent}=qD/n\) to obtain
\[
 \frac{L_{\rm parent}}{\delta_{\rm parent}}
 \ge ny\,\frac{L_{\rm child}}{\delta_{\rm child}}+n x_3 r_3 .
\]
Here \(nx_3\ge1\) and the infinite product of \(ny=(1+\alpha d)^{-1}\) is positive by summability. Iteration gives unbounded growth at least linear in depth. Since \(l\le\mu\to h\), the remaining factor in (16) is bounded below away from zero. All finite graph columns are already compressed since each diagonal is \(1/q\).

**Prime transfer.** For any fixed violating stage, multiply its matrix by \(\rho=(N-1)/N\) with \(N\equiv2\bmod q\). Equalizers scale by \(1/\rho\), \(R,c\) are unchanged, and heights shift by \(W(1/\rho-1)\). For sufficiently large \(N\) this retains the strict failure. Use type size \(N\), internal interval width \((N-2)/q\), and crossed offsets \(0,\ldots,N-2\) on every supported arc. Equivalently \(J=(N-1)(I+qA)\) and \(K'=J/(qN)\). These are exact integer incidences. [Turn 15, Theorem 1](dag_turn15_trackB.md) gives strong primeness, girth and exact pullback, including the weighted variation by summing identical copy deviations. For any prescribed depth with strict failure, \(N\) can be increased to retain half the ratio in (16) with added excess below the original excess. This proves the unbounded assertion on finite primes too.

For \(N=q10^{40}+2\) the lab certifies the following floors of \(10^6[2\delta-hL(1/l-1/(\mu+1))]/\delta\). In each row the floor agrees before and after the prime transfer. Both \(B_{\rm mom}\) and \(\Phi\) are strictly positive in each replay.

| \(q\) | depth | types | floor |
|---:|---:|---:|---:|
|3|6|20|−172525|
|4|8|34|−39943|
|5|10|52|−23729|
|6|12|74|−12658|

The failure comes from adding first absolute moments at successive scales. The within-block variance has an additional scale factor in (9) of Turn 18, which is why the induction in §4 controls it.

## 6. PROVED · Extending Theorem 2 to partial densities

### Theorem 7 · Continuous local sinks, with exceptions

At \(q=3\), sharp A3 holds for **every continuous system** whose nonempty off-diagonal out-neighborhoods have sinks. It suffices on a nontrivial terminal component that every row either has such a sink or satisfies
\[
 z_i-1\ge(3/4)\min(p_i,1/3).                                  \tag{17}
\]
Evaluate (17) in that component. In particular **order at most six** suffices at three, one order beyond Theorem 3. Indeed a shortest cycle through any vertex of a nontrivial strong component supplies both a predecessor and a gap at that vertex. The second step is a gap by minimality through that vertex and triangle exclusion. At order six every out-neighborhood then has at most three vertices and is acyclic.

**Proof.** Only this section uses \(t_i=\min(p_i,1/3)\), \(\alpha_i=R_{ii}\le p_i\), and the open support \(O_i\). Write \(r_i=z_i-1\). Omit rows satisfying (17) if desired. For each remaining row choose a sink \(j\) of \(O_i\). Define \(u_i=r_i-t_i+t_j\). The unused outgoing and incoming capacities are
\[
 D_i^+=\sum_{k\in O_i}(3p_k-R_{ik}),\qquad
 D_i^-=\sum_{k\in I_i}3p_k(1-K_{ki}).
\]
The support gap set is \(F_i\). Since \(O_j\subseteq F_i\), the precise formula is
\[
 u_i=3p_i-2\alpha_i-t_i+t_j-\alpha_j+
 D_i^++D_i^-+D_j^++3p(F_i\setminus O_j).                     \tag{18}
\]
The summand \(3p_j-R_{ij}\) can pay \((\alpha_j-t_j)_+\) and still leave \(3t_j-R_{ij}\), as \(R_{ij}\le\min(1,3p_j)\). All other outgoing capacities may likewise be truncated, keeping the extra capacity when needed. Consequently \(u_i\ge0\), \(r_i\ge t_i-t_j\), and \(l\ge2/3\) including the omitted rows.

**Subset bounds with truncation.** In a subset \(B\) of a chosen fiber, take the masses \(t_i\) in place of the former \(p_i\) in (7), and denote the new internal outmass and gap mass by \(m_i,g'_i\). The first bound in (7) still holds. Here are the details needed for the arc step. Set \(a_i=\alpha_i+\sum_{k\in O_i\cap B}R_{ik}\). On \(i\to k\) within \(B\), \(a_i-a_k\) equals the external outgoing transition mass of \(k\) minus that of \(i\). External exits of \(k\) are either exits of \(i\) or gaps of \(i\) outside \(O_j\). The first group uses capacities \(3t_\ell\) at common targets \(\ell\), including \(j\). The second is paid from the exterior part of the last term of (18). Retaining the full unused capacity on \(O_i\cap B\), we obtain
\[
 \begin{split}
 u_i&\ge 3g_i'+3p_i-2\alpha_i-t_i+
        a_i-a_k+3p(O_i\cap B)-\sum_{\ell\in O_i\cap B}R_{i\ell}\\
 &\ge3g_i'+t_i+3m_i-t_k-3m_k .
 \end{split}
\]
Indeed \(3p_i-\alpha_i-t_i\ge t_i\), and the excess \(3(p_k-t_k)\) in the internal outgoing capacity pays \((\alpha_k-t_k)_+\). Also \(u_i\ge3g_i'\). This proves all ingredients of the first bound in (7). Independently, retain the capacity at \(j\) and inside \(B\) in (18), and bound the total open transition mass by \(1-\alpha_i\). This gives
\[
 u_i\ge3g_i'+t_i+3m_i+3t_j-1 .
\]
Writing \(m=\sum_B t_i,\ t=t_j\), and summing yields the replacement for the second bound of (7),
\[
 \sum_B t_i(t_i+u_i)\ge\tfrac32 m^2+\tfrac12\sum_B t_i^2-(1-3t)m.             \tag{19}
\]

**Recovering the mass sign.** Let \(v\) be the pushforward of \(t_i\) over the selected tails only, and \(E\) the omitted set. If \(p_i>t_i\), then \(r_i\ge0\). Thus
\[
 3P(P-1)\ge\sum_i t_i r_i
 =\tfrac12\|t-v\|^2+\sum_j\big(\sum_{B_j}t_i u_i-D_j\big)
   +\sum_{i\in E}t_i(r_i-t_i/2)\ge0
\]
by the first bound of (7), with \(B_j\) the selected fibers and \(D_j\) their unordered pair mass. This allows the choice \(\lambda=1/W\) as in §2.

**Large mass.** For \(W\ge6\) use (4). For \(57/10\le W\le6\) call labels with \(z_i<4/5\) low. A low row is selected, \(t_j>1/5\), and \(R_{ij}>3/5\). Indeed (18) retains \(3t_j-R_{ij}\), so \(r_i\ge t_i+2t_j-R_{ij}\). Its head is high because \(r_j\ge t_j-1/3\), also valid if omitted. With \(B\) the low set, the incoming weights \(w_i c_i\) total at most \((13/3)w(B)\) on \(B\) and at least \((3/5)w(B)\) off \(B\). Hence
\[
 W^{-1}\sum w_i c_i/z_i\le3/2-\frac14\frac{3/5}{13/3+3/5}
 <28/19\le 2-3/W.
\]
The identity \(\sum w_i/z_i=(W+\sum w_i c_i/z_i)/(W-1)\) proves A3.

**Ordered costs at smaller mass.** Now \(1\le\mu\le37/10\). Use \(H,A_*\) from §2. Since \(H\ge0\) on \([0,\mu]\), \(\Phi=\sum p_iH(r_i)\ge\sum t_i H(r_i)\). At \(r\in[1/3,\mu]\) we have \(H(r)\ge A_*/3\) by concavity, as \(6\mu\ge(\mu+1)^2\). For an omitted row below \(1/3\), concavity and \(H(r)/A_*\ge2r-3r^2/(1+r)\) at \(r=3t_i/4\le1/4\) show \(H(r_i)\ge A_* t_i\). Thus no omitted label needs a fiber payment.

Apply §2 using \(x_i=t_i/t,\ y_i=(t_i+u_i)/t\) on the positive-cost selected tails. For \(t\le3/10\) the proof needs no change. For \(t>3/10\) use the following modified starred arguments in place of (9):
\[
 y_i^*=x_i+\kappa M_i+\tfrac14\min(x_i,M_i)
       +\frac{\beta}{x_i}[(M_i+x_i-r)_+-(M_i-r)_+],
 \qquad \beta=71/200,\quad r=23/50 .                           \tag{20}
\]
The first bound of (7) covers the terms before the increment. The sum before the increment on a prefix of mass \(X\) is at most \((12/17)X^2+(5/4-12/17)\sum x_i^2\). By (19) the actual sum is at least \(3X^2/2+\sum x_i^2/2-X/3\). Subtraction using \(\sum x_i^2\le X^2\) leaves at least \(3X^2/4-X/3\), covering \(\beta(X-r)\) above \(r\) by value and derivative at \(r\).

The inside-cutoff polynomial (10) now uses \(1/4\) instead of \(\gamma\) in \(s\). Its two nonzero coefficient counts are 20 and 16, with minima \(25/432,1/18\). If \(M+x>a=11/20,\ M\ge r\), then \(b=1+x-y_i^*\le1-\kappa r-\beta<0\). Otherwise \(M<r,\ M+x>a\), so
\[
 b\le B(M)=1-\kappa M-\tfrac14\min(M,a-M)-\beta(a-r)/(a-M).
\]
The last fraction uses the smallest admissible \(x=a-M\), since the decrement increases with \(x\). Both \(B(M)\) and \(P_*(M)\) decrease. On the 64 equal subintervals \([u,v]\) of \([0,r]\) the lab checks \(P_*(v)>B(u)_+^2\) exactly. This proves the same telescoping payment. The separate small-\(t\) part of §2 and the omitted-row estimate finish Theorem 7.

**PROVED · Restriction on a failing support.** A strong A3 violation at three needs at least seven labels and a sinkless off-diagonal out-neighborhood at a row with \(z_i<1+3t_i/4\). The corresponding finite graph test uses \(t_i=p_i\). The full-set mass obstruction is stronger in a different direction. In the mass calculation alone, the omitted-row threshold can be lowered to \(r_i\ge t_i/2\). Thus a strong mass failure needs a sinkless neighborhood below that threshold.

## 7. PROVED · The moment bound at the branching order for \(q\ge5\)

### Theorem 8

Every **strong** continuous system of order at most \(q+2\) at \(q\ge5\) satisfies \(B_{\rm mom}\ge0\). For a singleton use (4) or flatness. For cycles use Theorem 4. Use the split notation of §3 for the remaining case. As before \(\delta\ge3/2\) follows by (4).

For \(7\le q\le9\) the variation estimate in §3 gives a direct proof. Replace its \(C(v)\) by
\[
 C_2(v)=(q+1)h\,\frac{1+\mu-l_*}{l_*\mu},\qquad
 l_*=h-\min(E,v),\quad \mu=h+v/(q+1).
\]
This suffices by \(S\le(1+Q)L,\ \tau\ge\mu\). The quotient increases as \(l_*\) decreases and as \(\mu\) increases for \(l_*>1\). The lab checks \(C_2(b)[1/(q-1)+\max(f(a),f(b))]<2\) on intervals of length \(1/16\) up to \(3(q+1)/2\).

For \(q\ge10,\ 0\le v\le1\), bound \(M\le1+10v/99\), \(1/(q-1)\le1/9\) and
\[
 C_2(v)\le(11/8)(1+12v/11)/(1-v/8).
\]
The analogous 16 interval checks suffice. For \(v\ge1\) and \(\delta\le1\) use \(C_2\le(11/8)3(8/7)\) and \(f\le\max((1+10/99)^2/4,(1+10/9)^2/44)\). For \(1\le\delta\le3/2\) replace the 3 by \(7/2\) and use \(\max((1+10/9)^2/44,(1+5/3)^2/66)\). These follow from \(E\le1,\ E/h\le1/8\) and the endpoint argument in §3. The products after adding \(1/9\) to the bound for \(f\) are below two.

**Five and six.** Retain the incoming mass at position 1 in the correction. Put \(m=\omega-v/(q^2-1)\), so \(m\le x_i\le M\) by §3 and \(m>0\) throughout this range. The row of \(b\) has \(R_{b1}\ge x_1-D_1\), and \(R_{a1}\ge(1-M+A)_+\) by (11). Consequently
\[
 c_1\ge c_*=(m-A)_+\left(1-\frac{v}{qm}\right)_+
             +\frac{A(1-M+A)_+}{M}.                          \tag{21}
\]
Keeping the sign of the three correction terms sharpens the variance estimate to
\[
 S/v\le \frac{1+Q}{q-1}+\frac A v(M-A)
       [1+Q-(1-1/q)c_*].                                    \tag{22}
\]
Indeed \(S=\sum_i(1-c_i)(d'_i+e_i)\). The baseline has zero sum and positive variation at most \(v/(q-1)\). After dividing the correction by \(A\), it equals
\[
 (a_0-R_{aa})(c_1-c_a)+R_{ab}(c_b-c_1).
\]
If \(a_0<R_{aa}\), this is at most \((B+A/q)(1+Q-c_1)\). Otherwise it is at most \((B/q)c_1+B(1+Q-c_1)\). Use \(B+A/q\le M-A\) and (21) to prove (22).

For reproducibility the exact rectangle test in **split_moments** is as follows. Use \([a,b]\) for \(v\), \([r,s]\) for \(A/v\), starting with \([0,3(q+1)/2]\times[0,1]\). Write \(n=q+1,\ A_-=ar,\ A_+=bs\), use \(M=M(b),m=m(b)\), and discard if \(M<A_-\). Set
\[
 \begin{split}
 c_-&=(m-A_+)_+(1-b/(qm))_++A_-(1-M+A_-)_+/M,\\
 Q_+&=\min(E+b/n,\ b/(q-1)+(1-1/q)A_+),\\
 l_-&=\max(h-E,h+a/n-Q_+),\\
 C_+&=(h-2a l_-/[n(q+b/n)Q_+])_+,\\
 S_+&=(1+Q_+)/(q-1)+s(M-A_-)[1+Q_+-(1-1/q)c_-].
 \end{split}
\]
These bounds follow from (11), the incoming bound of §3, and (21)–(22). If \(n C_+S_+<2l_-(h+a/n)\), (5) holds on the whole box. Otherwise bisect, alternating coordinates starting with \(v\). Flat height needs no division by \(Q\). The rational recursion finishes with 442 leaves at depth at most 15 for five and 93 leaves at depth at most 11 for six. The finite cover proves the continuum sign.

**OPEN.** The branching moment sign at three and four and preservation under adjoining arbitrary initial components are separate questions from the sharp A3 sign.

## 8. PROVED · Fixed-cutoff A2 at a nondegenerate tight limit

### Theorem 9

For each fixed \(q\), A2 is positive definite at all sufficiently small **positive** excesses on strong systems of order at most \(q+2\). More generally the following limit criterion works with multiple vanishing labels.

Write \(\mathcal H=\operatorname{sym}(\operatorname{diag}(w)(\operatorname{diag}z-hR))\). Consider a sequence at fixed order, \(\delta\downarrow0\), with convergent matrices and weights. Let \(U\) be the surviving positive-mass labels and \(B\) the rest. Suppose the limiting principal matrix \(K_0\) on \(U\) is invertible, strong and has
\[
 K_0 w^0=K_0^T w^0=\mathbf1,\qquad \sum w^0=q,\qquad K_{UU}\le K_0
\]
eventually, where \(w^0\) denotes the limiting weights there. Suppose each vanishing label has
\[
 \xi_j=1-\lim\sum_{i\in U}w_i^0 K_{ij}>0 .
\]
Then \(\mathcal H\) is eventually positive definite. More precisely, fix the unweighted mean on the old labels to be one. The minimum energy with that constraint satisfies
\[
 \liminf\frac{\min v^T\mathcal H v}{\delta}\ge q-\frac{q^2}{4(h+1)}>0 .       \tag{23}
\]

**Proof.** Multiply the surviving row equations by \(w^0\) and subtract the limiting identity. The exact budget is
\[
 \delta=(w^0)^T(K_0-K_{UU})w_U+
          \sum_{j\in B}w_j(1-\sum_{i\in U} w_i^0 K_{ij}).
\]
Thus \(\sum_B w_j=O(\delta)\), every surviving cell changes by \(O(\delta)\), and \(w_U-w^0=O(\delta)\) by invertibility. In particular \(\sum_B w_j\xi_j\le\delta+o(\delta)\).

Write the test vector as \(\mathbf1\) plus a mean-zero vector on \(U\) and independent changes \(t_j/\sqrt{w_j}\) on \(B\). On these change coordinates the quadratic matrix tends to the direct sum of the mean-zero restriction of the balanced core Laplacian and the diagonal \(h+\xi_j\). The former is positive definite by connectivity. Indeed at the limit its flow \(w_i^0 R_{ik}\) has matching margins, giving energy \((h/2)\sum w_i^0 R_{ik}(v_i-v_k)^2\). Mixed entries with disappearing labels tend to zero by the factors \(\sqrt{w_j}\). This proves strict positivity on the change space for all sufficiently late terms.

The constant term is \(W\delta\), and \((\mathcal H\mathbf1)_i=w_i[\delta+q(1-c_i)/2]\). The linear coefficient divided by two is \(O(\delta)\) on the surviving change space and \(\sqrt{w_j}(q\xi_j/2+o(1))\) elsewhere. Completing the square using continuity of the inverse on this positive definite space gives
\[
 \min v^T\mathcal H v=W\delta-\frac{q^2}{4}\sum_{j\in B}
 \frac{w_j\xi_j^2}{h+\xi_j}+o(\delta).
\]
Now \(\xi_j\le1\), so the subtracted sum before the factor is at most \((\delta+o(\delta))/(h+1)\). This proves (23), and homogeneity gives positive definiteness.

For the small-order consequence take a convergent subsequence of any proposed sequence of failures and fix the support up to relabeling. A singleton with \(Kw=1\) is immediate. On an ordinary cycle \(n\le(q+1)W/q\) by the nonnegative slacks of §4, so only \(n=q+1\) is possible in the limit. Its weights tend to \(\omega\) and every used cell tends to its cap. In the split case \(A\le(q+1)\delta\) and every \(x_i\to\omega\). The surviving rows force every entry on the remaining cycle and every diagonal to its cap, by equality of the maximal row scores at \(\omega\). That limiting matrix is invertible by the cyclic recurrence, balanced and strong. Only the predecessor at \(q\) can enter the missing label \(a\), hence \(\xi_a\ge1-\omega>0\). The criterion applies in both cases. This sequential contradiction establishes the fixed-cutoff neighborhood without choosing an approximate target constant.

**OPEN.** Theorem 9 does not cover growing order at fixed cutoff, or all possible limiting cores. In particular a vanishing label with neutral incoming mass can escape the linear budget. The unbounded-cutoff A2 counterexample in Turn 18 is consistent with this theorem.

## 9. PROVED · Two cut certificates without four-cycle markings

At three return to an actual finite strong graph, \(x=3p\), and use \(x\)-masses in this section. For an arbitrary subset \(S\) put
\[
 G_i=x(F_i),\quad d_i=x(O_i\cap S),\quad e_i=x(O_i\setminus S),\qquad
 9C(S)=\sum_S x_i(G_i-d_i).
\]
Thus the coefficient of an internal unordered gap in \(C(S)\) in original units is two. The test is exactly [Turn 16, (36)](dag_turn16_uhp_datg.md) at three, by \(b_i=p(F_i)-p(O_i)\) and the outgoing arc capacity across the cut.

### Theorem 10 · PROVED · Fiber and exterior tests

Omit a set \(B\subseteq S\) containing all internal sinks and all vertices with a nonempty sinkless internal out-neighborhood. At every other vertex choose any sink \(j=\sigma i\) of \(O_i\cap S\). Put \(D_j=\sigma^{-1}(j),\ v_j=x(D_j)\), \(f_j\) the unordered gap mass in \(D_j\), and \(d'_j=f_j+e_x(D_j,D_j)\) its total unordered distinct-pair mass. For \(i\in D_j\), define
\[
 u_i=x((F_i\cap S)\setminus O_j),\qquad
 k_i=e_i-e_j+x(F_i\setminus S)\ge0 .
\]
The latter is the mass of the exterior exits and gaps of \(i\) outside \(O_j\), by triangle exclusion. Direct subtraction of the row equations gives \(G_i-d_i=u_i+k_i+(x_i-x_j)/3\). Consequently
\[
 \begin{split}
 Z&=\tfrac12\|x_S-v\|^2+\sum_B x_i[3(G_i-d_i)-x_i/2],\\
 27 C(S)&=Z+\sum_j Q_j,\qquad
 Q_j=3\sum_{D_j}x_i(u_i+k_i)-d'_j .                           \tag{24}
 \end{split}
\]
Here \(x_S\) has zero coordinates off \(S\). One may omit any already paid row \(G_i-d_i\ge x_i/6\). Actual internal sinks satisfy this strictly by \(G_i\ge8/13+5x_i/39\), Turn 15, Lemma 5.

For each nonempty \(D_j\) the following two lower bounds can be maximized **separately**. Every arc sum below is inside \(D_j\). Put \(m_i=x(O_i\cap D_j),\ g_i=x(F_i\cap D_j), a_i=x_i+3m_i,\ \omega_i=x(O_i\cap O_j\setminus S)\). Then
\[
 \begin{split}
 Q_j&\ge 5 f_j+3\sum_{D_j} x_i k_i+
                    \sum_{i\to r}x_r(3v_i-x_i),              \tag{25}\\
 v_j Q_j&\ge\mathcal R_j+
  3\sum_{i\to r}x_r[(v_j-m_r)v_i+x_i(e_i-\omega_r)],          \tag{26}\\
 \mathcal R_j&=6v_j f_j-v_j d'_j+\sum_{i\to r}x_i x_r(a_i-a_r)
                   \ge\sum_{i\to r}x_i x_r^2 .
 \end{split}
\]
The cubic lower bound is the nonnegative triple expansion in [Turn 15, (22)](dag_turn15_trackB.md), with the indicated repeated-label terms retained.

**Proof.** If \(i\to r\) inside \(D_j\), every \(s\in D_i\) is a gap of \(r\). Indeed \(s\to i\to r\), the sink choice at \(s\) forbids \(s\to r\), and a triangle forbids \(r\to s\). Also \(j\not\to s\) because \(s\to i\to j\). Thus the ordered pair \((r,s)\) is counted in \(u_r-g_r\). Distinct payments do not collide since \(s\) determines \(i\). Both ends of within-fiber gaps count in the \(g\) terms. This proves (25) and
\(u_r-g_r\ge\sum_{i\to r}v_i\). These slots remain available in the presence of opposite selected two-paths.

For an internal arc \(i\to r\),
\[
 (a_i-a_r)/3\le u_i-g_i+k_i+\omega_r-e_i .
\]
To see this, count exits of \(r\) outside the fiber minus those of \(i\). Among labels in \(S\), the exits of \(r\) missed by \(i\) occur in \(u_i-g_i\), because \(r\) also chooses \(j\). In the exterior, those exits of \(r\) in \(O_j\) have mass \(\omega_r\), and the rest lie among the exits or gaps of \(i\) outside \(O_j\), of mass \(k_i\). Subtract \(e_i\). Substitute this inequality into the cubic. The unused row terms are \(3\sum x_r(v_j-m_r)(u_r-g_r+k_r)\). Apply the ordered-pair estimate to them and drop the nonnegative \(k_r\) part. This proves (26).

**Consequences.** With \(Z\ge0\) it suffices in each fiber that either every internal tail have \(v_i\ge x_i/3\), or every internal arc satisfy
\[
 \omega_r-e_i\le x_r/3+(v_j-m_r)v_i/x_i .                     \tag{27}
\]
In particular arbitrary interlocking four-cycles are allowed when each chosen sink also has no exterior exits in common with its tail, or when exterior exit mass is nonincreasing along internal fiber arcs. The second test also works if no crossing diamond is present. Such a diamond has \(i\to r,i\to j,r\to j,r\to z,j\to z\) with \(z\notin S\) and \(i,z\) a gap. The mass of such missed exterior labels is at least \(\omega_r-e_i\).

For a negative local-sink cut omit all rows with \(G_i-d_i\ge x_i/6\). Then \(Z\ge0\). For **every** remaining choice of selectors, some single fiber must fail both lower bounds. In it some internal tail satisfies \(v_i<x_i/3\), and some possibly different internal arc violates (27). On the latter arc its head \(r\) is active, hence
\[
 x_r/3<e_r<1-x_r/6-G_r\le (30-23x_r)/78,\qquad x_r<30/49 .
\]
In addition \(x_j>x_r/2+3v_i\) since \(u_r\ge v_i\) and \(3(G_r-d_r)<x_r/2\). This locates both an interior deficit and an exterior structure that an interlocking configuration alone does not supply.

### PROVED · A first sinkless case, with the exterior correction

Suppose \(i\) is omitted, \(T=O_i\cap S\ne\varnothing\), and put
\[
 t_i^*=\min_{r\in T}[x_r+3x(O_r\cap T)].
\]
Every exit of \(r\) outside \(T\) is either a gap of \(i\) or an exterior exit of \(i\). Hence \(G_i\ge1-e_i-t_i^*/3\) and
\[
 3(G_i-d_i)\ge x_i-t_i^*.                                    \tag{28}
\]
Subtracting \(e_i\) is necessary for a partial cut. The row together with its own square in (24) is paid if
\[
 (x_i-v_i)^2/2+x_i(x_i/2-t_i^*)\ge0 .                         \tag{29}
\]
This works simultaneously for any number of omitted exceptions, provided the selected fibers pass (25) or (26). If \(T\) is a chordless four-cycle of mass \(t\), averaging its four internal scores gives \(t_i^*\le t\). In particular \(t\le x_i/2\) suffices without a condition on \(v_i\), and \(t\le x_i\) suffices when \(v_i=0\) or \(v_i\ge2x_i\). Independently \(d_i\le8/13+5x_i/39-x_i/6\) suffices by the gap floor. For \(S=V\) there is no exterior defect at all in (26). For example, a single exceptional four-cycle out-neighborhood with \(x_i\ge3/4\) and a sink choice elsewhere avoiding \(i\) is covered, since \(t=1-x_i/3\le x_i\). With just one omitted vertex \(i\), the remaining squares also contribute at least \(v_i^2/[2(|S|-1)]\) by Cauchy and \(\sum v=x(S)-x_i\).

### PROVED · SNC and a smallest negative cut

Let \(Y\) be any nonempty subset of the strictly negative rows of a proposed cut and put \(\ell_i=d_i-G_i\). Weighted SNC on \(Y\), [Turn 16, (37)](dag_turn16_uhp_datg.md), gives an \(i\in Y\) with
\[
 x(O_i\cap(S\setminus Y))\ge\ell_i+x(F_i\setminus Y)+u_Y^x(i), \tag{30}
\]
where \(u_Y^x(i)\) is internal gap mass missed by internal two-paths. Repeatedly remove such a row. Each removal has certified outgoing capacity to the earlier removals or the nonnegative rows. The chosen directed links are acyclic in this order. Incoming capacity at the recipients still has to be controlled to add these payments.

If \(S\) is inclusion-minimal negative, the cost difference on deleting any \(i\) forces \(G_i-d_i<x(I_i\cap S)\). Applying SNC on \(S\) itself therefore gives a witness with
\(x(I_i\cap S)>x(F_i\setminus S)+u_S^x(i)\). Thus the deletion obstruction persists even at a nonnegative row. Equations (24)–(29) are simultaneous bounds that use the assigned heads rather than the existence of one row. For a single sinkless exception and all other nonempty neighborhoods admitting sinks, omit the exception and all already paid rows. Either its contribution including its square is negative, requiring failure of (29), or the same simultaneous fiber obstructions described after (27) are necessary.

**OPEN.** These results do not eliminate all local-sink cut countermodels. The residual crossing diamonds can coexist with a poorly supplied tail. Nor do they settle a single arbitrary sinkless neighborhood. The full-set sharp A3 theorem does not establish each proper cut.

## 10. PROVED · Computational certificates and scope

Run in this directory with the specified offline environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn21_trackB_lab.py
~~~

The lab imports the existing in-memory graph constructors, rational linear solver, integer comparison witnesses and exact cut solver from Turns 15 and 18. Its own search imposes **no left constraint**. The recorded run exited zero.

### 10.1. PROVED · A negative-left version of the flow obstruction

For an independent check on the other side of the left-sign boundary, replace the two independent initial labels of §5 by a cycle of length \(q+1\) and one source pointing only to cycle label zero. The initial right weights are all \(\omega=q/(q+1)\). On the left the source weight is \(q\), and the predecessor of zero has weight \(\omega-q\alpha<0\) by the transposed cycle inverse of §5. The left and right total masses still agree. Substitution scales the child left weights by the positive left block factor, so this sign persists. Apply the same \(N=q10^{40}+2\) partial-incidence lift. The lab solves both margins and verifies the strict failure, sharp A3 and the positive moment bound on each row of the following table, before and after lifting. Again the integer shown is the common floor of the normalized flow margin times \(10^6\).

| \(q\) | depth | types | floor |
|---:|---:|---:|---:|
|3|5|20|−66995|
|4|8|38|−198692|
|5|10|57|−163658|

The prime realization uses only invertibility, the support and the integer incidences. A negative left entry is allowed in this one-sided experiment. The separate positive-left construction of §5 shows that imposing both signs cannot rescue (FV).

### 10.2. PROVED · The compressed replay

The 87 starts include the Turn 18 supports, the split transports, long chains and multilevel wraps, additional split cycles, one- and two-block substitutions, and wider intervals. The search uses stochastic rows directly. For every proposal \(R\) set
\[
 w_j=\max(qR_{jj},\max_{i\ne j}R_{ij}),\qquad K_{ij}=R_{ij}/w_j.
\]
This keeps \(Kw=\mathbf1\) and saturates each column. The Turn 18 monotonicity theorem applies to A3, \(M\), A1 and the powers. I use compression as a search domain for the other signs, without claiming monotonicity for them. Moves include within-row transfers, caps, refilling a row in random order, and asymmetric joint perturbations. There are 65 rounds of 18 proposals per objective, with seed 21777. Floating-point rankings only select candidates. Each selected stochastic row is rebuilt from positive integer proportions at scale \(10^{10}\), then **recompressed exactly**. Thus the sign is reported on the rational endpoint, without a continuity assumption about Green boundary ties.

| cutoff | 3 | 4 | 5 | 6 | 7 | 8 | total |
|---:|---:|---:|---:|---:|---:|---:|---:|
| objective endpoints |252|192|97|84|28|42|695|

There were **529 with a negative left entry**, 166 with strictly positive left law, and no zero minimum left entry. These are objective endpoints, with possible repetitions. All 695 passed the moment, A3, A1, stationary, scalar Green and cut checks. All 252 third-step checks at three passed. A2 passed on the 444 endpoints at three and four and the 48 deliberately small-excess endpoints at five. There were 93 small-excess endpoints over all cutoffs with \(0\le\delta<51/10000\). The search penalizes an empty Green boundary. There were 215 nonempty low boundaries in the exact replay. The 695 endpoints also passed (FV), showing why the separate depth construction matters.

* For spectral signs the code verifies positive rational comparison vectors with strictly positive image under \(N_z=\operatorname{diag}z-hR\) or \(\mathcal H\). These are Z-matrices, so positive diagonal scaling gives the M-matrix certificate, and in the symmetric case positive definiteness. For \(M\) the code certifies \(z-h+Ru-u>0\) for a rational \(u\) or solves stationary balance exactly. Scalar Green uses an exact high-block solve. The cut solver certifies an integer feasible flow and matching cut after clearing denominators, as in Turn 18, (24).
* The split limit tests use \(A=10^{-3},10^{-7},10^{-13}\), \(R_{qa}/A=1,1/2,1/10\) at \(q=3,4,5,6,8\). They put \(D_0=A-R_{qa},D_1=A/q\), all other \(D_i=0\), with saturated diagonals. The 45 rational checks verify \(\delta=A(1-\omega K_{qa})\), positive definiteness and the moment sign. These are independent of the search counts.
* The lab separately checks the fiber bounds on five finite and 80 partial systems. It verifies (24)–(26), (28) and the SNC deletion order on every nonempty subset of the directed four-cycle, the width-two seven-cycle, base10, the two-step wrap of §5, and a four-cycle with one position replaced by a four-cycle. The better of two omission policies, maximizing (25) and (26) fiber by fiber, certifies all 1,547 subsets. Sixteen have a nonempty sinkless internal out-neighborhood. The two policies omit either only mandatory exceptions or also every row already paying its own term in (24).

**OPEN · Exact boundary of these results.** The finite checks establish the listed signs at the replayed points. The polynomial and interval certificates in §§2–7 apply to their entire stated domains. A strong counterexample to sharp A3 at three needs a sinkless low row as in Theorem 7. A general strong branching failure at other cutoffs needs at least \(q+3\) labels. A fixed-cutoff sequence violating A2 near one must avoid Theorem 9's limit assumptions on every convergent fixed-order subsequence. None of these necessary conditions excludes all remaining configurations. Universal sharp A3, the moment sign, \(M\), A1, scalar Green, the third step at three and arbitrary cuts remain unresolved.
