# Relations, returns and the directed CH game

**Directed Algebraic & Topological Graph Theory · Pillar 68**  
*Operadic resolutions, higher products and deformations at every cutoff*

## Abstract

For a finite digraph of directed girth greater than \(q\), two ways of killing words of length \(N=q+1\) lead to different resolutions. Killing just the returns gives an \(N\)-Koszul algebra exactly when distinct \(N\)-cycles share no arrow. Its first impure syzygy records a gap between overlapping returns. Killing every word gives a pure resolution whose minimal multiplication has one higher arity. We compute that operation on all inputs, identify the actual Massey sets and describe substitution on words, cochains and operadic bar homology. The linearized substitution operad is Koszul in its generator weight.

We exhibit an obstruction plane for associative deformations of every tight interval of width at least two, although the same intervals admit no arrow additions. For the weighted Caccetta–Häggkvist inequality we develop tests using ranks of cuts in return relations, tilted minors of the higher multiplication, and marginal dimensions of adjacent syzygies. We determine equality and give strong prime separations from four earlier methods. Finally a four-entry switch preserves both marginal walk sequences, all traces and the scalar walk Betti tables while changing equality to strict inequality. Three erased incidences can always be recovered given the marginals.

### Guide to the results

| Question | Main result |
|---|---|
| Which relations give a pure resolution? | Theorems 2.1–2.3 and the substitution test (2.7) |
| What survives the operadic bar differential? | Theorem 3.1 and Corollary 3.2 |
| Which higher products are intrinsic? | Theorems 4.1–4.2 for Yoneda and Theorem 5.1 for path cochains |
| What can deform? | Theorems 6.1–6.2 and Proposition 6.3 |
| Which data imply the weighted inequality? | Theorems 7.1–7.3, with separations in §8 |
| How much of a Betti table recovers the game? | Theorems 9.1–9.2 |

## 1. Conventions and scope

Fix any integer \(q\ge2\). Every graph is finite, nonempty, simple and directed. It satisfies \(\mathrm{QFree}(q)\), meaning that there is no closed directed walk of length \(1,\ldots,q\). In particular there are no loops or digons. A shortest positive return is simple, since any internal repetition cuts out a shorter one. Write \(n=|V|\), \(A_{xy}=[x\to y]\), \(O(x)\) and \(I(x)\) for the open out- and in-neighborhoods. A module is a vertex subset seen uniformly in both directions from outside. Prime means that every proper module has at most one member. Normality refers to \(AA^t=A^tA\). The tight interval \(I(qd+1,d)\), \(d\ge1\), has steps \(1,\ldots,d\) modulo \(qd+1\). Its short walks advance by at most \(qd\).

On the probability simplex \(\Delta_V\) put
\[
 M=I+qA,\qquad v_q(D)=\max_{w\in\Delta_V}\min_x(Mw)_x
              =\min_{p\in\Delta_V}\max_y(M^tp)_y .                 \tag{1.1}
\]
Indeed the convex hull of columns is disjoint from the open orthant strictly above the maximum level. A separating normal is nonnegative by unboundedness of the orthant, hence normalizable to a probability. This gives the second optimization, with the reverse bound by pairing. Compactness gives attainment. Weighted CH is \(v_q(D)\le1\). Taking the uniform input gives the literal conclusion \(n\ge1+q\delta^+\). All certificates below test the weighted statement, including inputs with zeros.

**Lemma 1.1 (support).** Both \(M\) and \(M^t\) are invertible, and every coordinate of \(M^{-1}\mathbf1,M^{-t}\mathbf1\) is nonzero. If a positive probability \(p\) has \(M^tp\le\mathbf1\) and \(v=1\), both optimal laws are unique and positive, and both score vectors are identically one.

*Proof.* The determinant and every numerator in the adjugate formulas are 1 modulo \(q\). If \(Mw\ge\mathbf1\), pairing forces equality in every row by positivity of \(p\). Thus \(w=M^{-1}\mathbf1>0\), and pairing with any optimal dual forces all columns to bind as well. \(\square\)

Use \(k=\mathbb Q\), \(S=\prod_{x\in V}k e_x\), \(U_i\) the \(S\)-bimodule of length-\(i\) walks and \(J\) the arrow ideal of \(kD=T_S U_1\). Words multiply in traversal order. We use right vertex simples. Write \(N=q+1\) throughout. The coefficient object often written \(k\) for a connected algebra must here be \(S=\bigoplus_x S_x\). A single vertex augmentation takes just its corresponding corner. All tables give both corners and totals. Internal degree in Ext denotes **positive input length**, so graded Hom shifts may carry the opposite sign. We write dual paths in the original reading order, transposing corners for the literal bimodule dual. Formality means equivalence of the cochain algebra to its cohomology with only the binary product, in the strictly unital \(A_\infty\) sense.

The baseline walk resolution and degree-one Hochschild count are from [Pillar 3, §4](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md). Graph substitution is from [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). The path-category relations of [Pillar 32](../astra_datg32_derived_directed_sheaves_and_categorified_allq/report.md) and the rooted orders of [Pillar 34](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md) identify some paths or record comparisons. Here individual words matter. We include the arguments needed to specify the enhancements. No priority claim is intended for the general homological machinery.

## 2. Two truncations and their exact bigraded tables

### 2.1. A finite matrix for all degrees

Let \(R\) be a set of words of a fixed length \(r\ge2\), and \(B=kD/(R)\). Of particular interest are
\[
 T_r=kD/J^r,\qquad Z_N=kD/(\text{all closed words of length }N).
                                                                    \tag{2.1}
\]
Call a word clean if it has no factor in \(R\). A clean word basis follows by expanding the two-sided ideal in the path basis. The \(r\)-homogeneous dual \(B^!\) is the tensor algebra on reversed dual arrows modulo \(R^\perp\). Every length-\(r\) window of a dual word must read, on reversal, in \(R\), since complementary basis words span the annihilator. In particular \(T_r^!\) is free, the free quadratic path algebra has dual \(T_2\) on the opposite graph, and a dual word for \(Z_N\) of length at least \(N\) goes periodically around one \(N\)-cycle. Indeed adjacent closed windows repeat the outgoing arrow after \(N\) steps. Its corner counts at length \(j\ge N\) count based \(N\)-cycles with the prescribed ends after \(j\) periodic steps. Shorter degrees are unrestricted.

For a quadratic incidence example use the cover graph of a graded order whose saturated chains in each interval are connected by diamond moves. Quotient by differences of parallel length-two paths. Equality of parallel saturated chains follows by those moves, giving its incidence algebra. In each parallel two-step space the annihilator is the line of the sum of all dual paths, also for a unique path. One infinite class consists of a sequence of nonempty antichains, every earlier rank below every later one. Chains can change one interior choice at a time. The corners of Tor between distinct comparable vertices at rank distance \(j\) are concentrated in homological and internal degree \(j\), of dimension
\[
                     \prod_{\ell\ {\rm strictly\ between}} (h_\ell-1),
                                                                    \tag{2.2}
\]
where \(h_\ell\) are the rank sizes. Indeed normalized bar chains between these endpoints are strict strings with the two ends fixed. Removing an internal element is the differential with alternating signs. They are the shifted augmented chains of the join of the intervening antichains, equivalently the tensor of the two-term augmentations \(k^{h_\ell}\to k\) with the endpoint shift. Splitting each into a contractible pair and the kernel proves (2.2), including the empty product. The diagonal is \(S\), incomparable corners vanish. In any graded order the same argument gives reduced homology in degree \(i-2\) of the open interval for \(\operatorname{Tor}_{i,j}\), \(j\) its rank distance. Concentration there in degree \(j-2\) for every interval is exactly Koszulness. This formula applies without the diamond hypothesis, though the quadratic presentation need then not suffice.

**Theorem 2.1 (continuation matrix).** Index states by clean nonempty words \(a\) of length below \(r\). Draw \(a\rightsquigarrow b\) if the words compose, \(ab\) is unclean and \(ab'\) is clean for every proper prefix \(b'\) of \(b\). Use matrices
\[
 L_{xa}(t)=[|a|=1,\ s(a)=x]t,\quad
 K_{ab}(t)=[a\rightsquigarrow b]t^{|b|},\qquad R'_{ay}=[t(a)=y],\tag{2.2a}
\]
where \(s(a),t(a)\) denote source and terminal vertex. The endpoint Poincaré series for Tor and Ext in our reading order is
\[
 \mathcal P_B(u,t)=I+uL(t)(I-uK(t))^{-1}R'.
 \tag{2.3}
\]
In a corner \(x,y\), the coefficient of \(u^it^j\) gives a basis indexed by the state sequences in the expansion. Their concatenated words determine the sequences uniquely.

*Proof.* Start each right resolution with \(e_xB\). A new summand is a copy of \(e_{t(a)}B\) for each state appended, shifted by total length. The map forgets the last state \(a\) and multiplies the coefficient on the left by \(a\). At the first step the arrows generate the augmentation kernel. Thereafter the minimal right annihilators of a last state are exactly the indicated clean prefixes \(b\). They have length at most \(r-1\) because the first forbidden window must cross the join. Distinct minimal prefixes are incomparable, so surviving images of basis vectors in a fixed summand are distinct. Each killed coefficient has a unique minimal killing prefix. This proves exactness and greedy uniqueness. The maps land in the positive ideal and vanish on reduction to \(S\). Tensor and Hom give (2.3). No assumption about nilpotence of the positive ideal is needed. \(\square\)

To compute the Hilbert series of \(B\) start with an empty state at each vertex, append one arrow at a time, discard forbidden extensions and remember the final at most \(r-1\) arrows. If \(C\) counts these transitions, \(E\) selects the empty states and \(F\) records ends, the matrix is \(E(I-tC)^{-1}F\), by unique reading. Interchanging forbidden and allowed windows computes the dual after reversal.

For \(T_r\) the states alternate in lengths \(1,r-1\). Put \(\nu_r(2a)=ra,\ \nu_r(2a+1)=ra+1\). We recover the walk count of Pillar 3 as
\[
 H_{T_r}=\sum_{j<r}t^jA^j,\qquad
 \mathcal P_{T_r}=(I+utA)(I-u^2t^r A^r)^{-1},\qquad
 H_{T_r}\mathcal P_{T_r}(-1,t)=I.                                 \tag{2.4}
\]
For the free algebra only \(I+utA\) remains in the Poincaré series. Every quadratic monomial quotient is Koszul since all states have length one. Following [Berger’s homogeneous degree convention](https://www.sciencedirect.com/science/article/pii/S0021869300987039), call the table \(r\)-Koszul if it is supported at \(j=\nu_r(i)\). All walk truncations have this property.

### 2.2. A sharp criterion for killing only returns

**Theorem 2.2.** \(Z_N\) is \(N\)-Koszul if and only if each arrow belongs to at most one directed \(N\)-cycle, counted up to rotation. Equivalently
\[
                    (A^q)_{yx}\le1\quad(x\to y).                    \tag{2.5}
\]
In the pure case the terms of (2.3) from degree two on are the periodic words of lengths \(\nu_N(i)\) in the dual description. For every graph the degree-three basis in internal degree \(N+s\), \(1\le s<N\), consists precisely of words with closed \(N\)-windows at offsets \(0,s\) and none strictly between.

*Proof.* The last statement follows from the first killing prefix after a relation, which uses the last \(N-1\) arrows of that relation. If two distinct cycles share an arrow, concatenate them overlapping in that arrow. The first and last windows are closed. If all intermediate windows were closed, the whole word would be periodic and the cycles equal. Two consecutive closed windows in the list of closed offsets therefore have a gap \(s>1\). Restricting to this subword produces an impure third generator. Conversely if cycles are arrow-disjoint, overlapping closed windows follow the same cycle, since they share an arrow. After a relation the next minimal continuation has length one, then its unique possible completion has length \(N-1\), and this repeats. All these continuations exist by periodicity. Short-return exclusion identifies the paths counted in (2.5) with the cycles through that arrow. \(\square\)

On \(I(qd+1,d)\) a closed \(N\)-word has precisely one wrap and total deficit \(d-1\) from all steps \(d\). The number through a fixed step \(s\) is \(\binom{q+s-2}{q-1}\), by distributing the remaining deficit \(s-1\) in \(q\) slots. Thus purity holds exactly at width one. Condition (2.5) also decides purity for every prime.

### 2.3. Substitution with endpoints

Let \(X=B[H_i]\) replace each outer arrow by the complete directed join. A closed word crossing blocks compresses cyclically to a positive closed word of no greater length, proving freeness. Relations are decided at the first separating node of the leaves, so substitution is associative and equivariant, with the singleton as unit. Put \(P_{xi}=[x\in H_i]\), \(C=\operatorname{diag}(A_{H_i})\), \(U=(I-tC)^{-1}\), \(F=P^tUP\), and \(B_0=A_B\). Then
\[
 \begin{aligned}
 A_X&=C+PB_0P^t,\\
 (I-tA_X)^{-1}&=U+UtPB_0(I-tFB_0)^{-1}P^tU .                     \tag{2.6}
 \end{aligned}
\]
Indeed split at every crossing, including empty internal runs. Coefficient extraction at \(\nu_r(i)\) with weight \(u^it^{\nu_r(i)}\) in (2.6) gives the exact two-variable law (2.4), also on bar cohomology by retaining actual runs. Totals are obtained by summing entries.

A closed \(N\)-window is either internal or consists entirely of crossings above a closed \(N\)-window of \(B\). For a cross arrow \(x_i\to y_j\) the multiplicity in (2.5) is therefore
\[
 \sum_{\substack{C'\ {\rm an}\ N\text{-cycle of }B\\i\to j\ {\rm in}\ C'}}
                    \ \prod_{h\in C'\setminus\{i,j\}} |H_h|.       \tag{2.7}
\]
Consequently \(Z_N(X)\) is pure precisely when the children and base are pure and **every** child on a base \(N\)-cycle is a singleton. To see necessity test an edge of that cycle avoiding the given child. For the full table even when this fails, form states of length below \(N\) by the runs in (2.6). At an append test the internal relation in the child, or, for \(N\) crossings, base closure and equality of the two actual end vertices. All mixed windows pass. Applying the first-failure rule of (2.3) computes every corner.

### 2.4. A nonmonomial quadratic algebra

Define \(Q(D)\) by killing the sum of all length-two paths between each ordered pair of distinct vertices \(x,z\) with \(x\not\to z\), where a reverse arrow does not exempt the pair. As §5 will show, this is the underlying graded algebra of directed path cochains before applying the differential. In the dual, every two-step word parallel to an arrow is zero, and any two words across a missing jump agree. Indeed these are the orthogonal spaces to zero and to the sum line in each parallel space. There are no length-two loops.

**Theorem 2.3 (quadratic table).** In \(U_j,\ j\ge2\), let \(W_t\) insert the subspace of defining relations at arrow positions \(t,t+1\) with all possible contexts, \(1\le t<j\). For \(1\le i\le j\) put
\[
 C_{i,j}=\bigoplus_{\substack{L\subseteq\{1,\ldots,j-1\}\\ |L|=i-1}}
                  U_j\big/\sum_{t\notin L}W_t.                     \tag{2.8}
\]
Let \(D_i\) delete a cut of \(L\) by the natural quotient, with signs alternating from \(+\), and set \(D_1=D_{j+1}=0\). Take every dimension and rank cornerwise. The bigraded Betti number is
\[
       \dim C_{i,j}-\operatorname{rank}D_i-\operatorname{rank}D_{i+1}.
                                                                    \tag{2.9}
\]
In particular, equality of the two ranks' sum to the dimension for \(i<j\) is an exact criterion for Koszulness on arbitrary primes, one finite test per bidegree. The diagonal at \(j\ge2\) is \(\bigcap_t W_t\) on Tor, the dual of that space on Ext. Degree zero gives \(S\) and degree one gives the arrows. On every tight interval \(Q(D)\) is Koszul and its positive table is
\[
 \dim \operatorname{Tor}_{i,j}(S_x,{}_y S)=
  [i=j]\sum_{s=1}^d [y=x+(j-1)d+s\bmod(qd+1)]\qquad(i,j\ge1),     \tag{2.10}
\]
where \({}_y S\) denotes the left vertex simple. The same dimensions hold for the indicated Ext corners.

*Proof.* Cutting a word into \(i\) bars imposes the quadratic relations only at uncut positions. Thus (2.8) is the normalized bar complex in internal degree \(j\), with exactly the indicated quotient differentials. This proves (2.9), the criterion, and the top kernel description since distinct deleted cuts have distinct target summands there. Dualizing the intersection gives the word space modulo the sum of the orthogonal relations, precisely the degree-\(j\) homogeneous dual. Under substitution all \(W_t\) are computed by (2.6) with the missing-jump decision in §5, so this gives a matrix law also for these nonmonomial tables.

We give the normal form argument behind the dimension count of Pillar 1 and then filter the **bar complex**. Encode a walk from a fixed start by its steps. Since \(2d<qd+1\), the relations are \(R_s=\sum_{a=s}^d X_a X_{d+s-a}\), \(1\le s\le d\). Replace the term \(X_dX_s\) by the negative of the rest, decreasing fixed-length lexicographic order. Disjoint replacements commute. In \(X_dX_dX_s\) a left replacement gives zero. A right replacement followed by first-position reductions gives
\[
 \sum_{k=s}^{d-1}\sum_{a=k}^{d-1} X_a X_{d+k-a}X_{d+s-k}
                 =\sum_{a=s}^{d-1}X_a R_{d+s-a},\tag{2.11}
\]
which reduces to zero. Induction in the terminating order now identifies the normal forms for all initial choices of replacement. Reduction annihilates the relation ideal and fixes each normal word, so normal words form a basis.

Use normal words in each bar factor and filter by the lexicographic order of the total concatenation at fixed start and length. Merging across a leading pair \(X_d X_s\) strictly lowers that order, and all other merges are ordinary. The associated graded complex is the bar complex of the quadratic monomial algebra killing these leading pairs. By (2.3) it has homology only in degree \(j\), one generator for each word all of whose pairs are leading. This implies the same vanishing below \(j\) in the original complex by subtracting boundaries at the largest filtration index of a cycle and descending. Alternating dimensions then give the same top dimension, also separately at each endpoint because every replacement preserves total advance. The surviving words are \(X_d^{j-1}X_s\), proving (2.10). Internal degree forces all transferred higher Yoneda products to vanish, by the degree argument of §4. \(\square\)


## 3. The linear substitution operad and its resolution

Let \(\mathcal P=k[\mathcal O_q]\) on labeled finite sets, with the singleton as identity and no constants. Use homological grading for operadic bars. In \(B\mathcal P\) a tree with \(j\) internal vertices of arity at least two has degree \(j\), with its orientation line given by ordering the vertices up to alternating sign. The differential contracts one internal edge, composing labels and deleting the child in the orientation with its exterior sign. The two orders of contracting a pair give opposite signs and the same composite. Cutting trees gives the cofree conilpotent cooperad on the suspended augmentation ideal, since a map into it is forced on each tree by iterating cuts. Conilpotence means that sufficiently long reduced decompositions vanish on each element.

**Theorem 3.1 (operadic bar table).** Split the bar by final composite \(G\) on \(m\ge2\) leaves. Write \(\mathcal L(G)\) for the simplicial complex of laminar families of proper nonsingleton modules, meaning that any two are nested or disjoint. Then
\[
 H_j(B\mathcal P)_G=\widetilde H_{j-2}(\mathcal L(G);k)
 =\begin{cases}
 k &G\text{ prime of arity at least three},\ j=1,\\
 k &G\text{ a transitive tournament},\ j=m-1,\\
 k^{(m-1)!}&G\text{ edgeless},\ j=m-1,\\
 0&\text{otherwise}.
 \end{cases}                                                      \tag{3.1}
\]
The dimensions are for fixed labeled composites. The first equality carries the relabeling action. The unit contributes degree zero. Dualizing gives bar cohomology.

*Proof.* The nonroot internal vertices of a tree give exactly a laminar family of modules. Conversely insert the root and individual leaves, use inclusion for ancestry and label each node by its quotient on the children. Quotient arrows are uniform by modularity and representatives realize an induced subgraph. This inverts the construction. With the root ordered last, contraction deletes one member of the family, giving augmented simplicial chains with the stated shift. A proper nonsingleton module compatible with every module is a cone vertex.

Two overlapping modules \(U,V\) (all three pieces nonempty) have modular union, since an outsider sees their common member. Between \(U\setminus V,U\cap V,V\setminus U\) all relations are either absent or all go forward in the displayed order or its reverse. Indeed for \(a,b,c\) in these pieces the relations of \((a,b),(a,c),(b,c)\) coincide by the two module tests, and varying entries shows constancy. If there is a proper nonsingleton module and no cone vertex, extend it to a maximal proper module, then take an overlapping module. Their union must be the whole graph. Thus the graph splits by disjoint union or by an ordered sum with every earlier vertex sending to every later one.

In the first case each weak component is compatible with every module. A module meeting two components and cutting one would force no edges across its cut there. In the second case take all cuts \(L\to L^c\) complete in the indicated direction. Their left sides are nested, since incomparable cuts would give a digon. Successive differences, including extreme blocks, give the finest ordered sum. These blocks are compatible with every module. A module cutting a block and extending to a later block forces the rest of the block to send to its intersection with the module, yielding a finer cut. Extension to the left gives the reversed cut. Thus absence of a cone vertex forces singleton components or singleton ordered blocks, respectively. A prime has the empty family alone and gives the first line.

For an edgeless graph partitions into modules form the partition lattice. For a linear order the modules are intervals, so partitions correspond to subsets of the \(m-1\) gaps removed, a Boolean lattice. In both cases the order complex of the proper part of the lattice subdivides \(\mathcal L(G)\). Send each proper nontrivial partition to the barycenter of its nonsingleton blocks and extend linearly over chains. To invert, give the members of a laminar face their barycentric weights as durations. Start maximal members at time zero, each child at its parent's end, leaving singletons implicit. At each time the active members give the blocks, ordered from coarser to finer. For an interval of duration \(t\) with \(h\) active members use coefficient \(ht\) on its partition barycenter. These coefficients sum to one and restore all original weights. Conversely a partition chain has this schedule because a block occurs consecutively and its children start when it disappears. This gives a continuous bijection from a finite complex to a Hausdorff space, hence a homeomorphism.

Label a merge by the larger of the two block minima, or in the Boolean case by the gap removed. On any lattice interval the labels are distinct along a maximal chain and their set is fixed. There is a unique increasing chain and it is lexicographically first. For partitions remove each disappearing minimum in ascending order by merging it with the sole remaining smaller minimum of its final block. Order maximal chains lexicographically, breaking ties arbitrarily. A proper face lies in an earlier simplex exactly when it omits an intermediate rank at a descent. Indeed replacing the corresponding two steps by the increasing pair makes a strictly earlier chain. Conversely if every omitted segment is increasing, all are the unique first refinements. Thus except for the first simplex, attachment is along the union of the facets opposite descents. A proper nonempty subcollection is a cone on a remaining vertex and adds no reduced homology. Attachment along the full boundary adds one top class, by the relative chain sequence and induction that lower reduced homology vanishes. This also describes dimension zero, where new points add reduced classes. For \(m=2\) use the empty complex directly. Decreasing chains number one for the Boolean lattice and \((m-1)!\) for partitions, since disappearing minimum \(j\) can join any of \(1,\ldots,j-1\). This proves (3.1). \(\square\)

**Corollary 3.2.** The operad is quadratic and Koszul in the weight assigning one to each prime of arity at least three, the symmetric independent pair and the ordered arrow. Its only defining relations beyond symmetric relabeling are associativity of the two binary operations, with symmetry built into the independent generator.

*Proof.* Flatten adjacent equal binary types. The resulting tree is unique. At a disconnected root the maximal union factors are the weak components. At an ordered root use the finest ordered blocks. A root of prime type has children equal to the maximal proper modules. Indeed a module crossing children projects to a nonsingleton module of the prime, hence touches every child. If it cuts one, an outsider in that child must see all other children alike, making the complement of that index a proper nonsingleton module of the prime. Thus it is the whole graph. Conversely, in the absence of union and ordered cuts, maximal proper modules, including singletons, are disjoint by the overlap argument, and their quotient is prime by maximality. A prime root cannot have a union or ordered cut, since its two parts would be modules confined to single children, unable to cover three children. Union and ordered cuts exclude one another by weak connectivity. Recursion proves uniqueness. All binary refinements of the flattened nodes are identified by the stated relations. Weight is therefore well defined and additive. By (3.1) bar homology is concentrated in homological degree equal to weight, the bar criterion defining Koszulness here. In particular a substitution with a nontrivial child and outer arity at least two contributes zero unless the result is entirely independent or entirely linearly ordered. \(\square\)

**Quadratic dual.** We specify the suspended pairing to avoid the different sign twists in dual-operad conventions, as discussed in [Vallette, §2.3](https://arxiv.org/pdf/math/0609002#page=12). In the suspended dual presentation each prime generator has a dual corolla. Every composite of two generators of different types, or involving a prime of arity above two, is zero. Indeed the original relation space on each such two-vertex tree is zero, so its full dual is killed. On the binary types separately one takes the annihilator of the differences between all binary trees giving the same ternary operation. In the basis paired with the oriented trees this is the single sum relation for the three independent-pair trees, and the sum relation for the two bracketings of each fixed total order. This describes the dual without suppressing operadic suspension signs. To see its table directly, in bar degree equal to weight every vertex is a generator. The top kernel imposes the original relation space in every two-vertex position, since a contracted tree has exactly one weight-two vertex. Dualizing gives exactly the indicated annihilator ideal in all contexts. Thus (3.1) computes all the dimensions of this dual.

### 3.1. A chain-level resolution

For a reduced coaugmented conilpotent dg cooperad \(C\), \(\Omega C\) is the free operad on the desuspension of its coaugmentation coideal. Besides the internal differential it has the derivation splitting a generator by each two-vertex decomposition. Choose suspension signs so composition and splitting have opposite signs in the double construction. For a reduced augmented dg operad \(P\) the adjunction is
\[
 \operatorname{Hom}_{\rm dgOp}(\Omega C,P)
 \ \cong\ \{\tau:\bar C\to\bar P,\ |\tau|=-1,\
      d_P\tau+\tau d_C-\tau\star\tau=0\}
 \ \cong\ \operatorname{Hom}_{\rm dgCoop}(C,BP).                  \tag{3.2}
\]
We use \(\partial(s^{-1}c)=-s^{-1}d_Cc+(s^{-1}\otimes s^{-1})\Delta_2c\) with grafting understood. Here \(\star\) decomposes into two vertices, applies the indicated maps in root-then-child order with the tensor sign, and composes. Indeed a free map is fixed on generators, and comparing its two differentials there gives the middle equation. A cofree map is obtained by applying the suspended corestriction to every vertex of every iterated decomposition. The sum is finite by conilpotence. Comparing differentials on the one-vertex projection gives the same equation, and the other projections follow by cutting. Two successive splittings cancel in pairs by coassociativity and odd suspension signs, with the internal terms canceling by the chain rule. This also verifies the cobar differential.

**Proposition 3.3.** The counit \(\Omega B\mathcal P\to\mathcal P\) is a resolution in every arity and on each composite separately.

*Proof.* Flatten to one tree. Its internal edges are either marked, separating bar factors, or unmarked. Order the unmarked edges for orientation. Each contributes one degree since each bar factor loses its root suspension. The differential for an unmarked edge in position \(i\) is
\[
       (-1)^{i-1}(\text{contract and compose}-\text{mark}),        \tag{3.3}
\]
deleting it from the orientation. This realizes the suspension convention in (3.2) by identifying a nonroot vertex with its edge to the parent. Different edges commute before the exterior signs. The augmentation evaluates fully marked trees and kills positive degrees, so the two terms cancel under it. Filter by number of flattened vertices. For a fixed tree on the associated graded, only marking survives, the tensor product of two-term isomorphisms, one per internal edge. If an edge exists, unmarking a fixed marked edge with inverse sign contracts the complex. Only corollas remain, mapping identically to their labels. The filtration is finite in each arity, so killing the highest remaining filtration term successively proves the assertion. The unit is unchanged. The same proof on linear trees gives the relative augmented algebra bar-cobar resolution, using internal word length for finiteness. \(\square\)

## 4. Minimal products and actual Massey sets

We give explicit transfer conventions to distinguish a choice of minimal products from invariant nonvanishing. For background on the general method see [Keller](https://arxiv.org/abs/math/9910179) and on relations as higher products see [Lu, Palmieri, Wu and Zhang](https://arxiv.org/abs/math/0606144).

### 4.1. Kadeishvili transfer for every relation pattern

For the monomial algebra of §2 fix an actual word \(w\), even if zero in the algebra. In cohomological degree \(i\) use all cuts into \(i\) positive clean factors. The cochain differential and multiplication are
\[
 d[p]=\sum_{p=ab,\ |a|,|b|>0}[a][b],\qquad
 d(XY)=(dX)Y+(-1)^{|X|}X\,dY,\qquad
 [a_1]\cdots[a_i]\cdot[b_1]\cdots[b_j]=[a_1]\cdots[b_j]           \tag{4.1}
\]
with the last expression denoting the complete juxtaposed list and zero at mismatched ends. The empty words give \(S\). These are dual normalized bar cochains. Indeed in the free right bar resolution use \(i\) augmentation-ideal factors and a final free coefficient. Merge neighbors with alternating signs, including the final multiplication. Splitting the positive part of the last coefficient off as an extra bar letter with sign \((-1)^i\) contracts the augmented complex with the convention that the first merge has sign \(+\) (in degree zero use the augmentation splitting). The final merge restores that positive part, and all earlier merges cancel in pairs. A scalar coefficient is recovered by the preceding last merge and the splitting of the augmentation. Thus this computes Ext. Deconcatenation gives the product, equivalently lift a cocycle by evaluating on an initial segment and keeping the suffix. Merges within that segment cancel by the cocycle equation and remaining merges give the signed chain-map identity, so composition realizes the Yoneda product. Reversing all bar differential signs only changes the suspension convention.

Here are exact formulas for all higher operations, including when purity fails. In every finite word complex choose cocycle representatives \(i\) complementary to boundaries and a complement to the cycles. Let \(p\) project onto the representatives and \(h\) invert \(d\) from boundaries to that last complement, zero elsewhere. Then \(dh+hd=1-ip,\ h^2=hi=ph=0\). These choices can be made by column elimination in lexicographic cut order, choosing pivot columns for the complement and extending a boundary basis inside the kernel. Write \(\bar a\) for a symbol of degree \(|a|-1\), \(b_1\bar a=\overline{da}\), \(b_2(\bar a,\bar b)=(-1)^{|a|}\overline{ab}\). Use barred versions of \(i,p,h\) unchanged. Set
\[
 F_1=i,\quad
 U_j=\sum_{s=1}^{j-1} b_2(F_s\otimes F_{j-s}),\qquad
 B_j=pU_j,\quad F_j=-hU_j\quad(j\ge2),\qquad B_1=0.              \tag{4.2}
\]
All tensor evaluations carry the graded sign. We report \(m_j\) by \(B_j(\bar a_1,\ldots,\bar a_j)=
(-1)^{\sum_{s=1}^j(j-s)|a_s|}\overline{m_j(a_1,\ldots,a_j)}\).
In particular \(m_2\) is ordinary multiplication.

**Transfer lemma.** Formula (4.2) computes an \(A_\infty\) structure on cohomology and a quasi-isomorphism to the original dg algebra.

*Proof.* On the tensor coalgebra extend \(b_1+b_2\) and \(B\) by replacing consecutive blocks with the signed operation, and extend \(F\) by all consecutive partitions. Then \(b^2=0\) is precisely the differential, Leibniz and associative identities. Let \(D=bF-FB\). In arity \(j\) assume the lower defects and lower components of \(B^2\) vanish. The defect is then primitive on this arity, since the coproduct splits it into one defect and ordinary \(F\)'s. Likewise \(B^2\) is a coderivation by cancellation of disjoint odd operations. Project \(bD+DB=-FB^2\) to one output. This gives \(b_1 D_j=-i(B^2)_j\). Applying \(p\) gives \((B^2)_j=0\). Moreover \(D_j=b_1 F_j+U_j-iB_j\) minus terms beginning with \(F_s,\ s\ge2\). Thus \(pD_j=0\) and \(hD_j=F_j+hU_j=0\). Contraction gives \(D_j=0\), proving induction from the chain inclusion in arity one. Its linear term induces the identity. Units are strict by taking the unit as representative and killing it by \(h\). In a higher tree a unit first meets either an inclusion, killed by the next \(h\), or an \(h\)-image killed by \(h\) or \(p\). \(\square\)

**Independence of transfer.** Here are details justifying the use of these models to test formality. The same proof works if the target has higher operations, by summing in \(U_j\) over all ordered partitions into \(a\ge2\) nonempty pieces followed by \(b_a\). Moreover \(F\) has an \(A_\infty\) left inverse \(G\). Start with \(G_1=p\) and suppose the morphism equations and \(GF=1\) solved through arity \(j-1\). Temporarily set \(G_j=0\). The length-one projection \(E_j\) of \(Gb-BG\) in arity \(j\) satisfies \(E_j d^{(j)}=0\) by squaring the differentials, where \(d^{(j)}\) is the tensor differential. Also \(E_j i^{\otimes j}=0\) by composing with \(F\), since \(GF\) is the identity in lower arities and \(B_1=0\). On the tensor power use
\[
 H_j=\sum_{l=0}^{j-1}(ip)^{\otimes l}\otimes h\otimes 1^{\otimes(j-l-1)},
 \qquad d^{(j)}H_j+H_jd^{(j)}=1-(ip)^{\otimes j}.\tag{4.2a}
\]
This identity telescopes with the tensor signs. Setting \(G_j=-E_jH_j\) cancels the error because the change in it is \(G_jd^{(j)}\). Subtract the resulting length-one component of \((GF)_j\) composed with \(p^{\otimes j}\) from \(G_j\). This restores \(GF=1\) without changing the equation. Induction gives the inverse on the minimal side. For strict units the same construction applies on inputs modulo unit tensors in arities above one. The errors vanish there because two adjacent unit multiplications cancel, with the end term canceled by multiplication on the target, and \(H_j\) preserves the span of tensors containing a unit. Thus a quasi-isomorphism between two algebras gives by composition an isomorphism of their minimal models, since an invertible linear term admits a tensor coalgebra inverse solved recursively by length. This also handles zigzags.

This is a finite formula for each coefficient with no search for a defining system. The cut matrices use only the forbidden-window mask on the concatenated word. For substitutions use the mask rule following (2.7), then the same cut order. This gives identical coefficients under relabeling, induced restriction and flattening of nested substitutions. In particular arbitrary higher operations on mixed words in the impure case require no extra choices attached to the outer graph. A map collapsing a block can turn an arrow into a vertex, so ordinary preservation of cohomological degree by word compression is not asserted.

### 4.2. Closed formula in the pure case

**Theorem 4.1.** For \(T_r\), \(r>2\), and for pure \(Z_N\) with \(r=N\), use the word basis of (2.3). On positive degrees \(m_2\) concatenates unless both degrees are odd. All products with no output word vanish. The only possible higher operation is
\[
 B_r(\bar a_1,\ldots,\bar a_r)=-\overline{a_1\cdots a_r}
                       \quad\text{if all degrees are odd}.          \tag{4.3}
\]
The right side denotes the class of the concatenated word, with the same zero convention. For \(T_2\) and quadratic monomial quotients there is only ordinary concatenation on dual words. The free algebra has square-zero positive Ext.

*Proof.* Every tree preserves the total word. If \(k\) inputs have \(o\) odd degrees and the output parity is \(e\in\{0,1\}\), comparison of degree \(\sum |a_i|+2-k\) with internal lengths gives
\[
                       (r-2)(o-e)=r(k-2).                          \tag{4.4}
\]
Indeed write each degree as twice an integer plus its parity. For \(k>2\), \(o-e\le k\) implies \(k\le r\), and \(o-e-(k-2)\) is a positive even integer equal to \(2(k-2)/(r-2)\). Thus \(k=r,o=r,e=0\). For \(k=2\) the forbidden parity is exactly odd-odd. Quadratic purity directly forces \(k=2\).

For a relation \(w\) of length \(r\) write \(\rho_w=\sum_{w=ab}[a][b]\) over positive cuts. It is closed by cancellation of double splits. Use one such factor for each consecutive full block, followed by a single arrow in odd degree. These representatives evaluate to one on the bar chain with block sizes \((1,r-1)^s\), followed by 1 when required. This chain is closed since adjacent lengths sum to \(r\) and every such window on a basis word is forbidden. The corner for the fixed word has dimension one by (2.3). Indeed both resolutions are graded by words, and the comparison lifts between them can be chosen in the specified word on every generator, since the differentials preserve that grading. The same test evaluates a product to one whenever it has the required word and degree, since a shifted full block also admits the split \((r-1,1)\). This proves the binary rule. For a list of single arrows, (4.2) gives \(F_s=\overline{[a_1\cdots a_s]}\) for \(s<r\) by (4.1), since the split sum has that unique primitive in its word and degree. At arity \(r\) the obstruction is \(-\bar\rho_w\), exact on clean words and the negative basis class on relations.

To pass to all odd inputs use \(B^2=0\) on \(r\) odd entries and one even positive entry. If the even entry is interior the only terms multiply it into the adjacent odd entries, with opposite signs by \(B_2\). This moves any even block leftward. At the left edge the two terms are \(B_r(B_2(\bar e,\bar a),\ldots)\) and \(-B_2(\bar e,B_r(\bar a,\ldots))\), since \(\bar e\) has odd parity. Factor each odd word into even prefix and final arrow, slide the prefixes to the left successively and extract them. On an admissible output all the intermediate subwords of the requisite lengths are admissible dual words. This reduces exactly to the arrow calculation. \(\square\)

**Theorem 4.2 (Massey detection and formality).** For any common-length monomial presentation with \(r>2\), the ordered \(r\)-fold Massey set of composable arrow classes consists of one element, the relation class for their word if forbidden, zero otherwise, with the overall sign fixed by taking the obstruction sum positive. Thus for \(T_N\) its nonzero diagonal outputs detect exactly based minimal \(N\)-cycles. For \(Z_N\) the nonzero outputs themselves do so, including in the impure case. Such a presentation is formal exactly when \(R\) is empty. All quadratic Koszul examples above are formal.

*Proof.* Use degree-one cochains \(a_{ij}\) for consecutive proper intervals with \(d a_{ij}=\sum_{i<h<j}a_{ih}a_{hj}\), indexed by their two boundaries. The single block of the corresponding word solves each equation by (4.1). In any solution the highest possible length in \(a_{ij}\) is \(j-i\), with precisely the indicated word there. This follows inductively because splitting is injective on degree-one words of length greater than one and the right side has precisely the prescribed top length. The final closed sum consequently has top part \(\rho_w\). Lower lengths contribute nothing in degree two by (2.3). For a clean word its top part is \(d[w]\), and for a relation the two-block chain detects it. This proves the singleton assertion.

For clarity the obstruction persists even under ungraded higher changes of coordinates (preserving cohomological grading). A quasi-isomorphism from the strict cohomology algebra to the cochains, on a list of degree-one classes with zero consecutive products, gives by its morphism equations a defining system extending through the final interval, so the Massey set must contain zero. Equivalently in the transferred model all arities \(3,\ldots,r-1\) on arrows vanish by length, and any isomorphism from the strict model has higher components on degree-one lists again in degree one. Its arity-\(r\) equation on such lists forces the nonzero operation to vanish since every binary product on degree one is zero. A morphism of minimal models with invertible linear term is invertible by recursively solving its tensor coalgebra inverse in each length. The free and quadratic conclusions follow from the degree restrictions above. \(\square\)

In particular for \(r>2\) the pure walk answer is nonformal exactly when some length-\(r\) walk exists, and the return answer is nonformal exactly at girth \(N\). Every nontrivial strong prime has walks of every length. Every tight interval has an \(N\)-cycle. These classifications separate purity from formality. Under substitution the formula for \(B_r\) concatenates the runs in (2.6), merging touching runs in one child. On diagonal arrow products for \(r=N\) it splits into the internal products and the lifts of base products with independent vertex choices, counted by (2.7) at a fixed arrow.

## 5. Directed path cochains

### 5.1. Transfer with forbidden faces

Use regular vertex words, killing adjacent repetitions, with alternating deletion \(\partial\) and \(\partial_0=0\). Repetitions form a subcomplex since the two exceptional faces cancel. Let \(W_j\) span directed walks of length \(j\), and
\[
 \Omega_j=W_j\cap\partial^{-1}W_{j-1},\qquad
 \Delta[v_0\ldots v_j]=\sum_{s=0}^j[v_0\ldots v_s]\otimes[v_s\ldots v_j].
                                                                    \tag{5.1}
\]
Take \(\Omega_0=W_0\). The boundary preserves \(\Omega\) by \(\partial^2=0\). The coproduct is coassociative by taking two cuts. It satisfies the chain identity by matching deletions on either side, the two extra endpoint deletions canceling at consecutive cuts. A regular forbidden face has one missing jump. Its coefficient must sum to zero over all fillings in a fixed context. These equations on a prefix or suffix of a cut follow by holding the other piece fixed. Thus each coproduct component belongs to \((\Omega_s\otimes W_{j-s})\cap(W_s\otimes\Omega_{j-s})=\Omega_s\otimes\Omega_{j-s}\), using bases adapted to the subspaces. The dual is a dg algebra with differential dual to deletion and multiplication dual to (5.1). In particular the annihilator of the allowed-boundary kernel is the span of the missing-jump equations in all contexts. Under concatenation these are precisely the ideal of §2.4, identifying the underlying graded algebra with \(Q(D)\).

Here is an exact formula in all arities for any finite graph in scope. Make \(R_j\) the matrix of the missing-jump sums just described, \(T_j\) the allowed deletion matrix, and \(Z_j\) any column basis of \(\ker R_j\). With \(Z_j^+=(Z_j^tZ_j)^{-1}Z_j^t\) on nonempty spaces, the cochain differential and product are the transposes of
\[
  Z_{j-1}^+T_j Z_j,\qquad (Z_a^+\otimes Z_b^+)\Delta_{a,b}Z_{a+b}.
                                                                    \tag{5.2}
\]
Use zero on empty spaces. For these cochains take the harmonic representatives \(\ker d\cap\ker d^t_{\rm prev}\) in the metric induced by the ambient orthonormal chains and its dual, using metric adjoints here. Invert \(d\) on the orthogonal complement of its kernel to define \(h\) on boundaries. Linear algebra gives the contraction of §4. The unit, constant on vertices, is harmonic. Equation (4.2) with (5.2) computes \(m_k\) by finite sums and rational inverses, including the signs. Only degrees up to one more than the sum of input degrees are needed. These formulas are natural under isomorphisms because the metric is intrinsic. For \(B[H_i]\) form the walk columns by (2.6). In a missing-jump equation for endpoints in distinct children, test the outer arrow. For endpoints in one child test its internal arrow, discarding repetitions. At a cup cut keep the actual common vertex on both sides. This computes the products independently of substitution parentheses, by (5.1). Harmonic projections need not commute with arbitrary graph maps.

### 5.2. Formal intervals and nonformal strong primes

**Theorem 5.1.** On \(I(qd+1,d)\) the path model is formal, with one class in each of degrees zero and one and no others. Every \(m_k\), \(k\ge3\), vanishes. There are also strong prime examples at every cutoff with a path triple Massey product excluding zero.

*Proof for the intervals.* We include the covering argument of [Pillar 1, §2](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md) to justify the transfer conclusion. On the integer line with steps \(1,\ldots,d\) use finite chains. In any finite interval move the leftmost vertex one place to the right, fixing the rest. This preserves arcs up to collapse and is pointwise forward from the identity. For two such maps \(f\to g\) the signed sum of words
\[
 \sum_{i=0}^j(-1)^i[fv_0,\ldots,fv_i,gv_i,\ldots,gv_j]             \tag{5.3}
\]
is a chain homotopy from \(f_*\) to \(g_*\). Deletions away from the switch cancel with the homotopy of the boundary, and consecutive switch faces telescope. Allowed words map to allowed words or zero, hence the identity preserves the allowed-boundary condition. Iteration contracts every finite interval. The line therefore has only \(H_0=k\). For translation \(T\) and \(n=qd+1\), \(T^n-1\) is injective on finite chains and its cokernel on \(\Omega\) is the interval complex. Indeed the missing-jump equations separate by start and step word, and \(2d<n\) makes their tests identical upstairs and downstairs. The homology exact sequence now gives the two stated classes because translation fixes \(H_0\). A higher product on positive inputs would land in degree two, and a unit input kills it. \(\square\)

We give a combinatorial construction for the second assertion. In fact it gives two classes of strong primes distinguished by path formality. The construction uses only triangular faces and long directed paths.

**Lemma 5.2 (adding returns).** Start with a weakly connected oriented graph \(H\) on at least two vertices satisfying the cutoff. For **each** arrow \(u\to v\) add a private directed path of length \(l\ge q+2\) from \(v\) to \(u\), with all interior vertices new. The result \(H_l\) is strong, prime and \(q\)-free. Restriction to \(H\) is a dg algebra map on path cochains. All path chain spaces in degrees at least two are unchanged.

*Proof.* Walks can now traverse every original edge both ways, and a return using a new interior contains a whole added path. For a nonsingleton module containing any interior vertex, a neighboring interior on the same path must belong as well, since if outside it has just one predecessor or just one successor. Hence every interior of this path belongs. Both ends must follow, since an end outside distinguishes the nearest interior from a more distant one. If the module contains two original vertices, each incident private path is forced in by its adjacent interior, which sees only one of these originals in the relevant direction. Connectivity propagates this to all vertices. This proves primality.

Any two-step segment involving a new arrow has a missing shortcut and unique middle. Indeed if an endpoint is private its next or previous arrow is forced, and the distance along that part of the path rules out a shortcut. With \(l\ge4\) at least one endpoint is private. Thus every coefficient of a walk of length at least two using a new arrow is individually killed by a missing-jump equation. Old walks have unchanged equations and coproducts. This proves the remaining claims. \(\square\)

For a connected finite simplicial complex \(K\) let \(H\) have as vertices the nonempty faces and as arrows all strict inclusions. Every deletion remains allowed, so (5.1) is precisely the simplicial chain and ordered cup construction on flags of faces. For a tree \(K\) with at least an edge the flag complex has dimension one. By Lemma 5.2 its strong prime extensions have cohomology only in degrees zero and one, and are formal by the same degree argument.

For the nonformal family use the following **explicit finite complex**. Take three polygons of length four meeting only at one base vertex, with oriented loops \(a,b,c\). For each of the three words
\[
               [a,b]c^{-1},\quad [a,c],\quad [b,c],
       \qquad [a,b]=aba^{-1}b^{-1},                                 \tag{5.4}
\]
write its edge walk \(v_0,\ldots,v_m=v_0\). Introduce a private cyclic row \(w_i\) of \(m\) vertices and one center \(o\). For all indices modulo \(m\) add the triangles
\[
        (v_i,v_{i+1},w_{i+1}),\quad(v_i,w_i,w_{i+1}),\quad
        (o,w_i,w_{i+1})                                             \tag{5.5}
\]
and their faces. Repeated visits downstairs cause no degeneracies because the upper row uses distinct vertices.

Here is the needed elementary description of flat group labels. Give each oriented edge a group element, the reverse its inverse, and require the product on two sides of each triangle to equal the third. Vertex changes of frame multiply on the left and right by inverse frame factors at the ends and can normalize a spanning tree to identities by recursion. For (5.5), normalize the vertical edges by choices at \(w_i\). The strip triangles force the upper labels to be the lower ones and determine the diagonals. The spokes from \(o\) can then be labeled exactly when the boundary product is one, by propagating from one spoke. On the three polygons normalize all but one edge each. Hence the three holonomies satisfy exactly (5.4), and any triple satisfying those equations is realized.

The same holonomy description holds on flags. Replace an old edge by the two steps through its edge-face, traversing inclusions in either direction. Each old triangle has a cone to its face vertex, so these steps satisfy the triangle relation. Conversely choose a representative original vertex of every face, itself for a singleton, and label inclusions by the transport between representatives inside the larger face. Within a simplex this is independent of route by the triangle law. These operations recover old transport, and recover flag labels up to changes of frame along the inclusions of the chosen representatives. This last assertion follows by comparing the two paths from a representative to the larger face through the smaller face or through the edge of the two representatives.

In upper unitriangular groups let \(E_{ij}\) be a matrix unit. The additive labels \(A,B\) recording respectively the exponents of \(a,b\) give degree-one cocycles on the flags. For degree-one cocycles \(X,Y\), a flat three-by-three label with first superdiagonal \(X,Y\) is equivalent to \(dU=-X\smile Y\) for its \(13\) entry. This is direct matrix multiplication on each triangle. In size four the first superdiagonal \(A,A,B\) similarly requires
\[
       dU=-A\smile A,\qquad dV=-A\smile B,\qquad
       dW=-A\smile V-U\smile B.                                    \tag{5.6}
\]
The first two equations have simultaneous solutions. In the quotient by the central \(14\) entry take \(a=I+E_{12}+E_{23}\), \(b=I+E_{34}\), \(c=[a,b]\). All double commutators vanish in that quotient, by superdiagonal degree. Use the flat labels just constructed and take their first entries as representatives, choosing the same normalized frame for the two copies of \(A\).

There is no solution of all three equations, even after changing representatives by coboundaries. Holonomies would have these same first superdiagonals since coboundaries sum to zero on loops. The second superdiagonal of \([a,b]\) is \(E_{24}\), and the third of \([a,[a,b]]\) is \(E_{14}\), independent of higher entries. Indeed the lowest term of a commutator of \(1+X,1+Y\) is \(XY-YX\) modulo terms of greater combined superdiagonal degree, by multiplication of the finite inverse series. This contradicts \([a,c]=1\). Thus the triple Massey set excludes zero. Extend \(A,B,U,V\) by zero on the new arrows of \(H_l\). Equations involving two-cochains persist by Lemma 5.2, and a solution of the third would restrict to one downstairs. This proves Theorem 5.1, since the arity-three morphism equation from a strict model on a triple with vanishing adjacent products would give precisely such a solution. In particular the transferred triple on these classes is nonzero for every contraction. \(\square\)

## 6. Deformation theory and the three rigidity questions

Varying the multiplication, enlarging the arrow set and varying a probability law give different deformation problems. For example, adjoining an arrow increases the dimension of the truncated path algebra already in filtration degree one. A flat formal change of product on its fixed vector space cannot do that. We give the complexes separately and specify the equations that couple weights to arrows.

### 6.1. The low Hochschild groups

Write \(T=T_r=\mathbb Q D/J^r\), where \(2\le r\le N=q+1\) and \(J\) here denotes the arrow ideal. Let \(U_a\) be the \(S\)-bimodule on length-\(a\) walks and use the following spaces of parallel pairs and their dimensions.
\[
 C(a,b)=\operatorname{Hom}_{S^e}(U_a,U_b),\qquad
 P(a,b)=\sum_{i,j}(A^a)_{ij}(A^b)_{ij}=\dim C(a,b).
 \tag{6.1}
\]
A path of length zero specifies its vertex. For \(0\le b\le r-2\) define
\[
 (\partial_b f)(a_1\cdots a_{r+1})
 =a_1 f(a_2\cdots a_{r+1})-f(a_1\cdots a_r)a_{r+1},
 \quad K_b=\ker\big(\partial_b:C(r,b)\to C(r+1,b+1)\big).
 \tag{6.2}
\]
Write \(c\) for the number of weak components.

**Theorem 6.1.** The first three Hochschild groups of \(T\) have the following descriptions. The image \(\nabla S\) consists of diagonal arrow scalings by vertex differences.
\[
\begin{aligned}
 HH^1(T)&=\left(\bigoplus_{b=1}^{r-1} C(1,b)\right)/\nabla S,\\
 HH^2(T)&=C(r,r-1)\oplus\bigoplus_{b=0}^{r-2} K_b,\\
 HH^3(T)&=\bigoplus_{b=0}^{r-2} C(r+1,b+1)/\partial_b C(r,b).
\end{aligned} \tag{6.3}
\]
The grading on \(C(a,b)\) is \(b-a\). The dimensions are respectively
\[
 \sum_{b=1}^{r-1}P(1,b)-n+c,\qquad
 P(r,r-1)+\kappa,\qquad
 \sum_{b=0}^{r-2}\big(P(r+1,b+1)-P(r,b)\big)+\kappa,
 \quad \kappa=\sum_b\dim K_b .
 \tag{6.4}
\]
There is an integer counting rule for \(\kappa\). For each \(b\) give the parallel pairs in \(C(r,b)\) one vertex each and adjoin a zero vertex. Each scalar equation in (6.2) equates two coordinates, using the zero vertex for a missing term. Join these two vertices. Count the connected components missing the zero vertex and sum over \(b\).

If \(D\) is strong then
\[
             \kappa=[\,r=N\text{ and }D\text{ is the directed }N\text{-cycle}\,].
 \tag{6.5}
\]
In particular, for \(I(n,d)\), \(n=qd+1,\ d\ge1\), all dimensions are explicit coefficient sums. With \(F(z)=z+\cdots+z^d\) and \(u_a(j)=[z^j](F^a\bmod (z^n-1))\) using the remainder of degree below \(n\), take \(P(a,b)=n\sum_{j=0}^{n-1}u_a(j)u_b(j)\). At \(r=N,d=1\) the three dimensions are \(1,1,1\).

*Proof.* We give the resolution argument to fix the maps, in particular the relation between the last two groups. The general truncated-quiver resolution and dimension theory are classical. See [Xu, Han and Jiang](https://arxiv.org/abs/math/0509202) and [Ames, Cagliero and Tirao](https://arxiv.org/abs/math/0603056). The first line also occurs for \(r=N\) in [Pillar 3, §4.2](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md).

Put \(s_{2i}=ri,\ s_{2i+1}=ri+1\). In homological degree \(j\) use
\(T\otimes_S U_{s_j}\otimes_S T\), a sum of projective bimodules \(Te_x\otimes_{\mathbb Q}e_yT\), augmented by multiplication. On odd steps move the first arrow of the middle word to the left outer factor minus moving its last arrow to the right. On positive even steps sum the \(r\) cuts moving \(h\) initial arrows to the left and \(r-1-h\) final arrows to the right for \(0\le h<r\). Discard terms whose outer word reaches length \(r\).

For a fixed total word of length \(L\), put \(m=L-s_j\). Basis vectors correspond to left lengths \(i\) with \(0\le i,m-i<r\). The odd map is \(e_i\mapsto e_{i+1}-e_i\) with unavailable indices zero. For \(0\le m<r-1\) it is injective with image the coefficient-sum-zero hyperplane. For \(r-1\le m\le 2r-2\) it is onto with kernel the all-ones line, by consecutive differences. The even map sends every basis vector to the all-ones vector when \(0\le m\le r-1\), since then every permissible target index lies in \([i,i+r-1]\). It is zero for \(m\ge r\). Thus the images equal the next kernels, including when a space is empty. In degree zero multiplication sums the coordinates for \(L<r\) and vanishes otherwise. This proves exactness.

Apply bimodule Hom into \(T\). The degree-zero cochains are \(S\) by short-loop exclusion. Their boundary is \(\nabla\) with kernel the componentwise constants. Arrow cochains have output length at least one, so their boundary adds \(r-1\) arrows and vanishes. The next map is (6.2), zero also on the socle output \(U_{r-1}\). In cochain degree three only the vertex outputs can have nonzero boundary. To see injectivity there, take a closed word of length \(r+1\). For each rotation read a length-\(2r\) segment of its periodic repetition. The coefficient of the length-\((r-1)\) prefix in the boundary is the sum of the scalars on \(r\) consecutive rotations. Every cut gives that prefix after removing one full lap. If all sums vanish, subtraction gives invariance under shift \(r\) modulo \(r+1\), hence constancy, then zero in characteristic zero. This accounts for every vertex output and proves (6.3). The coordinate equations give the stated component count.

For a strong graph with an arrow, suppose the coefficient of \(v\) in \(f(w)\) is nonzero, where \(f\in K_b\) and \(b>0\). Extend \(w\) on the right by any arrow \(a\). Reading the coefficient of \(va\) in (6.2) forces the first arrows of \(w,v\) to agree and propagates the same nonzero coefficient after shifting both words one step. Iterating \(b\) times makes \(v\) a prefix of \(w\), leaving a closed suffix of length \(r-b\le q\), impossible. For \(b=0\) a closed \(r\)-word requires \(r=N\). At each rotation the same equation forces **every** exit to be its prescribed next arrow, propagating the coefficient around the cycle. Strong connectivity then forces this cycle to exhaust the graph. Conversely one common scalar works on that cycle. A singleton has no positive words. Finally step counting in the cyclic group proves the coefficient formula. \(\square\)

### 6.2. Associativity and a transverse obstruction on every tight interval of width at least two

Use Hochschild cochains of arity \(i\) in Lie degree \(i-1\). For cochains \(f,g\) of arities \(i,j\), write \(f\circ g\) for insertion in all slots \(h=0,\ldots,i-1\) with signs \((-1)^{h(j-1)}\). The bracket is the graded commutator for \(\circ\), and the differential is \([\mu,-]\) for multiplication \(\mu\). Indeed extending a cochain to a consecutive-block replacement on words in the suspended space (letters of degree \(-1\)) gives these signs. Disjoint replacements cancel in the graded commutator, and nested replacements give exactly the bracket. The commutator Jacobi identity follows by expanding the six signed products, and \(\mu\circ\mu=0\) gives a square-zero differential. Expanding the insertions gives the usual Hochschild differential up to the factor \((-1)^{i-1}\). This computes the same cohomology as (6.3). In detail the free two-sided bar resolution is exact by prepending \(1\) as a contraction of its augmented complex. Maps between the two projective resolutions lifting the identity are constructed degree by degree by lifting to the surjection onto cycles. Lifting their composites minus the identity in the same way, subtracting the previous homotopy times the differential at each step, gives chain homotopies to the identities.

For \(\alpha(t)=\sum_{j\ge1}t^j\alpha_j\) the Maurer–Cartan equation is precisely associativity,
\[
   [\mu,\alpha]+\tfrac12[\alpha,\alpha]=0,\qquad
   [\mu,\alpha_m]=-\sum_{i+j=m,\ i,j>0}\alpha_i\circ\alpha_j .
 \tag{6.6}
\]
The right side is closed when all lower equations hold. Indeed for \(\nu=\mu+\sum_{i<m}t^i\alpha_i\), take degree \(m\) in \([\nu,[\nu,\nu]]=0\). Its class in \(HH^3\) vanishes exactly when the next coefficient exists. Changing coordinates by \(1+t^m h\) changes the degree-\(m\) term by a coboundary when all earlier changes are fixed, by expanding the transported product. Thus \(HH^2\) is the tangent quotient. The infinitesimal automorphisms are derivations, with outer quotient \(HH^1\), since the degree-zero Hochschild boundary gives inner derivations.

**Theorem 6.2.** For every \(D\), the associative algebra \(T_r\) is formally rigid exactly when \(P(r,r-1)+\kappa=0\). For \(T_N\) on \(I(qd+1,d)\) every width admits nontrivial flat product deformations. At every \(d\ge2\) there is an explicit plane in \(HH^2\) on which the integrable tangent directions are precisely
\[
                                 xy=0. \tag{6.7}
\]

*Proof.* If \(HH^2=0\), kill successive first nonzero coefficients by the coordinate changes above. Their product converges coefficientwise. For a parallel pair \(w,v\) of lengths \(r,r-1\) define \(\alpha_{w,v}(P,Q)=v\) when the concatenation of the path inputs as words is \(w\), and zero otherwise. This is a cocycle. For three composable positive inputs only total length \(r\) can contribute to the linear associator, and the two inner products then contribute equally. Outer products of a positive path with \(v\) vanish. Vertex inputs cancel by endpoint compatibility, and noncomposable inputs contribute zero.

Its class is nonzero. Multiply the \(r\) arrows of \(w\) from the left in \(\mu+t\alpha_{w,v}\) modulo \(t^2\). The result is \(tv\). Under an infinitesimal change of basis of the original multiplication, the first variation of that product is a sum replacing a single arrow by an arbitrary element of \(T\), since the original product is zero. A term of length \(r-1\) must replace the arrow by a vertex. For an interior arrow this requires a loop, and deleting an end arrow changes an endpoint. No such term can have the prescribed parallel output. This argument separates all the pair classes by the input word and output coordinate. Also \(\alpha_{w,v}\circ\alpha_{w,v}=0\). Indeed \(v\) cannot be a prefix or suffix of \(w\) by looplessness. Thus each such line integrates exactly.

We next treat the extra components that can occur in graphs with sources or sinks. Take \(0<b<r-1\) and a component counted by \(K_b\). Let \(f\) have coefficient one on the component and zero elsewhere. For two composable positive inputs with total length at least \(r\), replace any consecutive \(r\)-word by its image under \(f\) and keep the surrounding words, truncating at length \(r\). Put the resulting binary cochain \(\alpha\) equal to zero on all other inputs. Moving the chosen window one step gives the same output by (6.2), so this prescription is independent of the window. For three composable positive inputs and total length at least \(r\), either linearized grouping gives exactly that replacement on the total word. If the grouped pair reaches length \(r\), the correction is taken on the pair and then multiplied by the remaining input. Otherwise the pair multiplies first and the correction occurs at the outer product. Shorter totals give zero. This proves the cocycle equation, with vertex and noncomposable inputs as above. Its class survives because the first variation on a supported \(r\)-word has a nonzero length-\(b\) coordinate, whereas single-arrow replacement has length at least \(r-1\).

To see why this cocycle also squares to zero, strip common initial and final arrows from each parallel pair. The shorter path cannot disappear, since this would leave a closed path of length \(r-b\le q\). Thus the stripping has a unique result, a pair \(u,v\) with common endpoints and differing lengths. All pairs in the component have this same result. Indeed a two-coordinate equation of (6.2) removes a shared first arrow and appends a shared last arrow, or performs the inverse operation. Every path appearing in a nonzero output of \(\alpha\) contains \(v\). In either nested insertion choose the outer \(r\)-window to contain the entire inner output, possible because the latter has length below \(r\) and is at one end. To contribute it would have to contain \(u\) as well. A word of length at most \(q+1\) has no repeated vertex except possibly its first and last. Consequently any two distinct vertices occur as the start and end of at most one positive subword in that order. The endpoints of \(v\) are distinct by its length, so the required two subwords cannot coexist. This proves \(\alpha\circ\alpha=0\).

Finally \(K_0\) can occur only on isolated directed \(N\)-cycle components. The rotation argument of Theorem 6.1 forces all exits and the identical argument extending on the left forces all entrances. On such a component replace every full turn by \(t\) times the vertex, leaving the other components unchanged. For composable paths the output is their remainder path times \(t^{\lfloor L/N\rfloor}\) for total length \(L\), independent of grouping by Euclidean division. The short paths remain a free basis, and the first variation on a full turn has length zero, impossible under a single-arrow replacement. This proves the rigidity assertion.

For the claimed plane put \(r=N\). Write strings of steps starting at \(0\), with powers denoting repetitions. Use the two pairs
\[
 \begin{array}{c|cc}
        &\text{input}&\text{output}\\ \hline
 f & 1^N & 2\,1^{N-2}\\
 g & 2\,1^{N-1} & 2\,1^{N-3}\,2 .
 \end{array} \tag{6.8}
\]
The sums agree in each row. Let \(f,g\) denote the corresponding cocycles. On the three consecutive segments of lengths \(1,N-1,1\) of the word \(1^{N+1}\) based at \(0\), the coefficient of the second output in \((xf+yg)\circ(xf+yg)\) is \(xy\). The left grouping goes through the first output, whereas the last two segments begin at vertex \(1\). Both adjacent products are zero for \(\mu\). Hence on this triple every Hochschild coboundary of a binary cochain is supported on paths starting with the first arrow or ending with the last. The second output does neither. Thus the obstruction survives in \(HH^3\) for \(xy\ne0\). A different representative of the tangent class can be transported to this one by a first-order change of coordinates. Both axes integrate by the preceding construction. \(\square\)

### 6.3. An \(L_\infty\) model for support and weights

Keep existing arrows present. For each missing off-diagonal arrow \(e\) introduce a variable \(z_e\). For each simple directed cycle \(C\) of length at most \(q\) in the complete loopless digraph let \(F_C=C\setminus E\), nonempty by hypothesis. Use a degree-one space of variables, a degree-two space of equations, and graded skew brackets \(\ell_j\) of degree \(2-j\). On degree-one arguments these are symmetric. Specify them by polarization of
\[
   \sum_{j=1}^{q}\frac{\ell_j(z,\ldots,z)_C}{j!}
                 =\prod_{e\in F_C}z_e . \tag{6.9}
\]
All brackets with any degree-two input vanish. Thus every composition in every higher Jacobi identity vanishes. Polarization here means taking the coefficient of \(t_1\cdots t_j\) after substituting \(\sum t_i z_i\). The Maurer–Cartan equation over a field says exactly that the nonzero coordinates can be adjoined without creating a forbidden closed walk, by extraction of a simple cycle. Boolean points recover actual simple graphs. The same support assertion holds over an integral domain, while nilpotent parameters can encode partial lifts.

**Proposition 6.3.** A single missing \(x\to y\) is killed by the linear bracket exactly when \(\operatorname{dist}_D(y,x)\le q-1\). More generally the first obstruction order along \(z=t a+O(t^2)\) over \(\mathbb Q\) with freely chosen higher terms is the smallest \(|F_C|\) with \(F_C\subseteq\operatorname{supp}a\), or infinity if none exists. For \(I(n,d)\), \(n=qd+1\), the support tangent space for additions is zero. The same interval has no nonzero infinitesimal probability perturbation preserving all scores at least one.

*Proof.* A linear equation occurs precisely for a cycle using one new arrow. The other arrows give the return path, and a shortest return path suffices. For a cycle supported by the proposed additions the leading coefficient at its stated order is a product of nonzero scalars and cannot be corrected. The straight line \(ta\) realizes every smaller order and is an exact solution when the minimum is infinite. On the interval a missing forward step \(h>d\) admits a return in \(\lceil(n-h)/d\rceil\le q-1\) steps. For weights, the uniform law gives score one. An infinitesimal perturbation \(u\) has \(\mathbf1^\top u=0\), so \(Mu\ge0\) forces \(Mu=0\) by the column sums \(n\). Since \(M\equiv I\bmod q\), it is invertible. The same argument gives global uniqueness for the score inequalities. \(\square\)

For an explicit coupling, let \(X\) vary the off-diagonal entries of \(A\), using \(z\) on missing arrows, and keep old entries nonzero. At an equalizer \(Mw_0=c_0\mathbf1\), \(\mathbf1^\top w_0=1\), add degree-one variables \(u,\gamma\) and central degree-two equations
\[
 \mathbf1^\top u=0,\qquad
 Mu+qXw_0+qXu-\gamma\mathbf1=0. \tag{6.10}
\]
Polarizing as in (6.9) defines the enlarged brackets. The equations describe normalized equalizers for the perturbed matrix, with positivity imposed separately over the reals. The transposed equations describe the dual law. Near a tight interval both laws stay positive since the matrix remains invertible and the normalized inverse vectors vary continuously from the uniform law. Pairing the two equalizers gives their common value. On \(X=tH\), summing the linearized primal equations gives
\[
                  v'(0)=\frac{q}{n^2}\mathbf1^\top H\mathbf1 .
 \tag{6.11}
\]
Here the value is for the perturbed payoff matrix. For arbitrary one-sided **decreases** of old arc entries with at least one strict decrease and no additions, the value drops strictly below one. Indeed an attaining probability with all new scores at least one would meet the original inequalities and hence be uniform, contradicting a decreased row. This includes actual arc deletions.

Consequently the same intervals have rigid support for additions, rigid optimal laws, and nonrigid multiplication with the obstruction (6.7) at width at least two. On a fixed support the independent multiplication problem can be included by direct sum with (6.6). For a changed support the path spaces and (6.3) must be taken on the resulting graph.

## 7. Three certificates from the resolutions

The following tests use different data. The first keeps permissible cuts of relations. The second uses the simultaneous change of volume on a space of diagonal products. The third keeps only separate collision counts in neighboring homological degrees. All give upper bounds by producing a probability on the rows. None assumes any CH instance on a smaller graph.

### 7.1. Rank of cuts of the return operations

For \(x\ne z\) cut a based return relation at \(z\). Its two parts multiply in the quadratic dual of \(T_2\), and the resulting word has nonzero diagonal \(B_N\) on its letters in \(T_N\). Denote by \(C_{xz}\) the space on these marked cuts. Its dimension and a test for nonzero support are
\[
      c_{xz}=\sum_{j=1}^{N-1}(A^j)_{xz}(A^{N-j})_{zx},
      \qquad c_{xz}>0\ \Longleftrightarrow\
                     \rho(x,z)+\rho(z,x)=N,                        \tag{7.1}
\]
where \(\rho\) is directed distance, possibly infinite. Concatenation gives the count, with at most one occurrence of \(z\) per based return, and short returns are forbidden. Put \(c_{xx}=0\). Equivalently these are the mixed derivatives at one of the squarefree polynomial summing the products of vertex variables around the unbased diagonal relation words.

Choose positive integers \(a_x\), with total \(T\). For each target \(y\) put \(U_y=V\setminus(\{y\}\cup I(y))\). Consider the matrix
\[
 \Phi_y:\ \bigoplus_{x\in I(y)} k^{a_x}\otimes k^{q-1}
        \longrightarrow \bigoplus_{z\in U_y} k^{a_z}.               \tag{7.2}
\]
For each scalar entry of its \(z,x\) block sum distinct indeterminates, one per basis cut in \(C_{xz}\), using fresh variables for each entry. Take rank over the rational function field. This is the general linear contraction of the cut spaces with independent coefficients in the indicated multiplicity spaces. In particular a missing cut forces a zero block. A successful choice on one target need not be used on a different target.

**Theorem 7.1.** Suppose every \(\Phi_y\) is injective. This is equivalent to the following conditions for all \(X\subseteq I(y)\).
\[
 (q-1)a(X)\le
 a\{z\in U_y:\text{some }x\in X\text{ has }c_{xz}>0\}.
                                                                    \tag{7.3}
\]
Write \(s_y=\dim\operatorname{coker}\Phi_y\). Then
\[
 \mathbf1^t w-\min Mw\ \ge\ T^{-1}\sum_y s_y w_y\quad(w\ge0).
                                                                    \tag{7.4}
\]
Equality \(v_q=1\) occurs precisely when all maps are isomorphisms and \(M^{-1}\mathbf1>0\). Then the unique optimal laws are \(a/T\) on rows and \(M^{-1}\mathbf1\) on columns. In particular with unit multiplicities in both orientations passing the test, equality is equivalent to double regularity of degree \((n-1)/q\). With positive multiplicities passing in both orientations and all maps square in both, the two multiplicity laws are the unique optimal pair.

*Proof.* A minor is nonzero just when there is a matching of its column and row copies, since different determinant terms use disjoint monomials. The condition that every column subset has at least its size in available rows reduces to (7.3) by completing each represented group of identical supports. To see sufficiency directly, take a maximal-size matching and grow alternating paths from any unmatched column. If no free row is reached, all reachable rows match into the reached columns, which include an unmatched one. This violates the subset condition. A free row gives an augmentation, proving the rank assertion. Subtracting dimensions gives \(s_y=T-a_y-q\,a(I(y))\). Pair with \(w\) and average the row scores to get (7.4). Lemma 1.1 forces every slack to vanish at equality. Conversely square maps imply \(M^ta=T\mathbf1\), so \(M^{-1}\mathbf1\) has sum one by pairing. Positivity makes it a matching primal. For the reverse statement, a passing reverse test gives \(Mw'\le\mathbf1\) for a positive law \(w'\). When the forward maps are square, pairing with \(a/T\) makes every reverse inequality tight. The double-regular assertion follows. \(\square\)

The positivity clause can be tested by the signs of the row sums of the adjugate relative to the determinant. There is no prescribed path through the selected cuts, nor must the target \(y\) occur in the same relation as \(x,z\). This last freedom is essential in §8. On every tight interval all distinct pairs occur together in a return, since the two distances are ceilings of complementary advances divided by \(d\) and sum to \(N\). Unit multiplicities make every map square with full generic rank.

### 7.2. Tilted minors of the diagonal higher product

Keep one rotation of each diagonal relation word, and choose a real rank-\(h\) matrix \(R\), \(h\ge1\), with \(h\) rows and these words \(\gamma\) as columns. Equivalently apply \(h\) linear functionals to the independent outputs in Theorem 4.2. Require the nonzero columns to cover every vertex by their cycles. For variables \(X_x\) define the squared volume polynomial
\[
 F(X)=\det\!\left(R\,\operatorname{diag}
         \left(\prod_{x\in\gamma}X_x\right)R^t\right)
   =\sum_{|B|=h}\det(R_B)^2\prod_x X_x^{b_B(x)},\qquad
 b_B(x)=\#\{\gamma\in B:x\in\gamma\}.                               \tag{7.5}
\]
The equality follows by expanding both determinants in the product, with repeated columns canceling by alternation. This formulation permits rational squared coefficients without representing square roots in computations. Write \(F(1)\) for evaluation on all ones. A basis means a nonsingular column selection.

**Theorem 7.2.** Suppose one real \(\lambda>1\) works at all targets in
\[
       F\big((\lambda^{M_{xy}})_{x\in V}\big)
                      \le\lambda^{hN} F(1) \qquad(y\in V).          \tag{7.6}
\]
Then \(v_q\le1\). More precisely a dual law is \(p_x=\partial_x F(1)/(hN F(1))\). Equality occurs precisely when the nonzero columns are just one basis \(B\),
\[
                  M^t b_B=hN\mathbf1,\qquad M^{-1}\mathbf1>0.       \tag{7.7}
\]
In that case both laws are unique. In rank one equality is equivalent to \(D=C_N\). For a fixed matrix, existence of such a \(\lambda\) is equivalent to the following targetwise rule. Either the mean basis load at that target is strictly below \(hN\), or **every** basis has load exactly \(hN\).

*Proof.* Use the probability of a basis proportional to \(\det(R_B)^2\). Each nonzero column belongs to a basis by extending an independent singleton, so \(p=\mathbb E b_B/(hN)\) is positive. At \(y\) the quotient in (7.6) is the mean of \(\lambda^{(M^tb_B)_y}\). Strict convexity bounds this below by the exponential of the mean load, with equality exactly for a constant load. This proves the dual bound and necessity of the targetwise rule. A strict mean inequality gives (7.6) for \(\lambda>1\) sufficiently near one by differentiation at one. There are finitely many targets.

At \(v=1\) Lemma 1.1 forces all means tight, hence \(M^tb_B=hN\mathbf1\) for every basis. Invertibility makes all \(b_B\) identical. A nonzero column outside a basis has a nonzero coefficient on some basis column and can replace it. Equality of the two visit vectors would force equal vertex sets for the exchanged cycles. An \(N\)-cycle has no chord since a chord closes a shorter return. Thus its vertex set determines it up to rotation, excluding the exchange. This proves the necessity of (7.7) and the single basis. Sufficiency follows by pairing as in Theorem 7.1. In rank one a single covering cycle exhausts the graph and is chordless, and the converse follows by uniformity. \(\square\)

There is a particularly simple rank-one implementation. Give each word a coefficient \(c_\gamma\ge0\), use \(R_\gamma=\sqrt{c_\gamma}\), and put \(k_\gamma(y)=\sum_{x\in\gamma}M_{xy}\). The test is just
\[
             \sum_\gamma c_\gamma\lambda^{k_\gamma(y)}
                      \le\lambda^N\sum_\gamma c_\gamma.             \tag{7.8}
\]
It measures the entire distribution at a fixed positive tilt. A binding mean with any spread fails at every positive tilt, even when the untilted law certifies CH. This explains the adjustment of coefficients in §8.3.

The rank-one and cut tests are incomparable. Tight intervals of width at least two pass the cut test at equality, hence fail (7.8). Conversely take \(q+2\) disjoint \(N\)-cycles and add all arrows from the first cycle to one vertex of the second. No new return is created. At that target the sum of the unit cycle loads is \(N+qN\), strictly below \((q+2)N\), and all other sums are \(N\). The targetwise rule gives (7.8). At the same target no vertex of the first cycle can use a cut outside the predecessors. This violates (7.3) for all positive multiplicities.

### 7.3. A test using only collisions of adjacent syzygies

Let \(s\ge1\). Let \(a_y,b_y\) count endpoint multiplicities in homological degrees \(2s,2s+1\) of \(T_N\), respectively. Use \(a'_x,b'_x\) for the corresponding start counts. Assume both \(a,a'\) positive. Retain for each vector \(z\) only the \(n\) collision numbers \(P_j(z)=\sum_i z_i^j\), \(1\le j\le n\). These count ordered tuples of pure generators sharing one endpoint, repetitions allowed. Set \(E_0=1\) and
\[
  j E_j=\sum_{l=1}^j(-1)^{l-1}E_{j-l}P_l(z),\qquad
  L(z)=\text{largest root of }\sum_{j=0}^n(-1)^j E_j X^{n-j}.     \tag{7.9}
\]
Indeed logarithmic differentiation of \(\prod_i(1+z_it)\) gives this recursion, so \(L\) is an integer, the maximum of the forgotten entries. No alignment between the four multisets is used.

**Theorem 7.3.** Put \(T=P_1(a)=P_1(a')\). The test
\[
                  \max\{L(a)+qL(b),L(a')+qL(b')\}\le T              \tag{7.10}
\]
implies weighted CH, with equality exactly on doubly regular graphs of degree \((n-1)/q\). Either half alone in the terminal orientation \(L(a)+qL(b)\le T\) suffices for the upper bound. With that half alone equality is equivalent to constant \(a,b\), \(a_y+qb_y=T\) and \(M^{-1}\mathbf1>0\).

*Proof.* At an even syzygy the next tail in (2.3) is exactly one arrow. Thus \(b=A^ta,\ b'=Aa'\). The law \(a/T\) gives the asserted upper bound. At equality every column binds by Lemma 1.1, forcing both individual maxima simultaneously in every column. This proves the one-sided assertion by the same pairing converse as before. The other half gives \(Ma'\le T\mathbf1\), and pairing forces equality there as well. Constancy in both pairs gives the two regularities and \(n=1+q d\). Conversely on such a graph both walk counts in a given length are constant and both uniform laws bind. \(\square\)

The restriction \(s\ge1\) excludes the degree-zero test. This criterion works even when there are no diagonal \(N\)-products, for example on every directed circuit of length greater than \(N\). The following family shows why the later syzygies can help.


**Example 7.4 (both uniformity and return products fail).** Set \(d=100q,\ L=4qd,\ m=2L\). Take the interval with steps \(1,\ldots,d\) modulo \(L\) and, disjointly, a directed \(m\)-cycle \(s_0,\ldots,s_{m-1}\). Add the arrows
\[
 s_i\to s_0\quad(2N\le i\le m-2N),\qquad
                 0\to s_0,\qquad s_{2N}\to0.                       \tag{7.11}
\]
This is strong. Inside the interval a return takes at least \(4q>N\) steps. Every other return must pass \(s_0\) and then take at least \(2N\) steps before turning or leaving the cycle. Hence both tests using return products are unavailable. The uniform dual fails since \(q(m-4N+1)>3L\).

For length \(j=N,N+1\) every start count is at most \((d+1)^j\) by the outdegree bound. The same bound holds at every end. Indeed up to length \(N+1\), interval endpoint counts are bounded by \((d+1)^j\) by induction, since incoming degree there is at most \(d+1\) and the counts at \(s_{2N}\) are one. Each sparse predecessor of \(s_0\) also has count one through length \(N\), by its deterministic backward segment. The count at \(s_0\) for \(1\le j\le N+1\) is therefore at most \(m+(d+1)^{j-1}\). Other sparse endpoints copy an earlier hub count or have count one. Since \(m\le d^2\) this suffices at the two indicated lengths. Thus at \(s=1\) in (7.10) the upper bound is
\[
     (d+1)^N(1+q(d+1))< Ld^N\le T,\tag{7.12}
\]
using \((1+1/d)^N\le(1-N/d)^{-1}<2\) by the binomial theorem and counting only the internal interval words on the right. This proves a strict certificate in the absence of any closed \(N\)-word.

## 8. Prime families outside four earlier tests

### 8.1. Two modifications of a cyclic construction

We use the deleted-matching construction of [Pillar 22, Theorem 6.3](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md) as an ambient graph. The changes below destroy both regularities and strand a predecessor in a reverse ball. The prices must also handle two exceptional centers at a single root.

Put \(d=16q,\ L=qd+1,\ g=N=q+1,\ D_0=L+d-1\). Write \(C_i=\{i\}\times\mathbb Z_L\) for \(i\in\mathbb Z_g\). In the ambient graph take
\[
 (i,a)\longrightarrow(i,a+s)\quad(1\le s\le d),\qquad
 (i,a)\longrightarrow(i+1,b)\quad(b\ne a).
 \tag{8.1}
\]
Both degrees are \(D_0\). In **both** variants delete \((0,-d)\to(0,0)\). Make one further change in each.
\[
 \begin{array}{c|l}
 D^+&\text{restore }(q,1)\to(0,1)\\
 D^-&\text{delete }(q,1)\to(0,0).
 \end{array}                                                     \tag{8.2}
\]
In particular \(D^+\) has a column whose load at the uniform row law is exactly one, since \(1+q(D_0+1)=gL\).

**Theorem 8.1.** Both digraphs are strong, prime, nonnormal and irregular in both degrees. Both belong to \(\mathrm{QFree}(q)\). They fail the exterior and surviving-word tests of Pillar 3, the closed-support fractional packing test \(U_R\) of Pillar 15 even after reversal, the recursive positive stochastic criterion of Pillar 32 in all ranks with arbitrary permitted labels, and both the reverse-chain and interval-target tests of Pillar 34.

**Proof of the graph properties.** A return using crossings needs at least \(g\) crossings. A positive internal walk of at most \(q\) steps advances between 1 and \(qd<L\). Internal unit steps and nonempty forward joins give strong connectivity. The tail \((0,-d)\) has outdegree \(D_0-1\) and indegree \(D_0\), so the diagonal entries of \(AA^t\) and \(A^tA\) differ there. The head \((0,0)\) loses one or two incoming arcs, and other unaffected vertices keep both degrees.

Recall that an outside vertex must see a module uniformly in each direction. Two members of the same layer with distinct labels force a member of the next layer, because their sets of missing forward labels are distinct even at the exceptional join. For a module meeting two different layers, choose two occupied layers \(C_i,C_j\) with \(i-1\ne j\), interchanging their roles if needed. All but at most two vertices in \(C_{i-1}\) hit a fixed member in \(C_i\) and miss the member in \(C_j\). Thus at least \(L-2\) members lie in one layer. From any \(k\ge3\) members in one layer, at least \(k-1\) of their own labels are missing from their corresponding forward rows. Each such label is hit by another member since a forward column misses at most two tails. It therefore belongs to the module in the next layer. At every ordinary join all \(k\) labels propagate. One circuit gives at least \(L-3\) members in every layer. An outsider would hit a member in the next layer and miss one in the previous layer. This proves primality.

**Fractional prices and consequences.** Fix a vertex \(r\), rotate the layer indices to put it in layer 0 and allow every center whose open row misses \(r\). We show that no nonnegative combination of these rows of total coefficient \(q\) has all column loads at most one. The argument also applies to the reverse digraph with reversed layer order. In either orientation every row and column of a forward join misses at most two labels. If a column misses two tails then their labels are consecutive. Internal steps in the reverse orientation have the opposite sign.

Set
\[
 h=d-2,\qquad \alpha=\frac1{2q},\qquad
 \beta=\frac{1-h\alpha/(L-1)}{L-2}.                              \tag{8.3}
\]
In layer 0 reserve \(r\) and also any other label missed by a forward row of an eligible tail in layer \(q\). At most one additional label is reserved, since the join has at most one row missing two labels. Give layer 0 total price \(\alpha\) uniformly outside the reserved set, and each vertex in layers \(1,\ldots,q-1\) price \(\beta\). The eligible tails of layer \(q\) are at most two. They have at least \(h\) common internal successors, since consecutive intervals of length \(d\) overlap in \(d-1\) labels and only one internal arc was removed. On any \(h\) such successors put the remaining price \(1-\alpha\) uniformly. If there are no eligible tails in this layer use any \(h\) vertices there.

Each eligible row costs at least one. In layer 0 an eligible row misses \(r\), so it has at least \(d-2=h\) priced internal heads. The lower bound is \(h\alpha/(L-1)+(L-2)\beta=1\), and in layer \(q\) the row sees both priced portions of total \(\alpha\) and \(1-\alpha\). At a middle layer \(1\le i\le q-2\) the lower bound is \((L-2+h)\beta\), and at \(q-1\) it is \(h\beta+(1-2/h)(1-\alpha)\). Indeed
\[
 h\beta\ge\frac{15}{16q}\frac78>\frac{1}{2q}+\frac{2}{15q}
 \ge\alpha+\frac{2}{h}\ge\frac{h\alpha}{L-1}.
 \tag{8.4}
\]
Here \(h\ge15q\), \(h/(L-1)\le1/q\), and \(1/(2q^2)\le1/8\). Both lower bounds thus suffice. The total price is \(1+(q-1)L\beta<q\), because \(h\alpha>2\). Pairing prices with the putative column loads would give a total at least \(q\) and strictly less than \(q\).

This rules out even a single row of [Pillar 15, §5](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md)'s \(U_R\), hence any nonempty closed support. In particular there are no \(q\) disjoint open rows missing a prescribed root. This excludes [Pillar 3, Theorems 7 and 9](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md), since a surviving window of \(q\) tails gives such rows at its first tail. An infinite surviving word would contain a window. The scalar bypass bound there also fails directly. If \(\delta\) is the minimum outdegree, every internal arrow has at least \(L-4\) common forward heads with its target. Each gives a two-step bypass of the corresponding crossing. Already the number of these bypasses divided by \(\delta\) exceeds one, since every vertex has an internal arrow and \(\delta<|V|\). A map to any tight interval \(I(qe+1,e)\) would also give such rows. Starting at any vertex, repeatedly choose a vertex at the furthest occupied position within the next \(e\) steps. This is possible because there is no sink. The next \(q\) successive half-open intervals of advance contain the images of all heads of their respective starting rows, are disjoint and miss the starting position since the total advance is at most \(qe\). This excludes the interval-target criterion of [Pillar 34, §7](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md).

The prices exclude a whole range in the movable-diagonal test of Pillar 15, §6. Set \(\eta=(q-1)(1-L\beta)>0\). For singleton cells even one row \(u^t((1-\epsilon)I+qA)+\epsilon e_r^t\le\mathbf1^t\), \(u\in\Delta_V\), requires \(1-\epsilon\ge\eta\). Indeed column \(r\) gives \(q u(I(r))\le1-\epsilon\). Pairing with the displayed prices of total at most \(q-\eta\) gives \(q(1-u(I(r)))\le q-\eta\). The same argument applies to the shortened layer in §8.3. No separation at arbitrarily small positive protection is possible at strict slack, since using a strict dual for every row works then.

**Reverse chains.** Write \(x=(0,0)\), \(y=(0,1)\). Then \(x\to y\) and \(I(x)\subseteq I(y)\), where \(I(u)\) denotes incoming neighbors. The internal predecessor exclusive to \(x\) was removed. The change at the exceptional join ensures the same inclusion externally. In the reverse ball rooted at \(y\), the rank-one vertex \(x\) has no extension to rank two. No positive multiplicities permit all rank-one copies to begin full chains, as required by [Pillar 34, Theorem 6](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md).

**Positive stochastic diagrams.** We record the needed consequence of [Pillar 32, §6.1](../astra_datg32_derived_directed_sheaves_and_categorified_allq/report.md). In the absence of sinks a successful first stage requires a cyclic list of nonempty proper subsets, with complete joins from each set \(U\) to the next \(V'\). Necessarily
\[
 x\in U,\quad y\in V'\quad\Longrightarrow\quad
                    O(x)\cap O(y)\subseteq V'.                    \tag{8.5}
\]
Indeed a common successor \(z\) cannot lie in \(U\) by the absence of digons. The shortcut \(x\to z\) factors through \(y\). Its label is at least the label of \(x\to y\) by left invariance and nonnegativity. Equality makes \(y\to z\) neutral by cancellation. Strict positivity of the second stochastic matrix puts the image simplex for the shortcut in the relative interior of the first image simplex, since every resulting column uses all columns of the first with positive coefficients. Either label case forbids \(z\) outside \(U\cup V'\) by the selection rule there.

An internal selected pair \(x,y\in C_i\) would put at least \(L-4\) common forward heads in \(V'\) by (8.5). A common successor of these heads and \(y\) must be in \(C_{i+1}\), where it has internal indegree at most \(d<L-4\). This precludes the next nonempty set. Hence every selected pair crosses and successive sets lie in single successive layers. Fix \(x\in U\). Starting at any \(y\in V'\), (8.5) forces into \(V'\) every forward head of \(x\) reachable through internal arcs among those heads. At most two labels are absent, so advancing by steps of lengths 1, 2 or 3 visits all the remaining labels in cyclic order. All three steps survive. Thus every set in the list has at least \(L-2\) members. But a set of this size has at most three common forward heads, since all except at most one of its members miss their own label. This contradiction excludes every rank. \(\square\)

The separation concerns the specified hypotheses. In particular Pillar 15 also allows a whole-graph game dual as an input to its general diagonal allocation. No graph with a successful dual can be separated from that unrestricted option.

### 8.2. Applying the three criteria

**Theorem 8.2.** Both \(D^+\) and \(D^-\) pass the cut-rank and rank-one volume tests. The graph \(D^-\) also passes the two-sided collision test at \(s=1\). Both have \(v_q<1\).

*Proof.* We give the cut estimate also for the graph \(D^*\) of §8.3, in which \((1,3)\) is removed from \(D^+\). From any fixed vertex at most \(B=2q+4\) **other** vertices have \(c_{xz}=0\). In different layers a transversal cycle through the pair can be completed whenever prescribed adjacent positions have the required crossing. Fill the remaining positions successively, avoiding at most two exclusions from each filled neighbor. The possible failures at prescribed positions exclude at most four vertices. In the same layer take the two complementary advances. Unless one is a multiple of \(d\), each shortest path can put its unique step smaller than \(d\) first or last. The two choices have disjoint interiors and no common arrow when there is more than one step, by their different residues modulo \(d\) along the lifted segment. Thus one choice avoids the one missing vertex or the one missing length-\(d\) arrow in that layer. A single shorter step is intact. The two lengths sum to \(N\). The two exceptional directions exclude at most \(2q\) labels. This proves the estimate, symmetrically in \(x,z\).

For any rational visit masses \(7/8\le a_x\le2\), allowing a common rescaling, suppose \(a_y+q\,a(I(y))\le T\) everywhere. Then (7.3) follows. For \(|X|>B\) the union covers \(U_y\) by symmetry, so the assumed bound suffices. For \(1\le |X|\le B\) the right side is at least
\[
             \tfrac78\big(qL-d-2-B\big)>2(q-1)B,\tag{8.5a}
\]
since \(|V|\ge(q+1)L-1\), \(|I(y)|\le L+d\), \(L=16q^2+1\), \(B\le4q\), and \(q\ge2\). On \(D^\pm\) use unit masses. All columns satisfy the bound and some have strict slack, proving the first certificate and strictness by Lemma 1.1.

For (7.8) take the \(L\) transversal cycles \(\gamma_s\) visiting \((i,s+i)\) for \(0\le i\le q\). Even on \(D^-\) the last crossing cannot be the deleted one, since the final pair of labels is \((s+q,s)\) with \(q\ne1\bmod L\). With unit coefficients the column deficits are at least \(q\) except at the one binding target \((0,1)\) on \(D^+\). There decrease the coefficient of \(\gamma_0\) by \(1/8\). Its load at that target is \(2q\), increasing the deficit to \((q-1)/8\). Elsewhere the loss is at most \(N/8\). All deficits are now at least \(q/16\). Thus the estimate (8.10) below proves (7.8) on both graphs at the same explicit tilt.

Finally \(D^-\) is obtained by deleting two arrows in a doubly \(D_0\)-regular graph. At any specified position of an \(N\)-word each arrow occurs \(D_0^{N-1}\) times by independent choices before and after it. Thus
\[
 T\ge gL D_0^N-2N D_0^{N-1}>(1+qD_0)D_0^N,\tag{8.5b}
\]
since \(gL-1-qD_0=q\) and \(qD_0>2N\). Each marginal of length \(j\) is at most \(D_0^j\) by deletion and positive by strength. This proves (7.10). \(\square\)

### 8.3. A prime separation where the uniform law fails

**Theorem 8.3.** Delete the vertex \((1,3)\) from \(D^+\) and call the induced graph \(D^*\). The conclusions of Theorem 8.1 persist. The uniform row law fails, yet a positive combination of diagonal arity-\(N\) products satisfies the strict exponential test.

**Graph properties.** Freeness is hereditary. Unit steps, jumping over the one missing label by step two when necessary, keep each layer strong. The joins still connect successive layers. At \((0,-d)\) the degrees are \(D_0-2\) outgoing and \(D_0\) incoming, since \(-d\ne3\bmod L\). At \((q,1)\) the outdegree is \(D_0+1\), and at \((0,1)\) the indegree is \(D_0+1\). This proves nonnormality and both irregularities, and the last column has uniform load
\[
                 \frac{1+q(D_0+1)}{gL-1}=\frac{gL}{gL-1}>1 .
                 \tag{8.6}
\]

Among the vertices actually present each forward row or column misses at most one, and each join has at most one full row. The missing sets of distinct rows of one join remain distinct. Thus a same-layer pair in a module still forces an additional layer. Two occupied layers force at least \(L-2\) vertices in a predecessor layer by the argument of Theorem 8.1. Propagating a set of at least three labels to the next layer forces all its own labels there, except possibly the label 1 at the restored join or 3 at the join entering the shortened layer. One circuit therefore forces at least \(L-4\) members in each layer, leaving no possible outsider.

The prices (8.3) work unchanged in either orientation. There is at most one eligible previous-layer tail and hence no extra label to reserve besides the root. Each row has at least \(d-1\) internal heads and \(L-2\) forward heads. The root layer price per nonroot vertex is at least \(\alpha/(L-1)\), and the total price is at most the old upper bound. Thus all lower bounds in (8.4) and the exclusions from fractional packing persist. The same pair \((0,0),(0,1)\) witnesses the reverse-chain failure. An internal selection in (8.5) would force at least \(L-3\) common forward heads, too many for a common internal successor. For crossing selections, the absent vertex together with one missing forward head still leaves at most two gaps in the label set of a forward row. Steps 1 through 3 among the surviving vertices force a whole such row into the next set. Once again every set has size at least \(L-2\) and at most three common forward heads, an impossibility.

**Return products.** In the undeleted graph let \(\gamma_s\) visit \((i,s+i)\) at each position \(i=0,\ldots,q\) and then return to \((0,s)\). The last step changes the label by \(-q\ne0\bmod L\). Start with coefficient one on each of these \(L\) cycles. Replace the broken cycle \(\gamma_2\) by the equally weighted average of its \(L-3\) repairs
\[
          (1,3)\rightsquigarrow(1,b),\qquad
                    b\in\mathbb Z_L\setminus\{2,3,4\}.
          \tag{8.7}
\]
The two neighboring labels are 2 and 4, so every repair uses present arcs. All these words give nonzero diagonal higher products. Each layer has total visit mass \(L\), each vertex outside layer 1 has visit mass one, and surviving vertices in layer 1 have masses between 1 and \(1+1/(L-3)\).

For a target \(u\) put \(k_\gamma(u)=\sum_{x\in\gamma}([x=u]+q[x\to u])\). The deficit of a combination with coefficients \(c_\gamma\) is \(\sum_\gamma c_\gamma(N-k_\gamma(u))\). Before the final adjustment the total coefficient is \(L\). At
\[
                      y=(0,1),\qquad z=(2,3)                      \tag{8.8}
\]
the deficit vanishes. Each receives all the visit mass from the preceding layer and has internal load \(1+qd=L\). Every other target misses at least one unit from its preceding layer, as its matching predecessor exists and the joining arc is absent. Its internal load including the diagonal is at most \(L+L/(L-3)\). Its deficit is therefore at least \(q-L/(L-3)\).

Now reduce the coefficient of \(\gamma_0\) by \(1/8\). It contributes \(2q\) at both targets in (8.8), since it contains the internal predecessors \((0,0)\) and \((2,2)\) as well as the respective crossing predecessors. The new coefficients have full vertex support and become integral upon scaling by \(8(L-3)\). Before scaling they satisfy, at every target,
\[
 \sum_\gamma c_\gamma(N-k_\gamma(u))
 \ge \min\left\{\frac{q-1}{8},\ q-\frac{L}{L-3}-\frac{q+1}{8}\right\}
 \ge\frac q{16}.                                                  \tag{8.9}
\]
For the last inequality use \(L\ge65\) and \(q\ge2\). Each word visits just one vertex per layer, so \(0\le k_\gamma(u)\le2q\). For \(0<t\le1/(100qL)\) the binomial theorem gives
\[
 (1+t)^k\le1+kt+\frac{(2qt)^2}{1-2qt}\le1+kt+5q^2t^2
                  \qquad(0\le k\le2q).\tag{8.9a}
\]
Consequently
\[
 \sum_\gamma c_\gamma\big((1+t)^N-(1+t)^{k_\gamma(u)}\big)
 \ge \frac{qt}{16}-5Lq^2t^2>0.                                   \tag{8.10}
\]
This proves the strict test and hence strict weighted CH on \(D^*\). \(\square\)

The masses of §8.3 are between \(7/8\) and \(1+1/(L-3)\). After integral scaling they therefore also satisfy the cut criterion by the estimate in §8.2. The two relation tests apply on a common strong prime separation where even the uniform column bound fails. In particular these tests can use different cuts through different targets without requiring any complete join of the prime graph.

## 9. Blindness of both marginal Betti tables and sharp recovery

A path recorded with its initial vertex and a path recorded with its terminal vertex give two different refinements of a scalar Hilbert coefficient. Even retaining both separate refinements in every degree leaves a gap. The following switch preserves both and also all closed-walk counts summed over the root. This strengthens the per-start walk phenomenon in [Pillar 62, §9](../astra_datg62_directed_infinity_categories_quasicategories_segal_allq/report.md).

### Theorem 9.1. A switch invisible at both ends separately

Put \(n=2q+1\). There are strong prime graphs \(D_S\) indexed by \(S\subseteq\mathbb Z/n\) on the same \(4n\) vertices. Writing \(A_S\) for their adjacency matrices, the following data are independent of \(S\) for every \(j\ge0\).
\[
 A_S^j\mathbf1,\qquad \mathbf1^t A_S^j,\qquad
 \operatorname{tr}(A_S^j),\qquad \det(I-t A_S).
 \tag{9.1}
\]
For the free path algebra, the radical-square-zero algebra and every pure walk truncation by \(J^r\), \(r\ge2\), the scalar Hilbert series, the series of their homogeneous duals, and the bigraded Tor and Ext dimensions agree throughout the family. The separate left and right vertex multiplicities agree as well. For each fixed algebra choice the minimal Yoneda structures have the same formality status. Yet
\[
              v_q(D_\varnothing)=1,\qquad
              v_q(D_S)<1\quad(S\ne\varnothing).
 \tag{9.2}
\]
In particular the pair with \(S=\varnothing,\{0\}\) is neither isomorphic nor opposite.

**Construction.** Use four vertices \(c_i,x_i,y_i,z_i\) for each cyclic index \(i\). The initial out-sets are
\[
\begin{array}{c|lllll}
 c_i&c_{i+1}&c_{i+2}&x_i&y_i&z_i\\
 x_i&c_{i+2}&c_{i+3}&c_{i+4}&z_i&z_{i+1}\\
 y_i&c_{i+1}&c_{i+2}&c_{i+3}&z_{i+1}&z_{i+2}\\
 z_i&c_{i+2}&c_{i+3}&c_{i+4}&z_{i+1}&z_{i+2}.
\end{array}
\tag{9.3}
\]
For each \(i\in S\) exchange the targets of \(x_i\to c_{i+4}\) and \(y_i\to z_{i+2}\). All rows remain simple, since \(n\ge5\).

**Freeness and primality.** Every vertex reaches the core \(C=\{c_i\}\), which contains a directed Hamilton cycle on its own vertices and reaches all others. In a closed walk compress every visit through \(x_i\) or \(y_i\) into a length-two step starting at its unique predecessor \(c_i\). Give \(c_i\) height \(i\) and \(z_i\) height \(i+2\) modulo \(n\). A compressed step advances by 1 through 4. An uncompressed step advances by 0 through 2, with zero possible only on \(z_i\to c_{i+2}\). Thus the total advance is a positive multiple of \(n\) bounded by twice the original length. This proves freeness.

The core is prime. If a module there contains two nonconsecutive vertices, the immediate cyclic predecessor of the first distinguishes them and must join the module. Given consecutive members \(c_i,c_{i+1}\), the tail \(c_{i-2}\) distinguishes them. Now \(c_{i-1}\) is hit by \(c_{i-2}\) and missed by \(c_i\). This propagates backwards through the core. The intersection of a module of the whole graph with the core is a core module. If the intersection consists of just \(c_j\), any additional member has only one core predecessor, whereas \(c_j\) has two. At least one of the latter distinguishes the pair from outside, a contradiction. If the entire core belongs, every remaining vertex distinguishes core members by its unique incoming arc from the core. Finally a module disjoint from the core must lie in a single triple \(x_i,y_i,z_i\) by those same incoming arcs. The vertex \(z_{i-1}\) distinguishes \(z_i\) from either of the other two, and \(c_{i+1}\) receives from \(y_i\) alone among the pair \(x_i,y_i\). This proves primality.

**Walk and homology calculations.** Write \(A=A_\varnothing\), \(\Delta=A_S-A\). With coordinate vectors indexed by vertices,
\[
 \Delta=\sum_{i\in S}(e_{x_i}-e_{y_i})(e_{z_{i+2}}-e_{c_{i+4}})^t,
 \qquad A\Delta=\Delta^2=0,
 \qquad A_S^j=A^j+\Delta A^{j-1}\quad(j\ge1).
 \tag{9.4}
\]
Indeed the two columns at \(x_i,y_i\) coincide and neither of these types occurs among changed targets. The power identity follows by multiplication. All rows have sum five and \(\mathbf1^t\Delta=0\), which proves the two marginal assertions. Cyclic invariance of trace annihilates the correction for \(j\ge2\), and \(\Delta\) has zero diagonal. The determinant assertion also follows directly by factoring \(I-t A_S=(I-t A)(I-t\Delta)\), since a square-zero operator has determinant one after subtracting its multiple from the identity.

Every length-\(j\) walk count in total is \(4n\,5^j\). Truncation retains the degrees below its cutoff and its homogeneous dual retains all words in the dual arrows. For the free path algebra the dual retains just degrees zero and one. The walk resolutions therefore give the same Betti tables even with either endpoint marked separately, exchanging ends when taking a dual. In the quadratic and free cases the Yoneda structures are formal. In each pure truncation of order \(r>2\) a word of length \(r\) exists, hence the higher relation operation obstructs formality. These claims concern the indicated walk algebras. A quotient that singles out particular relations can carry additional information.

**The game.** Let \(u\) be uniform on \(C\) and zero elsewhere. Its dual loads are 1 on \(C\) and \(q/n\) off it. As a primal law it gives 1 on \(C\) and \(3q/n\) off it before any switch. A switched \(x_i\) earns only \(2q/n<1\). If any law attained a minimum of at least one, pairing with \(u\) would force it to be supported on \(C\) and to bind every core row. The core matrix \(F=I+qA_{D_S[C]}\) has determinant 1 modulo \(q\), so this law must be \(u\). This proves (9.2).

There is also an explicit strict dual. For \(i\in S\) put
\[
 b=F^{-t}(e_{i+2}+e_{i+3}),\quad K=1+q\|b\|_\infty,\quad
 \epsilon=(4nqK)^{-1},\quad
 p_C=(1-\epsilon/n)\mathbf1/n-q\epsilon b,\quad p_{x_i}=\epsilon
 \tag{9.5}
\]
and use zero on all other exterior vertices. Since \(\mathbf1^t b=2/n\), the mass is one. Each core coordinate differs from \(1/n\) by at most \(\epsilon K\), proving positivity there. Core columns cost exactly \(1-\epsilon/n\), and each other column costs at most \(q/n+2q\epsilon K=(q+1/2)/n<1-\epsilon/n\). Finally, the indegrees by type \((c,x,y,z)\) are \((11,1,1,7)\), whereas every outdegree is five. This excludes opposites, and the value excludes isomorphism for the stated pair. \(\square\)

### Theorem 9.2. First simultaneous endpoint data and the erasure threshold

For the path models of Theorem 9.1, retain the vertex idempotents and the support of the simultaneous left and right actions on the internal-degree-one part of \(\operatorname{Ext}^1\). This determines the game exactly. Degree one is minimal in the filtration by jointly marked degree, even with all data in (9.1) and both marginal Betti tables given for free. With that side information any three erased off-diagonal incidence bits can be recovered. Four suffice for failure, on any prescribed two-by-two rectangle with four distinct vertex labels at the orders \(4(2q+1)\).

**Proof.** In traversal order the internal-degree-one bar space consists of individual arrows, with no splitting or merging possible. Its dual basis gives one Ext class per arrow, selected at both ends by binary multiplication with the two primitive idempotents. Equivalently use the two commuting idempotent actions on \(\operatorname{Tor}_{1,1}\). In source-then-target order the joint support matrix is \(A\), with a transpose if the bimodule dual convention reverses ends. Hence the data give \(I+qA\) and its exact finite game. Degree zero supplies only the vertices. Theorem 9.1 shows that the separate actions up to separate module isomorphism do not suffice, even in all degrees. This is minimality for the indicated grading and endpoint observations.

For the erasure assertion, draw a bipartite graph of missing entries between a source copy and a target copy of the vertex set. Row and column sums are given by the two degree-one marginal tables. On a forest a leaf's missing bit is forced by its sum and the known entries. Removing it and updating the sum reconstructs the whole matrix by induction. Fewer than four entries always give a forest. One switch in (9.4) changes only the four entries of a rectangle, while preserving all side information. Relabeling places those four distinct vertices as desired. Thus the first possible failure already occurs at the smallest bipartite cycle. \(\square\)

## 10. Exact verification and limits

The [standalone verifier](verify_astra_datg68.py) uses only standard-library integers and rational arithmetic. From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg68_directed_operads_koszul_ainfty_bar_cobar_deform_allq/verify_astra_datg68.py
```

The timed run in this workspace exited 0 in **16.01 seconds** with **34,944 KiB** peak resident memory, no warnings and no bytecode artifacts. These measurements are local. The following are finite checks of the constructions and formulas.

| Part | Finite computation |
|---|---|
| Monomial resolution | 1,017 forbidden-window masks on words of lengths 1 through 9, with relation lengths 2 through 7. Compare the homology of every clean-cut complex with the greedy continuation rule, including impure offsets. |
| Quadratic cochains | 763 endpoint bidegrees from the actual quotient maps (2.8), for cutoffs 2 through 5 and widths 1 through 3. Internal lengths run from 2 to 6 at widths 1 and 2, and to 4 at width 3. |
| Transfer and substitution | 11,448 signed identities on parity patterns, the split representatives of the arrow operations, 590 initial-vertex and length comparisons with a last-crossing expansion, and 20 interval return counts. |
| Operad | 763 labeled composites, including every oriented graph on 2 through 4 vertices at cutoff two, and the independent and ordered graphs in arities 5 and 6. Compute 762 double-construction complexes as well, omitting the arity-six independent case there. |
| Directed path cochains | Allowed and forbidden deletion ranks through chain degree four on 12 intervals. Check flatness modulo the center on 936 flags of (5.5) and the double commutator on 81 choices of higher entries. |
| Hochschild groups | Sparse exact ranks and coefficient counts on 13 intervals for the quadratic and full walk truncations. Check the two exceptional groupings of (6.8), the missing-arrow distances, and six acyclic shortening examples with a nonzero sliding component. |
| Certificates | Both directions of the syzygy bound on (7.11), Newton reconstruction and two-row squared minors at seven cutoffs. On the three families of §8 for cutoffs 2 through 5, check 4,906 priced roots in the two orientations, 23,421,136 ordered pairs by directed distances and all 12 rational tilts. |
| Blindness | 25 graphs at cutoffs 2 through 6, five switch sets per cutoff. Test 17,350 pair closures, 740 power comparisons, the primal and dual scores and the rational strict dual. |

For matrix ranks the code cancels pivot entries by integer cross multiplication. For (2.8) it computes the span of the ambient merge images together with the target relations and subtracts the rank of those relations. It does not assume the normal form in that check. For §8 the price tests take every root at the two smallest sampled cutoffs and four distinguished labels per layer thereafter, omitting the absent vertex. Pair closure is exhaustive on the smallest separation instances. The larger instances check the conditions of the module and shortcut arguments. The cut tests use the two cardinality regimes of §8.2, avoiding enumeration of all subsets. The volume comparisons clear the common denominator before exponentiation.

The general conclusions come from the proofs. The computations neither certify a universal quantifier nor constitute a formal proof assistant check. The switch concerns marginal tables for the specified walk algebras. Joint corners already disclose the graph. The separations concern named sufficient conditions, including the indicated range of the singleton diagonal test. They do not exclude every possible use of the earlier theories.

**Open problem.** Nothing here forces an arbitrary prime graph to satisfy any one of the three certificates. Unrestricted weighted all-\(q\) Caccetta–Häggkvist and the unrestricted literal conjecture remain open in this work.
