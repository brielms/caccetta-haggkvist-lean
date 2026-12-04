# Prime local tournaments and the relaxed CH deletion test

Weighted Sullivan holds at every order on locally out-tournament oriented graphs whose missing edges form a matching. A single losing Fisher density certifies every mixed law with coefficient \(c\ge0\), including Seymour at \(c=0\) and Sullivan at \(c=1\). The result allows arbitrary directed triangles. A second all-order theorem covers substitutions of tournaments into any in-round quotient, including round-decomposable local tournaments. Unrestricted locally out-tournament Sullivan and full triangle CH remain open. [Matching theorem](MatchingCancellation.lean) · [In-round theorem](InRound.lean)

## The matching and local-tournament proofs

If every vertex has a mate, any two missing pairs induce a directed four-cycle. For a target \(z\), the mates of its parents are its successors. Almost every parent \(i\) has a parent \(j\) inside \(N^-(z)\). Its mate then reaches \(z\) through \(j\). The parents induce a tournament, so at most one lacks such a \(j\). That parent assigns the mate of \(z\) as its exact second predecessor. This injection certifies every Seymour column for the uniform density. [Perfect matching proof](ForkMatching.lean)

If a vertex \(a\) is unmatched, subtract the smaller endpoint mass from both ends of every missing pair. At each vertex this can only increase its outgoing-minus-incoming Fisher response. A skew bias of size \(\varepsilon\) at \(a\) keeps the residual mass positive and gives a normalized clique-supported density with every response at least \(-\varepsilon\). Compactness gives an exact losing density supported on a tournament. Fisher's cut theorem then pays every Seymour column, even off the support. [Cancellation and compactness](MatchingCancellation.lean) · [Fisher cut theorem](Fisher.lean)

In an in-round ordering, every intermediate vertex on the cyclic interval of an arc points to its head. The farthest successor of each vertex is therefore beaten by all its other successors. Its stationary distribution certifies the quotient, and the product lift handles arbitrary nonempty blocks that already have a common Fisher density. The classification of two-sided local tournaments has a separate nonround, nontournament case. The positive support theorem supplies two-sidedness on the support of a losing density. Exterior columns of a general one-sided host still need a lift. [Lean proof](InRound.lean) · [Support theorem](ForkSupport.lean) · [Bang-Jensen, Guo, Gutin and Volkmann, Theorem 3.12](https://www.cs.rhul.ac.uk/~gutin/paperstsp/classif2.pdf) · [Aboulker, Aubian and Charbit, Theorem 2.1](https://arxiv.org/abs/2103.07886)

The dual uses incoming Seymour columns \(p(N^{--}(z))\ge p(N^-(z))\). Requiring the outgoing inequality at every vertex fails even on \(0\to1\to2\) for every losing Fisher density. The middle vertex has no second successor and every losing density places at least half its mass on vertex 2. [Three-vertex proof](FisherObstructions.lean)

## Search at orders eight and nine

| Census of two-sided local tournaments up to isomorphism | Order 8 | Order 9 |
| --- | ---: | ---: |
| All nontournaments | 6,040 | 59,600 |
| Strongly connected prime nontournaments | 1,184 | 21,476 |
| Elementary certificate among those primes | 720 | 9,085 |
| Universal single-vertex deletion among those primes | 464 | 12,391 |
| Surviving primes | 0 | 0 |

The two-sided census starts from a missing pair and adds a vertex with every legal pair of in- and out-neighborhoods, including empty sets. Each extension checks both local tournament conditions. Every nontournament has an induced construction chain retaining a missing pair. Directed isomorphism certificates remove duplicates at each order. Independent filtering of the earlier one-sided census reproduced all counts through order seven. A prime here has no module of size between two and \(n-1\). [Generator](local_prime_census.py) · [Counts](local_prime_summary.json)

Together with tournament certificates, substitution of a nontrivial module, and restriction to a terminal strongly connected component, the census gives computational coverage of **every two-sided local tournament through order nine**. These reductions use the same density for the Fisher and Seymour columns. [Terminal-component lift](InRound.lean) · [Deletion and substitution lifts](FisherInduction.lean)

The separate one-sided search targeted strong prime graphs after excluding the elementary cases. It sampled 12,000 distinct isomorphism classes at each order. All 24,000 passed universal deletion. Each archived deletion also has an actual rational child density whose zero-extension directly certifies the parent. The one-sided sample can overlap the two-sided census. [Sampling method](prime_fork_search.py) · [Counts](prime_fork_search.json) · [Retained child densities](prime_child_densities.jsonl.gz)

## The sink-pruned relaxed potential

For \(A_{ij}=1\) on \(i\to j\), put \(G_t=J-I-(2+t)A-(1-t)A^\top\). Its row gain on a weight \(w\) is \(w(M_u)+t\,w(N^-(u))-(1+t)w(N^+(u))\). On the simplex \(p^\top G_t\ge0\) is exactly \(C_t p\le1\). We chose a smallest terminal strongly connected component of each input, breaking ties by vertex list. Such a component pays every exterior column by zero-extension for all \(t\ge0\). [Lean terminal and deletion lemmas](RelaxedDeletion.lean)

For each possible deletion \(v\), minimize the new gain column over feasible child densities. A nonnegative minimum means every feasible child density extends. The archive also contains an explicit rational density on each of the 11,244 children selected by this test. Where this test failed for every \(v\), we selected the feasible child density maximizing quadratic entropy \(1-\sum p_i^2\) and tested its new column. Strict convexity makes this density unique. Rational primal and multiplier certificates verify its optimality, including zero coordinates. [Deletion potential](relaxed_deletion.py) · [Entropy selector](relaxed_entropy.py)

| \(t\) | Singleton terminal component | Every density extends for a suitable deletion | Quadratic-entropy selection supplies a deletion | Full support required on the terminal component |
| --- | ---: | ---: | ---: | ---: |
| 0 | 1,560 | 2,752 | 189 | 58 |
| 1/4 | 1,560 | 2,744 | 197 | 58 |
| 9/10 | 1,560 | 2,834 | 107 | 58 |
| 1 | 1,560 | 2,914 | 27 | 58 |

The input list contains all 4,551 archived triangle-free hosts and eight one-parent extensions with \(r=1,2,3,4,5,6,8,10\). Every one-parent extension admitted a universal deletion at every tested parameter. The table records one reduction step per input. [Exact counts](relaxed_deletion_summary.json) · [Entropy checks](relaxed_entropy_summary.json)

For **every real \(0\le t\le1\)**, 2,941 nonsingleton cores admit a proper-support density and the same 58 require full support. On 2,939 cores a constant proper-support density covers the interval. The other two admit an affine unnormalized density with one fixed zero coordinate. Endpoint and middle Bernstein coefficients certify every row of its quadratic gain on the interval. For each of the 58 full-support cores, a strictly separating weight for every possible deletion works throughout the interval. A positive common density equalizes the forward and reversed games at value one. The replay checks it by solving \(C_1x=\mathbf1\) exactly and testing both endpoints. [Interval search](relaxed_interval.py) · [Certificates](relaxed_interval_cases.jsonl.gz)

Only **10 of the 4,559 original hosts** require full support. The other 48 full-support cores are proper terminal components of their hosts, so each already gives a proper-support host certificate. All 4,549 remaining hosts admit a proper-support certificate for the whole interval, allowing the weights to vary with \(t\). The quadratic-entropy selection itself was tested at the four tabulated parameters. [Independent replay](replay_reductions.py)

## All-order obstruction and CH endpoint

On the directed four-cycle, the only feasible density is uniform for every real \(t\). The four column bounds must all be equalities. For opposite-vertex differences \(a=p_0-p_2\), \(b=p_1-p_3\), they give \(a=(1+2t)b\) and \(b=-(1+2t)a\). Both differences vanish. Lean proves that this uniqueness and the positive averaging witness pass to substitutions. For example, replacing one vertex of a directed four-cycle by another directed four-cycle forces weights \(1/16\) on the four inner vertices and \(1/4\) on each of the other three. Thus even certain nonregular triangle-free hosts require positive mass everywhere. [Rigidity and substitution](MixedRigidity.lean)

For integer \(q\ge2\), every principal CH matrix \(C=I+qA^\top\) is invertible over the reals because its integer reduction modulo \(q\) is the identity. On a nonempty induced graph, a positive equalizer of value greater than one exists exactly when \(x=C^{-1}\mathbf1\) has every coordinate positive and \(\sum_i x_i<1\). Together with FourWay, this leaves one all-order inequality on positive inverse vectors across induced triangle-free subgraphs for \(q=3\). [Endpoint inverse criterion](EndpointInverse.lean) · [Hereditary minimax equivalence](FourWay.lean)

## Reproduction

From this directory, run `python replay_reductions.py`. It uses the Python standard library to compare the input lists, check both neighborhood conditions as applicable, test primeness independently, replay cone prices and both child and extended densities, and verify the entropy and interval certificates. The Python census uses pynauty for directed isomorphism. Its exhaustive coverage is computational. The all-order statements are kernel-checked Lean theorems.
