# The triangle at unrestricted degree and order

The target is a directed cycle of length at most three in every finite loopless digraph with minimum outdegree at least $r$ and positive order at most $3r$. All degrees through 17 are closed. The unrestricted statement is open in this branch.

## Results from 2 December

* The weighted second-neighborhood argument now excludes three supporting vertices in its equality case. Their outgoing rows would be disjoint and would omit a vertex, forcing their total size below the order. At least four full rows are necessary under the equality hypotheses. [Proof](payment/ThreeSupport.lean)
* In a graph maximizing the sum of squared indegrees, a target of indegree $b$ receives at most $(b-h)_+$ edges from the neutral vertices missed in two steps by a root of indegree $h$. In a graph maximizing indegrees in lexicographic order, a root missing $k>0$ neutrals forces at least $r$ vertices of indegree at least $h+k$. These are two extremal choices. [First proof](extremal/BundleSwitch.lean) and [second proof](extremal/RankSaturation.lean)
* Substituting a hypothetical counterexample into itself preserves the absence of short cycles. After $k$ factors the order is $n^k$ and the minimum degree is at least $r(1+n+\cdots+n^{k-1})$. A theorem at any one of these exact parameters pulls back to the base. This transfer works at any cycle cutoff. [Proof](cofinal/LexPower.lean)
* At order at most $3r-1$, the preceding rung forces every pair of vertices to have a common parent. Fix a vertex $y$. If a parent $p$ sends edges to $k>0$ neutral vertices whose outgoing rows are disjoint from the row of $y$, then $3I(p)+2k+6r+7\le 3n$, where $I(p)$ is its indegree. The bound uses the smaller-degree triangle theorem on induced subsets of size at most $r$. These parents together cover all such neutral vertices of $y$. [Deletion lemma](../compromise_generic_20261201/cg_DeletionWitness.lean) and [capacity and covering proofs](deletion/ParentCover.lean)

Each linked result passed a single-file Lean 4.35.0 check with the guarded standard axiom list. The remaining unrestricted obligation is to rule out a graph satisfying all the necessary constraints, including at order $3r$. In particular the covering proof uses the spare vertex below the boundary. The positive-order boundary case cannot be inferred from that argument.
