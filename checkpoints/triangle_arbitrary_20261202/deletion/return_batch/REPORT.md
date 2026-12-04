# Three-vertex deletion at exact order

**The batch produced a general deletion inequality and a specific remaining conjecture.** In a loopless graph of order $3r$ and constant outdegree $r$, some triple can be deleted so that the remaining vertices are short by at most $r-2$ outgoing arcs in total against target $r-1$. This holds for every $r\ge2$. A lower bound on that shortfall for triangle-free graphs would close the original exact-order case. The deletion argument below is a paper proof. The computations are independently replayable discovery evidence. This checkpoint adds no Lean-verified rung.

## The general argument

Trim each row of a hypothetical counterexample to exactly $r$ arcs. Choose a uniformly random three-subset $K$. For each surviving vertex $v$, let $X_v=|N^+(v)\cap K|$. Its deficit against the new target is $(X_v-1)_+$, which equals $\binom{X_v}{2}-\binom{X_v}{3}$ for all four possible values. Conditional on survival, $K$ is a uniform three-subset of the $3r-1$ other vertices. Counting pairs and triples among the $r$ heads gives

$$
\begin{aligned}
\mathbb E D(K)
 &= (3r-3)\left[
 \frac{3r(r-1)}{(3r-1)(3r-2)}
 -\frac{r(r-1)(r-2)}{(3r-1)(3r-2)(3r-3)}
 \right]\\
 &=\frac{r(r-1)(8r-7)}{(3r-1)(3r-2)} < r-1 .
\end{aligned}
$$

The last comparison reduces to $r^2-2r+2=(r-1)^2+1>0$. Integrality gives a triple with $D(K)\le r-2$. No property of the incoming degrees, the blockers, or the directed cycles enters this calculation. The experiment also checked the formula directly at $r=2,\ldots,17$. [Deletion enumeration and degree search](deficit.py)

A stronger deficit conjecture tested in the batch is as follows. Put $k=r-1$. A loopless digraph on $3k$ vertices, with neither a digon nor a directed triangle, and with every outdegree in $\{k-2,k-1,k\}$, should satisfy

$$
  \#\{v:d^+(v)=k-1\}+2\#\{v:d^+(v)=k-2\}\ \ge\ k .
$$

Only nonnegative degrees can occur. To apply this statement, use the triple from the average and trim any surviving row above $k$ down to $k$. The child has exactly $3k$ vertices, its shortfall is unchanged, and induced deletion and trimming preserve the absence of short cycles. The proposed lower bound contradicts $D(K)\le k-1$. The bound, if true, is sharp for every $k$: remove one vertex from the cyclic graph on $3k+1$ vertices with steps $1,\ldots,k$. Exactly $k$ vertices lose one outgoing arc. The ordinary lower rung alone only handles zero total deficit.

**A weaker lower bound already suffices.** Count pairs of deleted heads at each surviving vertex. Write $a$ for the number losing exactly two heads and $b$ for the number losing all three. The pair count is $a+3b$. The pair term of the same average gives

$$
\mathbb E(a+3b)=\frac{9r(r-1)^2}{(3r-1)(3r-2)}
=(r-1)-\frac{2(r-1)}{(3r-1)(3r-2)}<r-1 .
$$

Hence one triple has $a+3b\le r-2$. After trimming, $a,b$ count exactly the rows of degrees $k-1,k-2$, respectively. **It suffices to prove $a+3b\ge k$** in every short-cycle-free child of order $3k$ with those degree constraints. This would contradict the upper bound from pair counting. The coefficient three counts the three pairs of erased heads on a twice-deficient row. Establishing this lower bound just for children of hypothetical exact-order counterexamples would also suffice.

## Results of the ten probes

| Probe | Outcome | Meaning for the proof |
|---|---|---|
| 1. Forward transfer census | Across 42,138 labelled sides and nine host/split combinations, 2,985 legal forward triples repaired all deficient old rows, 185,549 repaired some, and 172,810 repaired none. On the four-layer graph, neither $d=2$ nor $d=3$ admitted a full repair. | A proof based on full repair also needs a way to reach it or to treat persistent partial repair. |
| 2. All legal blocker-pair returns | Every full repair had a usable pair missed by every repaired row. Among 80,402 partial repairs with at least two blockers, 62,345 had such a pair, 17,305 preserved all repaired rows through another choice, and 752 forced a loss. | A locally legal return alone cannot serve as a monotone progress step on the $3r+1$ controls. |
| 3. Repeated returns preserving a marked row | In the 13-vertex circle at $d=2$, 40 of 456 marked sides could gain immediately and 8 more after one intervening excursion. The remaining 408 could never gain under this rule, including 389 dead ends. Both $d=1$ controls had zero marked excursions. | Permitting a detour helps some starts. Keeping the same row paid throughout still traps most of them. |
| 4. Dense subsets near the obstruction | On the forced-loss witness, the enlarged receiver contained 72 subsets attaining the best slack $\lvert A\rvert-3\delta(A)=1$. One has 10 vertices, each with 3 internal heads. The union of the two blocker neighborhoods contained no subset of positive minimum outdegree. | Even with the entire local picture, this sharp control stops exactly one vertex short of a lower-rung contradiction. |
| 5. Puncture and local repair | On the four punctured controls at $r=3,4,5,5$, the optimal number of short rows was $r$ with each budget of 0, 1, or 2 deleted surviving arcs. All 12 optimizations finished. | These exact-order equality examples survive small local rewiring. |
| 6. Free exact-order deficit search | At $k=2,3,4$, every degree pattern with total deficit below $k$ and rows of degree $k,k-1,k-2$ was infeasible. All 12 below-bound patterns were decided. With $k$ one-unit deficits, all three orders had witnesses. | Finite evidence for the precise strengthened statement needed by the averaging argument. |
| 7. Rooted neighborhood counts | Both root triples admitted feasible counts at $n=3r$ and $3r+1$ for $r=4,5,8,12,20$, even when only signatures observed in the original graph were allowed. All 40 profiles passed independent checks. | Exact root degrees and per-type head capacities cannot distinguish the boundary in this relaxation. Realizing arcs between types adds constraints. |
| 8. Recovering four layers | By the 128-observation checkpoint every head in both 16-vertex graphs was determined. The layered graph yielded four parts of size four. The circle admitted no such partition even given every arc. | A four-layer proof needs a separate alternative for cyclic interval structure. The observed partitions concern equal parts. |
| 9. Adversarial full returns | No full repair violating the jointly missed pair condition existed in 25 host/split cells, including both orders of the 4-by-7 product at $r=9$. The one initially undecided cell finished after symmetry reduction. | A candidate local lemma survives targeted falsification. The test permits vacuous cells where full repair itself cannot occur. |
| 10. Triangle partition after completing short rows | All 15 exact-order equality witnesses admitted a vertex partition into paths full $\to$ full $\to$ short. So did all 144 labelled solutions at $k=2$ with the two short labels fixed, and the first 400 and 100 sampled solutions at $k=3,4$. | Adding the missing arc in each path gives $k$ disjoint triangles in a completion. A certificate of this kind forces $k$ distinct short rows in a triangle-free subgraph of that completion. |

**Why the deficit needs weights.** At $k=2$, take a directed five-cycle and give every cycle vertex an arc to a sixth vertex, a sink. There is no short directed cycle. The sink contributes the entire deficit of two. Thus a proof that demands a different short vertex for every unit of deficit already fails on six vertices. A weighted certificate or another count must allow two units to come from one row. [Equality graphs and certificates](results/factor.json)

**One obstruction in coordinates.** On the circle modulo 16 with steps 1 through 5, take $T=\{0,1,2,3,6,8,9,11,12\}$ and arrivals $\{7,13,14\}$. The repaired vertices are 9, 11 and 12, and the only blocker pair is $\{0,1\}$. The possible third vertices are 2, 3, 11, 12, 13 and 14. Every return loses vertex 12 or leaves it below quota. An independent set-based implementation enumerated all six returns. [Return replay](results/validation.json)

## Reproduce the batch

Use a durable named Colab CLI CPU VM. Copy this directory to /content/return-batch through the CLI SSH alias. The recorded environment used Python 3.13.18, OR-Tools 9.15.6755 and NetworkX 3.7. From that directory, run the following commands on the VM. Each launch returns a PID and leaves a log and an exit marker. Wait for the named inputs before launching a dependent group.

1. Run **python3 launch.py solver** and **python3 launch.py moves**. Both can run independently. The solver group installs OR-Tools if needed.
2. After both exit markers contain zero, run **python3 launch.py tail**, **python3 launch.py adversary**, **python3 launch.py factor**, and **python3 launch.py deficit**. The tail group runs both the neighborhood experiments and the independent set-based replay.
3. After the adversary group finishes, run **python3 launch.py retry**. When every group has a zero exit marker, run **python3 receipt.py**. Download the results directory before stopping the VM.

Multiworker constraint searches can return different witnesses or take different amounts of time. The receipt pins the exact downloaded outputs. Each graph encodes the outgoing heads of vertex $i$ by the bits of row $i$, indexed from zero. The sampling limits in probe 10 apply only to its independent catalogues. [Design](DESIGN.md) · [Completion receipt and SHA-256 hashes](results/receipt.json) · [All result files](results)
