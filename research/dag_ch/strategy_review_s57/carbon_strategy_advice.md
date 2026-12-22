# Zero-Zeno Strategic Advisory — Closing Unrestricted `CH(3)` (Fresh Carbon `Gemini Carbon (High)`)

## Executive Diagnosis

Your Lean asset base is extraordinary — `OAI` ($v(C_0) \le 1$), the prime-saturated minimal reduction (**Goal 2**), and the $C_t$ rising-interpolation lock are genuine heavy artillery — **but all four active frontiers are currently fighting with one hand tied behind their back because the two halves of the right mechanism are split across Frontier 2 and Frontier 3, while Goal 2's strongest hypotheses sit largely unused:**

- **Frontier 1 (Goal 1)** threw away orientation, triangle-freeness, saturation, binary integrality, primeness, and `OAI`. You are trying to prove a non-PSD irregular cubic copositivity statement over the undirected wedge/triangle polytope — strictly harder than `CH(3)` and a textbook Zeno trap.
- **Frontier 2** works in the right arena (directed, saturated, binary 0/1, equalized primal-dual $(x, p)$ with orientation lock), which **completely avoids** the Hall-Seymour wall — **but its current target $\mathcal{R} \le B$ is almost certainly a mirage at larger $n$**. Why did `Sat14` ($n = 14$) fail at $t = 1/4$? Notice $14 = 8 - 1 + 7$: substituting any tight circulant $C_{3k+1}^{1..k}$ (starting with $C_7^{1,2}$) into a vertex of an 8-vertex rising graph (`PrimeSat8v`) preserves binary 0/1 arcs, triangle-freeness, saturation, **and leaves both $\lambda(t)$ and $\lambda'(t)$ identically unchanged**, while shrinking the unweighted Euclidean reserve $\|p - x\|_2^2 / 6$ on that vertex by $1/(3k+1) \to 0$ (and as $t \to 1^-$, $(1-t)\lambda'/3 \to 0$ too, leaving $B = O(1/n)$ against a $\Theta(1)$ routing functional). Because primeness is combinatorially fragile under tiny saturation-preserving arc twists between blown-up modules, trying to invent a "primeness $\implies$ unweighted $\mathcal{R} \le B$" proof risks spending months chasing a statement that fails on prime twisted blow-ups at $n \approx 20\text{--}60$.
- **Frontier 3** solved the exact blow-up leak that broke Frontier 2 (`U_{2,4}^{dom}` has exact heterogeneous blow-up invariance, collapsing 61v Barrier 15(2) to 7v $C_7^{1,2}$), **but over-generalized** by demanding the bound hold for arbitrary single weights $x$ on non-saturated graphs — accidentally forcing you to prove Weighted Hall-Seymour (`9v A9`, `7v M7`).
- **Goal 2 (`MinimalWeightedCH3CE`)** currently extracts almost nothing from its two nuclear engines: it applies `hMin` (`CH(3)`-freeness of all proper subgraphs) **only** to $O_i$, and `OAI` **only** as a single existential row (`hOAI_row`), rather than coupling full `OAI` dual distributions with multi-subset `hMin` LP duality.

---

## 1. Where Should We Go? (Two Concrete Paths to Closure)

### Path A (Primary — Fuse Frontier 2 + Frontier 3 + Time-$t$ Subgraph Induction): *The Blow-Up-Invariant, Time-$t$-Inductive Rising Lock*
Instead of trying to rescue unweighted $\mathcal{R} \le B$ with primeness, upgrade Frontier 2's rising-lock architecture with **three exact structural missing pieces**:
1. **Import Frontier 3's Blow-Up-Invariant Normalization into Frontier 2's Equalized $(x, p)$ Lock:** Re-anchor the bilateral lock and 4-weight pruning in the midpoint measure $m = (p + x)/2$ and Radon–Nikodym density $(p_i - x_i)/m_i$ (matching your already-proved $m$-weighted directed cubic identity in §1.4 and Frontier 3's heterogeneous blow-up invariance). This upgrades the vanishing $O(1/n)$ Euclidean reserve $\|p - x\|_2^2$ to a blow-up-invariant $\Theta(1)$ $\chi^2$/Hellinger reserve while evaluating **strictly at the equalized saturated $(x, p)$ pair** — so it **never** implies general Weighted Hall-Seymour and completely sidesteps `9v A9` and `7v M7`.
2. **Replace Support-Only ($t = 0$) Matching Cuts with Time-$t$ Subgraph Minimax Cuts (`hLeast` at time $t$):** Frontier 2 currently uses *support-only* incoming matching cuts (essentially `OAI` at $t = 0$), throwing away both $\lambda > 1$ and the time-$t$ least-order hypothesis $\forall S \subsetneq V,\, v(C_t(D[S])) \le 1 < \lambda$. Pairing LP duality on $D[S]$ against $C_t x = C_t^T p = \lambda\mathbf{1}$ ($\lambda > 1$) forces strict time-$t$ boundary expansion out of and into **every** proper subset $S$ using the **actual numeric weights of $C_t$** (killing support-only fractional $C_7^{1,2} - \epsilon$). Even better, induced-subgraph $C_t$-minimax **encodes primeness at the LP cut level**: for any nontrivial module $M$, picking one vertex $u_0 \in M$ gives a proper induced subdigraph $S = (V \setminus M) \cup \{u_0\} \cong D/M$ whose $C_t$-value is $\ge \lambda > 1$, making module blow-ups like `Sat14` immediately cut-infeasible whenever $\lambda > 1$.
3. **Binary Saturation Dominance ($G$ vs. 2-Paths + Transitive Triangles):** To separate binary 0/1 saturated TF digraphs from fractional kernels without support-only brittle cuts, couple against entrywise binary saturation dominance (every gap entry is covered by directed 2-paths while 2-paths vanish on $I$ and $A^T$ by triangle-freeness and count transitive triangles $T$ on $A$) tested only on **nonnegative** primal/dual weight pairs (never as an unsigned scalar multiplicity average).

### Path B (Genuinely Different / Untried Angle — Direct `t = 1` Attack on Live Open Goal 2): *Weighted Shen + Full Dual-`OAI` + Multi-Subset `hMin` Farkas Certificate*
Look at **why** the literature on `CH(3)` (Shen `0.3543`, Hamburger–Haxell–Kostochka `0.3531`, Razborov flag algebras `0.3444`) stalled just above $1/3$, and **why** your black-box $P(2A+A^T) \ge 3v(A)$ shortcut failed on 12v & 17v:
- Literature / flag-algebra proofs stalled at `0.3444` because they average local neighborhood and transitive-triangle bounds against **fixed/primal weights alone**, where severe out/in-degree irregularity creates a small gap above $1/3$ (Shen already closed `CH(3)` when degree irregularity is bounded!). They lacked `OAI`'s **global non-uniform dual measures** $y^+, y^- \in \Delta_n$ satisfying *for every vertex* $y^+(O_i) \le y^+(G_i)$ and $y^-(I_i) \le y^-(G_i)$.
- Conversely, black-box $P(2A+A^T) \ge 3v(A)$ used `OAI` on $V$ alone *without* $v(A) \ge 1/3$ and *without* `hMin` subgraph `CH(3)`-freeness (those 12v & 17v witnesses have $v(A) < 1/3$, so `hSecNbr` isn't even active!).
- **What hasn't been tried:** Attack **Goal 2 (`MinimalWeightedCH3CE`) directly at $t = 1$** by coupling (i) the **full** `OAI` LP dual measures on $D$ and $D^{\text{op}}$ (not just one row `hOAI_row`), (ii) `hMin` weighted `CH(3)`-freeness applied across the full canonical partition around each vertex ($U = O_i$, $U = I_i$, $U = G_i$, $U = V \setminus I_i$, and $U = V \setminus O_i$, using both $D[U]$ and $D^{\text{op}}[U]$ since $|U| < n$ in a least-order counterexample!), and (iii) weighted Shen transitive-triangle accounting inside $O_i$. If this joint system has a compact Farkas contradiction, you close Goal 2 directly without 4-axis `OAI.Pruning` or $t$-interpolation.

---

## 2. What Should We Investigate First? (Three Sharp 1-Round Tests, In Order)

Run these three fast computational/LP probes **before** committing to any new Lean formalization:

1. **Round 1A — The Prime-Twist Falsification Test on Unmodified Frontier 2 (Run First — Half-Day Stop-Loss Check):**
   - *Question:* Is Frontier 2's current unweighted $\mathcal{R} \le B$ genuinely true on all prime saturated rising graphs, or was `24/24` through $n = 16$ a small-$n$ artifact of $B = O(1/n)$?
   - *Test:* Take `Sat14` and full/partial $C_7^{1,2}$ or $C_{10}^{1,2,3}$ blow-ups of `PrimeSat8v` ($n = 18\text{--}56$), apply minimal saturation- and TF-preserving cross-arc twists between modules to destroy all nontrivial modules (`IsPrimeDigraph = True`), and maximize $\mathcal{R} - B$ across $t \in [1/4, 1)$.
   - *Verdict:* If $\mathcal{R} - B > 0$ appears on **any** prime twist, you immediately falsify unweighted $\mathcal{R} \le B$ and save months of dead-end proof search.

2. **Round 1B — Validation Test for Path A (Blow-Up-Invariant + Time-$t$ Cut Upgrade of Frontier 2):**
   - *Question:* Does re-normalizing Frontier 2's 4-weight pruning by $m = (p+x)/2$ (importing Frontier 3's blow-up-invariant structure onto the equalized $(x, p)$ lock) + adding time-$t$ subgraph minimax boundary cuts eliminate **both** `Sat14`/prime-twist blow-ups through $n = 60$ **and** fractional $C_7^{1,2} - \epsilon$?
   - *Test:* Evaluate the $m$-normalized blow-up-invariant routing residual on `Sat14` (confirming exact collapse to `PrimeSat8v` with zero internal module leak), across $n \le 60$ twisted blow-ups, and in the LP cut relaxation with $\lambda \ge 1$ + time-$t$ subset boundary cuts + binary saturation dominance.
   - *Verdict:* Zero blow-up leak on `Sat14` + negative worst-case LP value across all benchmarks gives a green light to formalize Path A.

3. **Round 1C — Validation Test for Path B (Direct Goal 2 Farkas Infeasibility Probe at $t = 1$):**
   - *Question:* Is Goal 2 already LP/Farkas-infeasible at $t = 1$ once full `OAI` dual distributions ($y^+, y^-$) are coupled with `hMin` subgraph `CH(3)` cuts on $\{O_i, I_i, G_i, V \setminus I_i, V \setminus O_i\}$ and Shen's transitive-triangle bounds?
   - *Test:* Test this exact finite LP certificate template across your entire binary TF zoo (the 12v & 17v black-box `OAI` witnesses, `PrimeSat8v`, `Cov12`, `A9`, `M7`, 46v/61v Barrier 15, 60v $D_{60}$) to see whether a low-dimensional dual certificate kills $v(A) \ge 1/3$ unconditionally.
   - *Verdict:* If infeasible with small fixed weights across the entire zoo, pivot primary formalization straight to Goal 2 (much shorter Lean path than 4-axis pruning).

---

## 3. Ranked Roadmap & Explicit Kill/Freeze List (Anti-Zeno Rules)

### Priority Order (Do Only These)
1. **Priority 1:** Run **Round 1A** (Prime-Twist Falsification of unweighted $\mathcal{R} \le B$) and **Round 1B** (Blow-Up-Invariant + Time-$t$ Cut upgrade of Frontier 2) back-to-back.
2. **Priority 2:** Run **Round 1C** (Direct Goal 2 Farkas probe coupling full `OAI` duals + multi-subset `hMin` + weighted Shen).
3. **Priority 3:** Commit 100% of Lean engineering to **whichever of Path A or Path B produces the cleaner dual certificate** in Rounds 1B/1C — targeting **Goal 2 (`LiteralCH3_via_MinimalWeightedCE`)** as the sole capstone exit gate for `LiteralCH3`.

### Kill / Freeze Immediately (Sunk-Cost & Zeno Traps)
1. **FREEZE Frontier 1 & Live Open Goal 1 (`SharpCubicWall` / `VSG-TriWedge-USC^+`):** Do **not** prove a 264th special case. The 263/263 score is a textbook sunk-cost magnet. Proving an irregular non-PSD undirected cubic inequality without orientation, saturation, binary integrality, or `OAI` is strictly harder than `CH(3)` (in the exact lineage where `VSG` died at $n = 992$ and `VSG-Tri-CX` died at $n = 60$) and has no structural reason to terminate finitely. Keep §1–5 compiled as library theorems and walk away from Goal 1.
2. **KILL Standalone Frontier 3 (`U_{2,4}^{dom} \le 0` for arbitrary single weights $x$ on non-saturated TF graphs):** Respect your 2-round stop-loss permanently. Universal `U_{2,4}^{dom} \le 0` implies Weighted Hall-Seymour (TF), forcing you to solve non-out-closed $C_4$-spill deletion (`9v A9`) and multi-vertex mixing (`7v M7`) — an unnecessary open problem harder than `CH(3)`. **Salvage only its blow-up-invariant 4-weight formula** for use inside Path A's equalized saturated $(x, p)$ lock.
3. **KILL Standalone Frontier 4 (`DD-SNC` & Two-Sided `EM-Hall` on general non-saturated TF graphs):** Respect your 2-round stop-loss permanently. `DD-SNC` coincides with `CH(3)` on saturated TF graphs anyway; extending it to non-saturated graphs creates an unfixable $2:1$ deletion stoichiometry bug and $\ln k$ harmonic charging divergence on $C_{3k+1}^{1..k}$.
4. **KILL Any Proof Search on Unweighted $\mathcal{R} \le B$ Using "Primeness" Alone:** Do not spend human or Lean cycles trying to derive an upper bound on unweighted $\mathcal{R}$ from "no nontrivial modules" until Round 1A runs and Frontier 2's reserve is made blow-up invariant.
5. **FREEZE Live Open Goal 3 (`LiteralAllQCH_via_FredholmBinomial`) 100%:** Zero work on all-$q$ until `LiteralCH3` compiles with `0` `sorry`. Moreover, Goal 3 is currently posed on fractional `SoftKernel` without binary girth-$q$ structure, where higher-order spectral/trace bounds are maximally exposed to fractional and primitive-spectrum counterexamples.
