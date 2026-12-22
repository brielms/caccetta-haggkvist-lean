## 1. Where I would go

**Frontier 2 is the clear first choice, but I would change the structural target.** My second choice is a direct attack on the rising-interpolation barrier, independent of Coffee Drop.

I would freeze the other three frontiers immediately.

The most valuable asset in your entire program is the **rising-interpolation lock**. It puts orientation, irregularity, two equilibrium distributions, and a specific negative spectral direction into the same obstruction. None of the other frontiers retains that much information.

My biggest concern is that you are trying to extract a quantitative routing theorem from a qualitative property — primeness. A module can be broken by a distinguisher of arbitrarily small weight in principle. You need to understand what prevents that in an equilibrium.

## 2. What I would investigate first

### Priority 1 — Try to destroy Frontier 2's proposed theorem

**Audit the actual scope of `Sat14`.**

Your briefing establishes that `Sat14` defeats the affine auxiliary family. It does not clearly establish that it defeats the full unrestricted routing minimax. Likewise, the fractional example kills a support-only formulation.

These distinctions matter enormously.

- Evaluate the exact full \(\mathcal R-B\) on `Sat14`.
- If positive, construct binary, saturated, prime perturbations that break its modules using distinguishers of small equilibrium mass.
- Re-solve both equalizers and check the rising condition after every perturbation.

**One-round decision:** A surviving positive excess kills the blanket prime-binary routing conjecture. If every perturbation fails for the same identifiable structural reason, that reason becomes your next research target.

Another collection of passing graphs earns nothing.

### Priority 2 — Introduce extremal graph surgery

This is the genuinely new mechanism I would bet on.

Investigate whether you can select a least-order rising failure that also maximizes game value among admissible graphs of that order at the relevant interpolation parameter, breaking ties by arc count.

That would give you substantially more structural information than primeness alone.

The concrete question is whether a routing obstruction necessarily exposes an **improving graph modification**.

Investigate three mechanisms:

- Reverse an arc admitting no alternate forward two-step path, then fill newly admissible gaps.
- Delete and reinsert one vertex with a different triangle-free neighborhood pattern.
- Identify expensive routing bottlenecks carried by unique two-step witnesses, and test whether modifying those witnesses permits profitable resaturation.

The literature lens here is **Zykov symmetrization, extremal graph transformations, and parametric zero-sum games**.

**One-round test:** On the 24 rising examples, determine whether any are local maxima under these operations at fixed \(t\). Evaluate actual post-modification game values, including equilibrium support changes. Inspect whether the routing dual predicts the successful modifications.

A rising local maximum kills the strongest version of this idea. Improvements attributable only to trivial equilibrium collapse provide little evidence.

The eventual target would be a dichotomy between affordable routing and profitable graph modification.

### Priority 3 — Test a direct interpolation barrier

The most interesting independent fallback is to investigate **how much further a rising branch can rise**.

Test the candidate barrier

\[
(1-t)v'_+(t)\le 1-v(t)
\]

on subcritical rising branches, including one-sided behavior at equilibrium support changes.

**One-round test:** Trace the complete value curves of the 24 examples, `Sat14`, and your existing adversarial families. Search for violations throughout the parameter intervals.

One violation kills this particular barrier. Do not spend subsequent rounds tuning its coefficient.

## 3. What to prioritize and what to kill

| Rank | Direction | Decision |
|---|---|---|
| 1 | Frontier 2 adversarial audit | Immediate |
| 2 | Extremal graph surgery coupled to routing duality | Main research bet |
| 3 | Direct interpolation barrier | One independent round |
| 4 | Frontier 1 pure-graph Coffee Drop | Freeze |
| 5 | Frontier 3 conflict-free pruning | Freeze indefinitely |
| 6 | Frontier 4 DD-SNC / EM-Hall | Freeze indefinitely |
| 7 | All-\(q\) Fredholm extension | Defer until unrestricted CH(3) |

**Frontier 1 is your largest sunk-cost trap.** The 263 successful benchmarks make it psychologically attractive. They provide increasingly little guidance toward a universal argument in the remaining irregular indefinite regime.

**Frontiers 3 and 4 have already earned their stop-loss.** Both introduce substantial additional conjectural machinery. Reopen them only when another investigation supplies a mechanism that directly resolves their documented obstruction.

One further calibration matters. Your 24 strict Frontier 2 passes are all necessarily below \(\lambda=1\), given your reported inequality. They validate a stronger auxiliary conjecture on the safe side of the threshold. Their evidential value for actual closure is limited.

## 4. The anti-Zeno rule

Authorize **two discovery rounds maximum** before another strategic review.

A round earns continuation only by producing one of three things:

1. A counterexample that materially narrows the target.
2. A new structural restriction on a hypothetical minimal failure.
3. A common mechanism explaining previously unexplained cases.

No additional benchmark counts, isolated graph families, numerical threshold improvements, or conditional Lean wrappers qualify.

**My bottom line:** Exploit the freedom to choose an extremal counterexample. You have invested heavily in describing what a counterexample must look like. The highest-value next question is what that counterexample must be unable to improve.