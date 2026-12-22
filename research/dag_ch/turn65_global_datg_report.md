# Turn 65 · Executive report

**OPEN · Survivor A and unrestricted coffee-drop.** The pentagonal mutation lowers the actual vector objective below the scalar optimum while passing every signed triangle test. Its defect remains positive. I have no unrestricted CH proof or strict Survivor A violation.

| Status | Question | Result |
|---|---|---|
| **PROVED** | Can unequal \(\Phi\) create a first failure? | No. Equation (1) gives the exact nonnegative remainder. Equation (8a) also lifts the new certificate to arbitrary parent orientations. |
| **KILLED** | Do triangle cuts recover the scalar optimum? | On the prime \(6\times5\) rook at \(a=7/20\), the exact vector cubic is \(181/3600\), the scalar minimum \(193/3600\), and the target \(9/3600\). One pentagonal inequality per odd star column closes the exact gap. |
| **PROVED** | Can one rule cover all the named gaps without an input tree? | Equations (5)–(6) use a polynomial-size linear program on gap-row distances and neighborhoods. Each triangle price is a clipped lower median. The proof covers \(A_3\), both prime lift constructions, all four products, \(T(m)\) for \(m\ge11\), the 12-site example and \(G_{42}\). |
| **KILLED** | Does Neon Rule B survive? | Its degree gate switches off every cut on Turn 64's regular negative witnesses. |
| **PROVED** | What happens at rigid rows? | Both score signs obey weighted Hall tests. Equations (12)–(14) characterize free first-order transfers through arbitrary chains, with a redistribution alternative valid at every rigid mass. |
| **PROVED** | Can mass and score move together? | A distribution on any bottleneck cancels demand on its own support. The single-site half-score shift gives an always-feasible linear deletion test with a strictly positive required payment at some reciprocal-forest leaf. |
| **KILLED** | Does Turn 64 (15) hold on \(C_\infty^a\)? | Its \(q=6\) requirement fails everywhere on \([1/3,1/2)\). Keeping \(T_5\) gives a passing three-trace test throughout. |
| **PROVED** | How many cutoffs are needed at \(a\ge1/3\)? | For scalar inputs, all integer cutoffs are equivalent to \(q=3,\ldots,7\). These five imply the full positive real-axis inequality. |

**BARRIER · Remaining work.** There is no general proof that the multiplier program has nonnegative value. On the direct scalar side, isolated rows can block both free score directions. The finite deletion bound still needs a cheaper feasible repair to give a contradiction.

**PROVED · Deliverables and verification.** The [treatise](dag_turn65_global_datg.md), [executive report](turn65_global_datg_report.md) and [standalone lab](dag_turn65_global_datg_lab.py) contain the results. The lab passed with exit code 0 using the requested command.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn65_global_datg_lab.py
~~~
