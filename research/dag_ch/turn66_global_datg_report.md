# Turn 66 · Executive report

**KILLED · The full subset LP.** Seven sites suffice. In labels \(0,\ldots,6\) take masses \((64,160,128,96,224,224,1)/897\) and binary gap edges \(02,03,12,13,45,06,26\), with zero gap diagonal. Rows are feasible at \(a=603521/1609218>1/3\). The exact optimum is
\[
                   \max\mathscr L=-56655488/215798547627.
\]

| Status | Result |
|---|---|
| **PROVED** | Equation (1) is the exact Farkas dual, including all caps. The negative witness matches the zero-coefficient primal. The stronger version with prescribed row means passes every real shift and still gives a negative upper bound. |
| **PROVED** | The missing PSD inequality squares the unweighted sum of spokes \(0,2,6\) at pivots 4 and 5. It alone pays for the entire gap triangle. The subset restriction fixes unequal spoke weights. |
| **PROVED** | Direct deletion uses gaps and paid reversals. Equations (5)–(7) give its capacity cuts and negative quadratic term. A larger two-way repair is always feasible and reduces to linear systems and univariate signs. |
| **PROVED** | At the deleted masses and floor, (12a) tests every legal child through at most one stationary candidate per pair pattern. Variables follow paths in the saturated reciprocal forest. |
| **PROVED** | Given the exterior, the exact minimum Fredholm return needs one real price. For \(q=3,\ldots,7\), the respective counts of moments needed to make exit optimization affine are \(0,1,1,2,2\). These counts are sharp for linear conditioning. |
| **BARRIER** | Equation (17) compares deletion and reinsertion using only exterior data. No argument here forces a repair cheap enough to contradict the positive deletion bill. |

**OPEN · Universal sign.** The counterexample separates subset squares from PSD. Survivor A, scalar coffee-drop, the real-axis conjecture and unrestricted CH remain open.

**PROVED · Verification.** The [standalone lab](dag_turn66_global_datg_lab.py) passed with exit code 0 under the requested command. The [treatise](dag_turn66_global_datg.md) contains the proofs and [this report](turn66_global_datg_report.md) summarizes them.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn66_global_datg_lab.py
~~~
