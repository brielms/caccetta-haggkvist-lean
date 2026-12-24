**Unrestricted CH(3) and CH(4) remain unproved.**

**[OBSTRUCTION]** The surviving `PB(2) ∩ M(1)` conjecture is false. I found a 16-vertex, 54-arc QFree(4) counterexample with exact separation
\[
v([P\;\;M(1)])=\frac{3740}{24681231}>0.
\]

The same graph separates PB(2) from **every real \(M(c)\), \(c\ge 1/2\)**, despite both games individually having strict duals. The obstruction extends to arbitrarily large girth.

**[PROVED]** Both pure-game targets reduce to excluding an unweighted graph satisfying \(M(c)\mathbf1=2e_r\), with nonsingularity additionally required at \(c=1\). I also established exact obstructions to the uniform spectral row-sum test and greedy TT-free dual restoration.

**Deliverables**
- [Mathematical report](research/dag_ch/astra_ch_closure_ch3_ch4/report.md)
- [Standalone deterministic verifier](research/dag_ch/astra_ch_closure_ch3_ch4/verify_ch3_ch4.py)

Verification completed with `python3 -B -W error`, **EXIT=0, zero warnings**. No Lean files were changed or Colab VM started.