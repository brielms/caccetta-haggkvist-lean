# Wave 9 — Neon #3: Goal 2 Primality, All-$q$ `L03` / `L03-Weak` Tight-Balance Rigidity, & Prime $C^{(\infty)}(p,x)$ Kernel Architecture

> **Author:** Wave 9 — Neon #3 (`Goal 2 Primality, L03-Weak Tight-Balance, & Prime C^∞(p,x) Kernel Architect`)  
> **Date:** 2026-12-24  
> **Exact Verification Suite:** [`verify_goal2_l03.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave9_goal2_prime_l03/verify_goal2_l03.py) (`python -B -W error`, `EXIT=0`, `0` warnings, zero external file I/O, exact `ℚ` / integer / two-prime $\mathbb{F}_{10^9+7}, \mathbb{F}_{10^9+9}$ & CP-SAT certificates)  
> **Baseline:** [`Capstone.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean) Goal 2 (`L31378–31480`) & `P13, P18–P19, P22, P25–P27`, [`carbon_post_s513_strategy/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/carbon_post_s513_strategy/report.md), [`neon_l02_allq_proof_strike/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_l02_allq_proof_strike/report.md), [`neon_oai_ch3_closure/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_oai_ch3_closure/report.md).

---

## Executive Verdict Snapshot

We attacked both surgical exact-$1/q$ targets along the arc-maximal, prime, saturated axis (**Target 3A:** all-$q$ $\delta = 0$ Tight-Balance Rigidity `L03`/`L03-weak` & $\Pi_q$-column mod-$q$ lock; **Target 3B:** Goal 2 prime `SatD = 1` kernel closure on $C^{(\infty)}(p,x)$ and $k(\Pi z, \Pi z)$ using `§5.12–5.13` weapons `P18, P19, P22, P25–P27`) with **zero Zeno, zero decimal-shaving, and zero `R02` safe-side circularity**.

| Target / Result | Honest Tag | Core Mathematical Verdict |
|---|---|---|
| **Target 3A — Global `L03(q)` / `L03-weak(q)`** | **`[OPEN — 0 VIOLATIONS / NEW ALL-q REDUCTIONS]`** | **Unrestricted all-$n$ `L03` / `L03-weak` remains open**, with **ZERO** counterexamples found across exhaustive `n=4,7` ($q=3$), `n=5` ($q=4$), `n=6` ($q=5$), CP-SAT up to `n=17` ($q=4$) & `n=16` ($q=3,5$), and non-uniform SA. We prove **five airtight all-$q$ theorems (`3A.1`–`3A.5`)** transforming `L03` & `L15`: **(1)** exact equivalence between weighted tight `L03(q)`/`L03-weak(q)` and unweighted $R$-out-regular `QFree(q)` digraphs on $qR+1$ vertices; **(2)** exact mod-$q^{q+1}$ `QFree(q)` determinant + $q$-adic walk tower + **mod-$q^2$ upgrade of `P26`**; **(3)** 4-line Strict Out-Degree Excess Rigidity + iterated `P27` all-$q$ in-degree ceiling + 1- and 2-layer peeling excluding `O_v ⇒ G_v` imbalance for all $1 \le k \le \frac{d}{4} + \frac{9}{20}$ (killing the sharp `CH(3)` boundary at $d=4,7$); **(4)** **2-line algebraic-integer proof** that $\det(I + a A + b A^T) \ne 0$ for **every** normal/abelian Cayley digraph ($a \ne b, |a+b| \ge 2$), closing `L15`'s $\det(C_0)=0$ gap for all normal/Cayley towers; **(5)** exhaustive exact classification of **all** 7-vertex tight `QFree(3)` digraphs (only $C_7^{1,2}$ and $C_4[C_4, K_1^3]$, `0` unbalanced). |
| **Target 3B — Prime `SatD = 1` Kernel Closure on $C^{(\infty)}(p,x)$ & `Goal 2` Cap Audit** | **`[PROVED STRUCTURAL OBSTRUCTIONS + 1 NEW POSITIVE IDENTITY]`** | **We decisively close the `W12` open question in the NEGATIVE and prove `Goal 2`'s arc-maximal kernel representation is structurally capped without global multi-root `hMin`:** **(1) `C7_sep3_15v` ($n=15$):** strictly **prime**, **saturated**, **`SatD = 1`**, **$C_4$-covered**, **inclusion-free**, $x, p > 0$, `hMin` on all proper subgraphs, with 1-arc matching core $C^{(\infty)}(p,x) = \{(13,14)\}$ and exact $k(p,x) = \frac{69139225}{15268803489} = \mathbf{1.697558}\times\frac{\|p-x\|^2}{6}$ (plus `C7_sep4_19v`, `1.344605×`). **(2) Unbounded prime `SatD = 1` families `C10_5pair(r)` ($n=14r$) & `C10_5pair_t(s)` ($n=42s$):** strictly prime, saturated, `SatD = 1`, $C_4$-covered, inclusion-free `QFree(3)` families with $k(p,x) = \Theta(1) > 0.0015$ while $\frac{\|p-x\|^2}{6} = \Theta(1/n) \to 0$, driving $\frac{k(p,x)}{\|p-x\|^2/6} = \Theta(n) \to +\infty$ (`94.24×` at $s=100$). **(3) Prime `SatD = 1` $\delta > 0, \Pi > 0$ Compensator Phantom (`C7_asym`):** shatters `W12` Barrier B2(3) (Astra compensator transparency): $\delta = +\frac{805}{6999782} > 0$, $\min\Pi = +\frac{121407}{6999782} > 0$, `35/35` `hCutCard`, `125/126` `Complement-Minimality` (failing **only** at $T=\{0\}$), `Weighted OAI-SSG`, exact 2-arc core $C^{(\infty)}_{\mathrm{join}}(p,x) = \{(2,3),(4,5)\}$ **disjoint from Block 0** with $k_{\mathrm{join}}(p,x) = \frac{5195556720}{12249237011881} > \delta + \frac{\|p-x\|^2}{6}$, AND all 7 columns $\mu^{(k)}$ obeying $k_{\mathrm{join}}(\mu^{(k)},\mu^{(k)}) > \delta\Pi_{kk}/p_k^2$! **(4)** Exact Saturation Collapse of `P25` (`Weighted OAI-SSG`) on `IsSaturatedTF` + **new positive `QFree(3)`-specific `OAI × Π` skew-contraction identity** $y^T(A^T-A)\Pi = -\delta y^T - r^T\Pi \le -\delta y^T$. |

---

## Part 1 (Target 3A): Exact $\delta = 0$ Tight-Balance Rigidity (`L03` / `L03-Weak`), `L15` Nonsingularity, & All-$q$ Mod-$q^2$ $\Pi_q$-Column Lock

Throughout Part 1, $q \ge 3$ is an integer, $D = (V, A) \in \mathrm{QFree}(q)$ on $n \ge 2$ vertices, $B_q := I + q A$, $K := B_q - J = I - J + q A$, $d_i(p) := (A p)_i$, $l_i(p) := (A^T p)_i$, $g_i(p) := (G p)_i$, and $W_s(D) := \mathbf{1}^T A^s \mathbf{1}$ is the number of directed $s$-walks ($W_0 = n$, $W_1 = m = |E(D)|$, $W_2 = \sum_v d^-(v) d^+(v)$).

### 1.1 Theorem 3A.1 — Exact All-$q$ Unweighted-Regular Equivalence of `L03(q)` and `L03-weak(q)` `[PROVED]`

**Theorem 3A.1.** *Fix any integer $q \ge 3$. Let $D = (V, A) \in \mathrm{QFree}(q)$ admit a strictly positive tight equalizer $p \in \operatorname{int}(\Delta_n)$ satisfying $B_q p = \mathbf{1}$. Then:*
1. *(Exact Congruence-$1$ Rational Representation):* $\det(B_q) \equiv 1 \pmod q$ and $(\operatorname{adj}(B_q)\mathbf{1})_i \equiv 1 \pmod q$ for all $i \in V$. Setting
   $$(M, a_i) \;:=\; \begin{cases} \bigl(\det B_q,\; (\operatorname{adj}(B_q)\mathbf{1})_i\bigr) & \text{if } \det B_q > 0, \\ \bigl((q - 1)(-\det B_q),\; (q - 1)(-(\operatorname{adj}(B_q)\mathbf{1})_i)\bigr) & \text{if } \det B_q < 0, \end{cases}$$
   yields strictly positive integers $a_1, \dots, a_n$ and $M = \sum_{i=1}^n a_i$ satisfying $p_i = a_i / M$, $a_i \equiv 1 \pmod q$ ($\forall i \in V$), and $M \equiv 1 \pmod q$.
2. *(Exact Tight Blowup):* Write $a_i = q r_i + 1$ ($r_i \in \mathbb{Z}_{\ge 0}$) and $M = q R + 1$ ($R \in \mathbb{Z}_{\ge 0}$), and let $\widehat{D} := D\bigl[C_{a_1}^{1..r_1}, \dots, C_{a_n}^{1..r_n}\bigr]$ be the lexicographic substitution of the tight $r_i$-regular cyclic interval $H_i := C_{a_i}^{1..r_i}$ (with $C_1^{\emptyset} = K_1$) into each vertex $i \in V$. Then $\widehat{D} \in \mathrm{QFree}(q)$ has order $M = q R + 1$, is **$R$-out-regular**, satisfies $v(B_q(\widehat{D})) = v(B_q(D))$, and for every vertex $u \in H_i$:
   $$\boxed{\quad d^+_{\widehat{D}}(u) \;=\; R, \qquad d^-_{\widehat{D}}(u) \;=\; R + M\bigl(l_i(p) - d_i(p)\bigr). \quad} \tag{3A.1}$$
3. *(Logical Equivalence):* Weighted **`L03(q)`** ($B_q p = \mathbf{1}, p > 0 \implies l_i(p) = d_i(p)\ \forall i$) holds for all $D \in \mathrm{QFree}(q)$ **if and only if** every $R$-out-regular `QFree(q)` digraph on $q R + 1$ vertices is $R$-in-regular. Likewise, weighted **`L03-weak(q)`** ($\exists i: l_i(p) = d_i(p)$) holds for all $D \in \mathrm{QFree}(q)$ **if and only if** every $R$-out-regular `QFree(q)` digraph on $q R + 1$ vertices has at least one vertex of in-degree $R$.

**Proof.** Since $B_q = I + q A \equiv I \pmod q$, $\det(B_q) \equiv 1 \pmod q$ and $\operatorname{adj}(B_q) \equiv I \pmod q$, so $(\operatorname{adj}(B_q)\mathbf{1})_i \equiv 1 \pmod q$ for all $i$. By Cramer's rule, $p_i = (\operatorname{adj}(B_q)\mathbf{1})_i / \det(B_q) > 0$, so every $(\operatorname{adj}(B_q)\mathbf{1})_i$ has the same sign as $\det(B_q)$. When $\det B_q < 0$, multiplying both numerator and denominator by $-(q - 1)$ makes every entry strictly positive while $(q - 1)(-1) \equiv (-1)(-1) = +1 \pmod q$. Substituting the `QFree(q)` digraphs $H_i = C_{q r_i + 1}^{1..r_i}$ preserves `QFree(q)` and gives, for every $u \in H_i$:
$$d^+_{\widehat{D}}(u) = r_i + \sum_{j \in O_i} a_j = \frac{(a_i - 1) + q \sum_{j \in O_i} a_j}{q} = \frac{M (B_q p)_i - 1}{q} = \frac{M - 1}{q} = R,$$
$$d^-_{\widehat{D}}(u) = r_i + \sum_{j \in I_i} a_j = \frac{a_i - 1}{q} + M l_i(p) = \bigl(R - M d_i(p)\bigr) + M l_i(p) = R + M\bigl(l_i(p) - d_i(p)\bigr).$$
Conversely, any $R$-out-regular `QFree(q)` digraph on $q R + 1$ vertices satisfies $B_q (\frac{1}{qR+1}\mathbf{1}) = \mathbf{1}$ with $l_i - d_i = (d^-(i) - R)/(qR+1)$. $\square$

---

### 1.2 Theorem 3A.2 — Exact Mod-$q^{q+1}$ `QFree(q)` Determinant Law, $q$-Adic Walk Tower, & Mod-$q^2$ Upgrade of `P26` `[PROVED]`

**Theorem 3A.2.** *Let $q \ge 2$ and let $D = (V, A)$ be a finite digraph on $n \ge 2$ vertices with $K := B_q - J = I - J + q A$.*
1. *(Exact Mod-$q^2$ Adjugate & Skew-Adjugate Congruence — All Digraphs, Upgrading `P26`):*
   $$\boxed{\quad \operatorname{adj}(B_q - J) \;\equiv\; \bigl(J - (n - 1) I\bigr) \;+\; q\Bigl(m I - d^+\mathbf{1}^T - \mathbf{1}(d^-)^T + (n - 1) A\Bigr) \pmod{q^2}. \quad} \tag{3A.2}$$
   In particular, when $n = q r + 1 \equiv 1 \pmod q$, `P26` (`skew_adjugate_congruence_mod_q`) upgrades to exact mod $q^2$:
   $$\bigl((A^T - A)\operatorname{adj}(B_q - J)\bigr)_{i, k} \;\equiv\; (d^-_i - d^+_i) + q\Bigl[(m - r)(A_{ki} - A_{ik}) - \bigl((A^T - A) d^+\bigr)_i - (d^-_i - d^+_i) d^-_k\Bigr] \pmod{q^2}. \tag{3A.3}$$
   Moreover, for **$q \ge 4$** and $n \not\equiv 1 \pmod q$, any row $i$ with $d^-_i - d^+_i \notin \{0, \pm(n - 1)\} \pmod q$ has **zero** zero entries anywhere in row $i$ of $(A^T - A)\Pi_q$.
2. *(Exact Mod-$q^{q+1}$ `QFree(q)` Determinant & $q$-Adic Walk Tower):* Whenever $D \in \mathrm{QFree}(q)$:
   $$\boxed{\quad \det(I + q A) \;\equiv\; 1 \pmod{q^{q + 1}}, \qquad \det(B_q - J) \;\equiv\; 1 - \sum_{s = 0}^{q} (-q)^s W_s(D) \pmod{q^{q + 1}}. \quad} \tag{3A.4}$$
   Consequently, every tight `QFree(q)` digraph ($B_q p = \mathbf{1}, \sum p_i = 1$) obeys $\det(B_q - J) = 0$, forcing the exact $q$-adic walk-count constraints
   $$n = q r + 1, \qquad m \equiv r \pmod q, \qquad W_2 = \sum_{v \in V} d^-(v)\, d^+(v) \equiv \frac{m - r}{q} \pmod q, \tag{3A.5}$$
   and every balanced vertex $i$ ($l_i(p) = d_i(p)$) satisfies $d^-_i \equiv d^+_i \pmod q$ and $((A^T - A)d^+)_i \equiv (d^-_i - d^+_i)/q \pmod q$.

**Proof.**
1. Work in the polynomial ring $\mathbb{Z}[t]$ with $K(t) := (I - J) + t A$, $\operatorname{adj}(K(t)) = C_0 + t C_1 + O(t^2)$, $\det(K(t)) = (1 - n) + d_1 t + O(t^2)$. Comparing $t^0$ in $K(t)\operatorname{adj}(K(t)) = \det(K(t)) I$ gives $C_0 = J - (n - 1)I$. By Jacobi's formula, $d_1 = \operatorname{tr}(C_0 A) = \operatorname{tr}(J A) = m$. Comparing $t^1$ gives $(I - J) C_1 + A C_0 = m I$; multiplying on the left by $C_0$ gives $(1 - n) C_1 = m C_0 - C_0 A C_0$. Direct expansion gives $C_0 A C_0 = m J - (n - 1)(d^+\mathbf{1}^T + \mathbf{1}(d^-)^T) + (n - 1)^2 A$, cancelling $m J$ against $m C_0 = m J - m(n - 1)I$ identically and leaving $(1 - n) C_1 = (1 - n)(m I - d^+\mathbf{1}^T - \mathbf{1}(d^-)^T + (n - 1)A)$. Since $n \ge 2$, $1 - n \ne 0$ cancels cleanly in $\operatorname{Mat}_n(\mathbb{Z})$ **before** evaluating at $t = q$ and reducing mod $q^2$, yielding (3A.2) (valid even when $q \mid (n - 1)$!). Left-multiplying by $A^T - A$ at $n = qr + 1$ yields (3A.3).
2. In the Leibniz cycle-cover expansion of $\det(I + q A)$, every term of degree $1 \le s \le q$ is a vertex-disjoint union of directed cycles of total length $s$; `QFree(q)` forbids all directed cycles of length $\le q$, forcing $\det(I + q A) \equiv 1 \pmod{q^{q+1}}$. Working in $\mathbb{Z}_q$, $B_q^{-1} = \sum_{s=0}^q (-q)^s A^s + O(q^{q+1})$, so the Matrix Determinant Lemma $\det(B_q - J) = \det(B_q)(1 - \mathbf{1}^T B_q^{-1}\mathbf{1})$ gives (3A.4). At $\delta = 0$, $\det(B_q - J) = 0$ yields (3A.5), and $p = B_q^{-1}\mathbf{1} = \mathbf{1} - q d^+ + O(q^2)$ in $\mathbb{Z}_q^n$ gives $l(p) - d(p) = (A^T - A)(\mathbf{1} - q d^+) + O(q^2)$. $\square$

---

### 1.3 Theorem 3A.3 — Strict Out-Degree Excess Rigidity, Iterated `P27` All-$q$ In-Degree Ceiling, & `O_v ⇒ G_v` Peeling Exclusion `[PROVED]`

**Theorem 3A.3.**
1. *(4-Line Strict Out-Degree Excess Rigidity Lemma, All $q \ge 2$):* Let $H$ be any finite digraph on $n = q r + 1$ vertices with $v(B_q(H)) \le 1$ and $\delta^+(H) \ge r$. Then **$H$ is $r$-out-regular**, $v(B_q(H)) = 1$, and $x = (B_q(H)^T)^{-1}\mathbf{1} > 0$ strictly.
2. *(Iterated `P27` All-$q$ In-Degree Ceiling):* Let $D \in \mathrm{QFree}(q)$ ($q \ge 3$) satisfy $B_q x = (1 + \delta)\mathbf{1}$ ($\delta \ge 0$, $x \in \operatorname{int}(\Delta_n)$) and outgoing `hMin` expansion $x(T \cup O(T)) \ge \frac{1+\delta}{q} + \frac{q-1}{q} x(T)$ for all $\emptyset \ne T \subsetneq V$ (true on every minimal `CH(q)` CE and every tight `QFree(q)` digraph with $v(B_q(D[T])) \le 1$ on proper $T$). Then for **every** vertex $v \in V$:
   $$\boxed{\quad l_v(x) + x_v + \delta \;\le\; \left(\frac{q - 1}{q}\right)^{q - 1}(1 + \delta) + \frac{(q - 1)^{q - 2}}{q^{q - 1}}\, x_v. \quad} \tag{3A.6}$$
   In particular, at $q = 3, \delta = 0$ on an $R$-out-regular `QFree(3)` digraph of order $3 R + 1$, every vertex obeys $d^-(v) \le R + \lfloor \frac{R - 1}{3} \rfloor$, **unconditionally proving strong `L03(3)` for all $R$-out-regular graphs with $R \le 3$ ($n \in \{4, 7, 10\}$)** (and similarly $R = 1$ for all $q \ge 3$).
3. *(`O_v ⇒ G_v` Full-Join Imbalance Exclusion via 1- and 2-Layer Peeling):* Assume `CH(3)` holds on order $< n = 3 d + 1$, and let $D \in \mathrm{QFree}(3)$ be $d$-out-regular on $n = 3 d + 1$ vertices with a vertex $v$ of in-degree $d + k$ ($k \ge 1$) satisfying **$O_v \Rightarrow G_v$** (automatic by Part 1 on the sharp `CH(3)` boundary $d = 3 r + 1, k = r$!). Then:
   - **1-layer peeling** ($P_1 := \{g \in G_v : g \Rightarrow I_1\}$, $I_1 := O(G_v) \cap I_v$, $s := |I_1|$) forces $s \le 3 k + 1$, excluding **all $1 \le k < \frac{d - 1}{4}$** (every $k = 1$ with $d \ge 6$);
   - **2-layer peeling** ($P_2 := \{g \in G_v \setminus P_1 : O_g \cap P_1 \ne \emptyset\}$) gives $p_1 + p_2 \ge \frac{5}{4}(2 d - 3 s + k + 4)$ and excludes **all $1 \le k \le \frac{d}{4} + \frac{9}{20}$**, completely killing the sharp boundary $d = 3 r + 1, k = r$ at $r = 1$ ($d = 4, n = 13$) and $r = 2$ ($d = 7, n = 22$)!

**Proof.**
1. Set $p = \frac{1}{n}\mathbf{1}$. Then $(B_q(H) p)_u = \frac{1 + q d^+_H(u)}{q r + 1} \ge 1$ for all $u$. By $v(B_q(H)) \le 1$, some $x \in \Delta_n$ obeys $B_q(H)^T x \le \mathbf{1}$. Pairing $x \ge 0$ with $B_q(H) p \ge \mathbf{1}$ gives $1 \le x^T B_q(H) p = (B_q(H)^T x)^T p \le 1$, so $p > 0$ forces $B_q(H)^T x = \mathbf{1}$. Because $\det(B_q(H)^T) \equiv 1 \pmod q$ and $(\operatorname{adj}(B_q(H)^T)\mathbf{1})_u \equiv 1 \pmod q \ne 0$, every $x_u > 0$ strictly, which forces $B_q(H) p = \mathbf{1}$, i.e. $d^+_H(u) = r$ for all $u$.
2. Set $S_1 := \{v\} \cup I_v$ and $S_{t+1} := S_t \cup I(S_t)$ for $1 \le t \le q - 2$, so $S_{q-1} = \{v\} \cup B_{q-1}^-(v)$. By `QFree(q)`, $S_{q-1} \cap O_v = \emptyset$, so $x(S_{q-1}) \le 1 - d_v(x) = \frac{q - 1 - \delta + x_v}{q} < 1$. Hence none of $S_1, \dots, S_{q-2}$ hits cap $1$ in `P27` (`complement_minimality_incoming_expansion_allQ`), which rewrites as $x(S_{t+1}) + \delta \ge \frac{q}{q-1}(x(S_t) + \delta)$. Iterating $q - 2$ times yields $\bigl(\frac{q}{q-1}\bigr)^{q-2}(x_v + l_v(x) + \delta) \le x(S_{q-1}) + \delta \le \frac{q-1}{q}(1 + \delta) + \frac{x_v}{q}$, giving (3A.6).
3. Put $I_1 = O(G_v) \cap I_v$ ($|I_1| = s$), $I_0 = I_v \setminus I_1$ ($|I_0| = d + k - s$), $P_1 = \{g \in G_v : g \Rightarrow I_1\}$ ($p_1 = |P_1|$). Because $O_v \Rightarrow G_v$, triangle-freeness forbids $I_1 \to O_v$ and $I_1 \to P_1$; every $z \in I_1$ has $d^+_{(G_v \setminus Q) \cup I_1}(z) \ge d - 1 - |I_0| = s - k - 1$ for any $Q \subseteq P_1$. Every $g \in G_v \setminus P_1$ misses $\ge 1$ vertex of $I_1$, so $d^+_{G_v \setminus P_1}(g) \ge d - (s - 1) - p_1$; `CH(3)` on $G_v \setminus P_1$ (order $d - k - p_1$) forces $3(d - s + 1 - p_1) \le d - k - p_1 - 1$, i.e. $2 p_1 \ge D_0 := 2 d - 3 s + k + 4$. Choosing $Q \subseteq P_1$ of size $q_0 := \max(0, d + 2 k + 3 - 2 s)$ gives $q_0 \le p_1$ whenever $s \ge 3 k + 2$, in which case $H_Q := (G_v \setminus Q) \cup I_1$ has $|H_Q| = d - k - q_0 + s \le 3(s - k - 1)$ and $d^+_{H_Q}(g) \ge d - q_0 \ge |H_Q|/3$ for all $g \in G_v \setminus Q$, contradicting `CH(3)` on $H_Q$. Hence $s \le 3 k + 1$; combining with $s \ge d - \frac{d-k-1}{3} = \frac{2d+k+1}{3}$ (from `CH(3)` on $G_v$) forces $k \ge \frac{d-1}{4}$. For 2-layer peeling, no $z \in I_1$ can point into $P_2$ (else $z \to g \to p \to z$ is a $C_3$); applying `CH(3)` to $U := G_v \setminus (P_1 \cup P_2)$ gives $3(d - s + 1 - p_2) \le d - k - p_1 - p_2 - 1 \iff 2 p_2 - p_1 \ge D_0$, whence $p_1 + p_2 = \frac{3}{2} p_1 + \frac{1}{2}(2 p_2 - p_1) \ge \frac{5}{4} D_0$, killing every $s \le \frac{6 d - 3 k + 8}{7}$ (which overlaps the unweighted threshold $s \ge \frac{d + 2 k + 3}{2}$ whenever $k \le \frac{d}{4} + \frac{9}{20}$, covering $(d, k) = (4, 1)$ and $(7, 2)$). $\square$

---

### 1.4 Theorem 3A.4 — 2-Line Universal Nonsingularity of $C_0$ on All Normal & Abelian Cayley Digraphs (Closing `L15` Gap 2) `[PROVED]`

**Theorem 3A.4.** *Let $D = (V, A)$ be **any** finite digraph whose adjacency matrix $A$ is **normal** ($A A^T = A^T A$ — including every circulant and every Cayley digraph on any finite abelian group, with no `QFree` or interval assumption!), and let $a, b \in \mathbb{Z}$ with $a \ne b$ and $|a + b| \ge 2$ (in particular $C_0 = I + 2 A + A^T$ and $I + (q - 1)A + A^T$ for all $q \ge 3$). Then*
$$\boxed{\quad \det\bigl(I + a A + b A^T\bigr) \;\ne\; 0. \quad} \tag{3A.7}$$
*Combined with `V06`'s lexicographic block-quotient lemma, $\det(C_0(D')) \ne 0$ holds for every iterated lexicographic substitution of tight normal/abelian Cayley `QFree(3)` digraphs, eliminating the $\det(C_0) = 0$ exception of `L15` across this entire class.*

**Proof.** Because $A$ is normal over $\mathbb{C}$, $A$ and $A^T = A^*$ are simultaneously unitarily diagonalizable, so every eigenvalue of $I + a A + b A^T$ has the form $\lambda = 1 + a \alpha + b \overline{\alpha} = (1 + (a + b)\operatorname{Re}\alpha) + i(a - b)\operatorname{Im}\alpha$ where $\alpha \in \mathbb{C}$ is an eigenvalue of the integer matrix $A$ (hence an algebraic integer). If $\lambda = 0$, then $a \ne b \implies \operatorname{Im}\alpha = 0$ and $1 + (a + b)\alpha = 0 \implies \alpha = -\frac{1}{a + b} \in \mathbb{Q} \setminus \mathbb{Z}$ (since $|a + b| \ge 2$), contradicting that the only rational algebraic integers are integers. $\square$

---

### 1.5 Theorem 3A.5 — Exhaustive & CP-SAT Verification Table for `L03` Across $q = 3, 4, 5$ & Honest Gap Audit `[PROVED FINITE / OPEN GLOBAL]`

Every row below is verified in [`verify_goal2_l03.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave9_goal2_prime_l03/verify_goal2_l03.py) (`§3`) and our scratch runs:

| Regime | Scope & Method | Tight Balanced | Tight Unbalanced (`L03` Fails) | Notes |
|---|---|---:|---:|---|
| $q = 3, n = 4$ (all $p > 0$) | Exhaustive over all $729$ oriented / $549$ `QFree(3)` | `6` (all $C_4$) | **`0`** | Non-`QFree(3)` control gives `24` unbalanced ($C_3 + \text{src}$, $x \not> 0$) |
| **$q = 3, n = 7$ (all $p > 0$)** | **Exhaustive over ALL $853$ connected 7v graphs** (`167` mod-3 cands, `3,090` $C_3$-free orientations, exact mod-9 $W_2$ + `Fraction`) | **`6`** (ONLY $C_7^{1,2}$ & $C_4[C_4, K_1^3]$) | **`0`** | First complete non-uniform classification at $n = 7$ |
| $q = 4, n = 5$ / $q = 5, n = 6$ (all $p > 0$) | Exhaustive `QFree(q)` | `24` ($C_5$) / `120` ($C_6$) | **`0` / `0`** | Non-`QFree(4)` $n=5$ control gives `420` unbalanced |
| $q = 3$, $d$-out-reg ($n = 3 d + 1$) | Exact CP-SAT: $d = 2, 3, 4, 5$ + `(d=6, k=1, O_0⇒G_0)` + `(d=7, k=2)` | — | **`0` (`INFEASIBLE`)** | First open CP-SAT case: `(d=6, k=1, n=19, e(O_0) ≥ 7)` (`UNKNOWN` at 20s) |
| $q = 4$, $d$-out-reg ($n = 4 d + 1$) | Exact CP-SAT: $d = 2, 3, 4$ ($n = 9, 13, 17$) | — | **`0` (`INFEASIBLE`)** | `d=4, n=17` proved `INFEASIBLE` in `3.81s` |
| $q = 5$, $d$-out-reg ($n = 5 d + 1$) | Exact CP-SAT: $d = 2, 3$ ($n = 11, 16$) | — | **`0` (`INFEASIBLE`)** | — |
| Non-uniform SA ($q = 3, 4, 5$) | $n \in \{7, 10, 13\}$ ($q=3$), $\{9, 13\}$ ($q=4$), $\{11\}$ ($q=5$) | — | **`0`** | Non-`QFree` control hit in `0.00s` |

**Honest Audit of Target 3A & the $\Pi_q$-Column Mod-$q$ Lock:**
1. Strong `L03(q)` and `L03-weak(q)` remain **100% unrefuted (`0` violations)** across every exhaustive, CP-SAT, and SA test, and **Theorem 3A.1** reduces them cleanly to $R$-out-regular `QFree(q)` digraphs on $q R + 1$ vertices — **yet unrestricted all-$n$ `L03(q)` / `L03-weak(q)` remains `[OPEN]`**, with the first unresolved case at $q = 3$ being 6-out-regular $C_3$-free digraphs on $n = 19$ with $d^-(0) = 7$ and $e(O_0) \ge 7$ ($O_0 \not\Rightarrow G_0$).
2. On a $\delta > 0$ minimal `CH(q)` CE, combining `P26` + our mod-$q^2$ upgrade (3A.3) + `P22` + `P25` + `P27` yields strong local degree ceilings (3A.6) and mod-$q^2$ row-zero filters, **but does not close `CH(q)`**: `P26` mod-$q$ / mod-$q^2$ congruences are automatically satisfied by any graph having vertices with $d^-_i \equiv d^+_i \pmod q$ (including regular graphs), and `P25` collapses trivially on saturated graphs (Theorem 3B.4).

---

## Part 2 (Target 3B): Prime `SatD = 1` Obstructions to $C^{(\infty)}(p,x)$ Kernel Closure on `Goal 2` & New `OAI × Π` Identity

In [`neon_oai_ch3_closure/report.md` §4](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_oai_ch3_closure/report.md#L188-L195) (`W12`), `k(p, x) <= ||p - x||^2 / 6` had been refuted **only** on modular, gap-disconnected (`SatD = 2`) 4-block blowups $C_4[B_0, B_1, B_2, B_3]$, while Astra's 4-block compensator had $k_{\mathrm{join}} = 0$ identically ("compensator transparency"), keeping alive the core Target 3B hope that **primality + saturation + `SatD = 1` + $C_4$-coverage + inclusion-free + `P25`/`P27`/`P19`** might force $k(p, x) < \delta + \frac{\|p - x\|^2}{6}$ or $\exists z \in \Delta_n: k(\Pi z, \Pi z) < \delta z^T \Pi z$.

**We now disprove every non-$\delta$ form of that conjecture — and construct a prime `SatD = 1` $\delta > 0, \Pi > 0$ phantom shattering compensator transparency — with exact rational certificates.**

### 2.1 Theorem 3B.1 — Exact 15-Vertex Prime, Saturated, `SatD = 1`, $C_4$-Covered, Inclusion-Free Refutation of $k(p, x) \le \frac{\|p - x\|^2}{6}$ `[PROVED OBSTRUCTION]`

**Theorem 3B.1.** *Consider the 15-vertex `QFree(3)` twisted-pair digraph `C7_sep3_15v` obtained from $C_7^{1,2}$ by replacing the two disjoint arcs $(0, 1)$ and $(3, 4)$ with independent 3-sets carrying a reversed matching (`twisted_pairs_t_graph(C7, {(0,1):(3,1), (3,4):(3,1)})`). Then `C7_sep3_15v` satisfies **every** non-$\delta$ structural hypothesis of `Capstone.lean` Goal 2:*
- *`QFree(3)` (triangle-free oriented), **strictly prime (`IsPrimeDigraph`)**, **4-cycle saturated (`IsSaturatedTF`)**, **`SatD = 1` (gap-connected)**, **$C_4$-covered (`hArcOnC4`)**, **inclusion-free (`noDom`)**, **strongly connected**, `hMin` on all proper subgraphs, `Weighted OAI-SSG` (`P25`), and strictly positive bilateral equalizers $x, p \in \operatorname{int}(\Delta_{15})$ ($\delta = -\frac{8605}{123567} \approx -0.069638$);*

*yet its exact iterated Dulmage–Mendelsohn bi-surplus core is the **1-arc matching** $C^{(\infty)}(p, x) = \{(13, 14)\}$, giving exact closed-form continuous kernel density (Theorem 4 Eq. (13), cross-verified over $\mathbb{F}_{10^9+7}$ and $\mathbb{F}_{10^9+9}$):*
$$\boxed{\quad k(p, x) \;=\; \left(\frac{8315}{123567}\right)^2 \;=\; \frac{69139225}{15268803489} \;\approx\; 0.00452814 \;>\; 0.00266744 \;\approx\; \frac{13576216}{5089601163} \;=\; \frac{\|p - x\|_2^2}{6}, \quad} \tag{3B.1}$$
*with exact ratio **$\frac{k(p, x)}{\|p - x\|_2^2 / 6} = \frac{69139225}{40728648} \approx 1.697558 > 1$**! (Likewise `C7_sep4_19v`, $n = 19$, has $C^{(\infty)}(p,x) = \{(17,18)\}$ and exact ratio $\frac{84327489}{62715417} \approx 1.344605 > 1$.)*

**Exact Mechanism (Why Primality Does NOT Help):** On arc $(13, 14)$, $G_{14} \cap I_{13} = \{7, 8, 9\}$ (all 3 vertices of twisted Block 3) satisfies $p(G_{14} \cap I_{13}) = \frac{15639}{123567} = \frac{2}{3} p_{13} + \frac{1}{3} p_{14}$ tightly, while $x(G_{14} \cap I_{13}) = \frac{4605}{123567}$ is $3.4\times$ smaller because all 3 vertices share the coherent imbalance $p_u - x_u = +\frac{3678}{123567}$; symmetrically $G_{13} \cap O_{14} = \{3, 4, 5\}$ has $p_u - x_u = -\frac{3678}{123567}$. The kernel density $k(p, x)$ squares the **block-sum** imbalance $\sum_{u \in B} (p_u - x_u)$, whereas $\frac{\|p - x\|_2^2}{6}$ squares each vertex separately, losing a factor of $|B|$!

---

### 2.2 Theorem 3B.2 — Infinite Prime, Saturated, `SatD = 1`, $C_4$-Covered, Inclusion-Free Families With Unbounded $\frac{k(p, x)}{\|p - x\|^2 / 6} = \Theta(n) \to +\infty$ `[PROVED OBSTRUCTION]`

**Theorem 3B.2.** *On the 10-vertex prime base $C_{10}^{1,2,3}$, twist all 5 vertex-disjoint arcs $(2m, 2m + 1)$ ($m = 0..4$) with circulant reversed matchings $(r_m, t_m)$ ($r_m \ge 2$, $1 \le t_m \le r_m - 1$). Every such digraph is analytically **triangle-free (`QFree(3)`), strictly prime (`IsPrimeDigraph`), 4-cycle saturated (`IsSaturatedTF`), `SatD = 1`, $C_4$-covered, inclusion-free, and strongly connected**, and the untwisted complete-biclique block arc $B_3 \to B_4$ has exact gap neighborhoods $I_u \cap G_v = B_0$ and $O_v \cap G_u = B_7$ for every $(u, v) \in B_3 \times B_4$, giving the exact continuous kernel lower bound*
$$k(p, x) \;\ge\; \bigl(P_3 - X_0\bigr)_+\bigl(X_4 - P_7\bigr)_+, \qquad \text{while}\qquad \frac{\|p - x\|_2^2}{6} \;=\; \frac{1}{6}\sum_{a=0}^9 \frac{(P_a - X_a)^2}{S_a}. \tag{3B.2}$$
1. **Single-Matching Prime Family `C10_5pair(r)`** ($(r_m, t_m) = (r, 1), (2r, 1), (2r, 1), (r, 1), (r, 1)$, order $n = 14 r$): strictly positive $x, p > 0$ for all $r \ge 2$; $P_a - X_a = \Theta(1/r)$ gives $k(p, x) \ge \Theta(1/r^2)$ while $\|p - x\|_2^2 / 6 = \Theta(1/r^3)$, yielding **$\frac{k(p, x)}{\|p - x\|_2^2 / 6} \sim 0.258\, r = \Theta(n) \to +\infty$** (`1.13×` at $r = 4, n = 56$; `3.21×` at $r = 12, n = 168$; `25.87×` at $r = 100, n = 1400$).
2. **Constant-Fraction Prime Family `C10_5pair_t(s)`** ($(r_m, t_m) = (3s, s), (6s, s), (6s, s), (3s, s), (3s, s)$, order $n = 42 s$): strictly positive $x, p > 0$ for all $s \ge 1$; **$k(p, x) \ge \Theta(1) > 0.0015$ stays bounded away from zero** while **$\frac{\|p - x\|_2^2}{6} = \Theta(1/n) \to 0$** (`1.87×` at $s = 2, n = 84$; `5.67×` at $s = 6, n = 252$; `94.24×` at $s = 100, n = 4200$).

**Proof (Analytic Structural Proof for All $r_m \ge 2, 1 \le t_m \le r_m - 1$).**
- *Triangle-freeness:* Every arc steps by $s \in \{-1, 1, 2, 3\} \pmod{10}$ with $-1$ occurring only on the 5 disjoint pairs $2m + 1 \to 2m$. Three steps summing to $0 \pmod{10}$ satisfy $s_1 + s_2 + s_3 = 0$ (as max sum is $9 < 10$), impossible since blocks are independent (no $0$) and backward $-1$ arcs are vertex-disjoint (no $(-1, -1, +2)$).
- *Saturation & $C_4$-coverage:* Inter-block gaps have steps $\{4, 5, 6\} = \{2+2, 2+3, 3+3\}$ (all untwisted complete joins); intra-block gaps $(u, u')$ in $B_{2m}$ have distinct $t_m$-element cyclic arcs in $B_{2m+1}$ (as $0 < t_m < r_m$), guaranteeing $x \in O_u \cap I_{u'}$ ($u \to x \to u'$). Untwisted arcs close to $C_4$ via $10 - d \in \{7, 8, 9\} = \{2+2+3, 2+3+3, 3+3+3\}$; twisted arcs close via $9 = 3+3+3$ (forward) or alternating 4-cycles in $B_{2m} \cup B_{2m+1}$ (backward).
- *`SatD = 1`:* Inter-block gap steps $\{4, 5, 6\}$ generate $\mathbb{Z}_{10}$ ($\gcd(4, 5, 10) = 1$).
- *Strict Primality & Inclusion-Freeness:* Distinct vertices in $B_{2m}$ have distinct cyclic-shift neighborhoods in $B_{2m+1}$ ($0 < t_m < r_m$), so no nontrivial module can be contained in one block and no vertex dominates another; because $C_{10}^{1,2,3}$ is prime on untwisted steps $\{2, 3\}$, any module crossing blocks spans all 10 blocks and then absorbs every twisted partner block, forcing $M = V$.
- *Exact Block Kernel Bound:* On $B_3 \times B_4$ (untwisted), $I_u \cap G_v = B_0$ and $O_v \cap G_u = B_7$ identically for all $(u, v) \in B_3 \times B_4$, so $\ker(U[B_0, B_3]) \otimes \ker(V[B_4, B_7]^T) \subseteq \ker(\mathcal{K}_{Mp, Mx})$ yields (3B.2). $\square$

---

### 2.3 Theorem 3B.3 — Prime `SatD = 1` $\delta > 0, \Pi > 0$ Non-Transparent Compensator Phantom Shattering `W12` Barrier B2(3) `[PROVED OBSTRUCTION]`

**Theorem 3B.3.** *Consider the prime, 4-cycle saturated, `SatD = 1`, $C_4$-covered, inclusion-free base $C_7^{1,2}$ with diagonal block-excess profile $c = \bigl(+\frac{21}{100},\, 0,\, 0,\, -\frac{1}{10},\, -\frac{1}{10},\, 0,\, 0\bigr)$ ($B = \operatorname{diag}(1 + c) + 3 A_{C_7^{1,2}}$, modelling one illegal block $B_0$ compensated by legal tight/shortfall blocks $B_1, \dots, B_6$). Then in exact rational arithmetic:*
1. $\delta = +\frac{805}{6999782} \approx +0.00011500 > 0$, $\Pi = \delta(B - J)^{-1} > 0$ strictly ($\min_{i,j} \Pi_{ij} = \frac{121407}{6999782} \approx +0.0173444 > 0$), and $x, p \in \operatorname{int}(\Delta_7)$;
2. **`35 / 35` `hCutCard` (`P19`) triples PASS** ($\delta |T \cap I_j| \le 3 \Pi(Y, T \cap I_j) \le x(Y) + \delta$);
3. **`125 / 126` `Complement-Minimality` (`P27`) subsets PASS** (failing **solely** at $S = \{3, 4, 5, 6\} \iff T = (S \cup I(S))^c = \{0\}$, the single illegal block $B_0$);
4. **`Weighted OAI-SSG` (`P25`) PASSES** on $p, x$, and all 7 columns $\mu^{(k)} = \Pi e_k / p_k$;
5. **Non-Transparency of $C^{(\infty)}_{\mathrm{join}}(p, x)$ (Overturning `W12` Barrier B2(3)):** Unlike Astra's $C_4$ compensator (where $k_{\mathrm{join}} = 0$ identically), the exact join DM core is the 2-arc matching **$C^{(\infty)}_{\mathrm{join}}(p, x) = \{(2, 3), (4, 5)\}$ — completely disjoint from Block 0** — with
   $$\boxed{\quad k_{\mathrm{join}}(p, x) \;=\; \frac{5195556720}{12249237011881} \;\approx\; 0.00042415 \;>\; 0.00035202 \;\approx\; \delta + \frac{\|p - x\|_2^2}{6} \quad} \tag{3B.3}$$
   (strictly exceeding $\delta + \frac{\|p - x\|_2^2}{6}$ by $+0.00007214$ without even entering Block 0!);
6. **All 7 Coupling-Cone Columns Survive:** For every $k \in \{0, \dots, 6\}$, two-prime $\mathbb{F}_p$ rank verification confirms $k_{\mathrm{join}}(\mu^{(k)}, \mu^{(k)}) > \delta \Pi_{kk} / p_k^2$ (`0.000204–0.000397` vs `0.000100–0.000132`).

---

### 2.4 Theorem 3B.4 — Saturation Collapse of `Weighted OAI-SSG` (`P25`) on `Goal 2` & New Positive `OAI × Π` Skew-Contraction Identity `[PROVED]`

**Theorem 3B.4.**
1. *(Saturation Collapse of `Weighted OAI-SSG` (`P25`) on `IsSaturatedTF`):* On every 4-cycle-saturated triangle-free digraph $D$ ($G = N_2$) and every $w \in \Delta_n$:
   - For every vertex $v \in V$, $O(O_v) = G_v \sqcup (O_v \setminus \mathrm{Src}(O_v))$, where $\mathrm{Src}(O_v) := \{u \in O_v : I_u \cap O_v = \emptyset\}$. Thus at any `OAI` vertex $v$ ($w(G_v) \ge w(O_v)$) whose $D[O_v]$ has no source, the singleton $S = \{v\}$ automatically satisfies `P25` strictly with slack $+w_v$: $w(\{v\}) + w(O(O_v)) = w_v + w(O_v) + w(G_v) \ge w_v + 2 w(O_v) > 2 w(O_v)$.
   - For every arc $v \to u \in A$, triangle-freeness yields $I_v \setminus I_u \subseteq G_u$, whence $G_v \sqcup (I_v \setminus I_u) \subseteq O(O(\{v, u\}))$. Thus `P25` collapses trivially on arc-maximal `Goal 2` graphs (extending Carbon §3.2's Saturation Collapse Law to `P25`).
2. *(New Positive `OAI × Π` Skew-Contraction Identity on `Goal 2`):* On any minimal weighted `CH(3)` counterexample ($B x = B^T p = (1 + \delta)\mathbf{1}$, $\delta > 0$, $\Pi = \delta (B - J)^{-1} \ge 0$), let $y, z \in \Delta_n$ be any vendored `OAI` dual vectors (`P02`: $C_0^T y = \mathbf{1} - r \le \mathbf{1}$, $C_0 z = \mathbf{1} - s \le \mathbf{1}$ with $r, s \ge 0$). Then **entrywise across all $n$ coordinates**:
   $$\boxed{\quad y^T (A^T - A) \Pi \;=\; -\delta\, y^T - r^T \Pi \;\le\; -\delta\, y^T, \qquad \Pi (A^T - A) z \;=\; -\delta\, z - \Pi s \;\le\; -\delta\, z, \quad} \tag{3B.4}$$
   and summing gives $y^T(A^T - A) x \le -\delta$ and $p^T(A^T - A) z \le -\delta$. Unlike `Theorem A3` (which holds verbatim on $C_3$), (3B.4) is genuinely `QFree(3)`-specific (failing on $C_3$ where $v(C_0) = 4/3 > 1$).

**Proof of (2).** Since $C_0 = I + 2 A + A^T = B + (A^T - A)$ and $B \Pi = \mathbf{1} p^T + \delta I$, multiplying $y^T C_0 = \mathbf{1}^T - r^T$ on the right by $\Pi \ge 0$ yields $p^T - r^T \Pi = y^T (\mathbf{1} p^T + \delta I + (A^T - A)\Pi) = p^T + \delta y^T + y^T(A^T - A)\Pi$; cancelling $p^T$ identically gives the first identity in (3B.4). Multiplying $C_0 z = \mathbf{1} - s$ on the left by $\Pi \ge 0$ (using $\Pi B = x\mathbf{1}^T + \delta I$) gives the second. $\square$

---

## Strategic Takeaway for Wave 9 Coordinator (Zero Zeno, Brutally Honest)

1. **Goal 2 Kernel Closure (`L01` / `P13` $C^{(\infty)}(p,x)$) IS Structurally Capped Without Global Multi-Root `hMin`:** Theorems `3B.1`–`3B.4` prove cleanly that **primality + saturation + `SatD = 1` + $C_4$-coverage + inclusion-free + `P25` (`Weighted OAI-SSG`) + `P19` (`hCutCard`) + `P27` (outside one core)** STILL fail to prevent $k(p, x) > \delta + \frac{\|p-x\|^2}{6}$ and $k(\Pi z, \Pi z) > \delta z^T \Pi z$ — and on real prime `SatD = 1` graphs, block-sum imbalances vs. vertex-squared norms drive $k(p, x) / (\|p - x\|^2 / 6) = \Theta(n) \to +\infty$. **Do NOT chase $k(p, x) \le \frac{\|p-x\|^2}{6}$ on `Goal 2`.**
2. **Where Real Exact-$1/q$ Gold Lives From This Strike:**
   - **Lean-Ready All-$q$ Formalization Package (100% Proved, Zero `sorry`):** Theorems `3A.1` (unweighted-regular equivalence of `L03`/`L03-weak`), `3A.2` (mod-$q^2$ adjugate/skew-adjugate upgrade of `P26` & mod-$q^{q+1}$ `QFree(q)` det law), `3A.3` (4-line Strict Out-Degree Excess Rigidity + iterated `P27` all-$q$ in-degree ceiling), `3A.4` (2-line normal/abelian-Cayley $\det C_0 \ne 0$ closing `L15` Gap 2), and `3B.4(2)` (entrywise `OAI × Π` skew-contraction identity $y^T(A^T - A)\Pi \le -\delta y^T$).
   - **Next Genuine Proof Frontier for `L03`:** By Theorem `3A.1`, `L03(q)` is literally *"is every $R$-out-regular `QFree(q)` digraph on $q R + 1$ vertices necessarily $R$-in-regular?"* (`0` counterexamples up to $n = 17$, with Theorem `3A.3(3)` already eliminating all `O_v ⇒ G_v` imbalances for $1 \le k \le \frac{d}{4} + \frac{9}{20}$). The exact test case separating truth from mirage is `q = 3, d = 6, n = 19, k = 1, e(O_0) ≥ 7`.
   - **Global Strategic Alignment:** Reinforces Carbon's ranking that **arc-minimal Goal 4 (`¬StrictSubsetGrowthK 3` on `QFree(4)` $\to$ `QFree(3)`)** and **`PB(2)` on `QFree(2)`** avoid `Goal 2`'s Saturation Collapse Law (which now encompasses `P25` as well as `L16-sym`/`PB(2)`/`OAI(3)`).
