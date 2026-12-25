# Wave 11 Slot 4: Adaptive Priority Causal Shielding (`Lemma 5.1`), Krieger Syntactic Covers $\mathcal{K}(F, c)$, Bivariate Winding-Zeta Curves $\widetilde{\mathcal{Z}}_{F,c}(z, W)$, and Coloring-Free $r$-Jet Cocycle / Bavard Depth Obstructions

> **Slot:** Wave 11 Slot 4 (Blueprint A Pillar 1 + Moonshot §§3.1–3.2)  
> **Verification Script:** [verify_slot4_shielding_krieger_zeta.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot4_causal_shielding_krieger_zeta/verify_slot4_shielding_krieger_zeta.py) (`python -u -B -W error`, `EXIT 0`, `0` warnings)  
> **Grounding Sources:** [carbon_extend_datg_algebra_dynamics/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/carbon_extend_datg_algebra_dynamics/report.md) (§1, §2.1, §§3.1–3.2), [astra_close_ch_v3/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_close_ch_v3/report.md) (§§2–5, Eq. 14), [appendices.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/appendices.tex) (Open Problem B.1(3)), and [LEADS_LEDGER.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) (`W01`–`W44`, `D01`–`D52`).

---

## Executive Summary & Disposition Matrix

| Target / Claim | Status | Exact Finding |
|---|---|---|
| **Blueprint A `Lemma 5.1` + Tight-Ball `Lemma 5.1b` + Exact Causal Barrier `Theorem 5.1+`** | **`[PROVED]`** | Proved in full (8-line priority-stage induction). Strict strengthening `5.1+` shows *any* shared mark $r \in \bigcap_{a,b} M_\pi(w_{ab}) \cap [0, q-1]$ severs all left/right causal interaction and forces $\Delta \equiv 0$. Verified across 240 direct walk quads ($0$ violations). |
| **Cole–Vishkin Static Shielding vs. Hybrid Top-$m$-Priority + Cole–Vishkin (`Theorem A2`)** | **`[DISPROVED]`** (raw CV) / **`[PROVED]`** (Hybrid) | Raw Cole–Vishkin (`V49 §4.2`) **fails** static vertex shielding (`9/40` quads on $F_3$ with $0 \in V(\gamma)$ had $\Delta \ne 0$ because bit-difference depends on `nxt[i]`). **Hybrid Top-$m$-Priority + Cole–Vishkin** restores 100% exact top-$m$ shielding (`0/40` nonzero $\Delta$) at compressed depth $O(q(m + \log^* h))$. |
| **Moonshot `Theorem 5.2` (Adaptive Priority $c_\pi$ Beating `Eq. 14` / Open Problem B.1(3))** | **`[OBSTRUCTED]`** | **Hard all-$q$, all-$\pi$ obstruction proved (`Theorem A3`).** On $F_a = C_{qa+1}^{1,\dots,a}$ ($s = q + 1/a \downarrow q$), diameter-$q$ blocking inversion forces **actual realized** $\Delta_{c_\pi} = +(2q+1)$ on a $\Theta(1)$ core for **every** $\pi \in S_{qa+1}$, giving prefix-hitting lower bounds $x(S_{\mathrm{pre}}) \ge q - \frac{q(q+1)}{a} \to q$ and $\sum_{B_{\mathrm{pre}}} x_i x_j \ge \frac{q+1}{2(q-1)} - O(1/a) > \frac{1}{2}$ ($\Theta(q^2)$ above the CH threshold $\frac{1}{2(2q+1)(2q-1)}$!). Even on strongly irregular $x \ne p$ graphs (`F3[F3,1..]`, $10\times$ $x$-ratio), 1,000 Plackett–Luce races + local swaps stall at $\ge 86\times$ CH. Furthermore, packing $\lfloor\frac{qa+1}{3q+1}\rfloor$ vertex-disjoint copies of $F_3 \subseteq F_a$ proves **no coloring $c$ at any depth** beats `Eq. 14`'s vertex threshold on $F_a$ ($x(S_{\mathrm{full}}) \ge \frac{q}{3q+1} \gg \frac{1}{2q-1}$), while $(M')^2$ edge-disjoint $F_3$ copies establish $\frac{1}{(3q+1)^2}$ sharpness for `Eq. 14`'s edge threshold $\frac{1}{8q^2 - 2}$. |
| **Krieger Syntactic Cover $\mathcal{K}(F, c)$, Exact Spectral Reduction (`Theorem B1`), & `Proposition 1.1(1)–(4)` (`Theorem B2`)** | **`[PROVED]`** | Proved unconditionally at all depths $k$: $\widetilde{\mathcal{Z}}_{F,c}(z, W) \equiv \det(I_{\mathcal{K}} - z\widetilde{P}_{\mathcal{K}}(W)) \in \mathbb{Q}[z, W]$, achieving **$796\times$ compression** on `V49 §3.1` (`28` vs `22,299` in $G_6$) and **$587\times$ compression** on $F_3$ (`38` vs `22,299`). Proved **NEW Sharpened Ruling-Set Newton Cone** $\frac{m}{2q+1} \le \ell \le \frac{m}{q+1}$ (extending Pillar 4's double-girth cancellation up to $m = 2q+1$), and closed-form all-$q$ zeta $\widetilde{\mathcal{Z}}_{\mathrm{V49§3.1}}(z, W) = 1 - z^{4q+2} W^3 + \frac{1}{4} z^{8q+4} W^5 (W - 1)$. |
| **Candidate Main Theorem 1.2 (Standalone Spectral-Amoeba Pinch Exclusion)** | **`[OBSTRUCTED]`** | Along $W \in (0, \infty)$, the relative Perron-to-nonreal gap pinches to $0$ as $W \to 0^+, +\infty$ **even on $F_2 = G_0$** ($s = q + 1/2$) due to periodic max/min-slope subshifts, while the base gap at $W = 1$ stays bounded below by $1 - \frac{3\sqrt{3}}{2\pi} \approx 0.1730$ as $s \downarrow 3$. Pillar 1 provides massive exact compression and couples $W=1$ to $W=-1$, but cannot close CH alone without incidence/spin-gap constraints. |
| **All-Length $(q-1)$-Jet Bavard Filling Inequality (`Theorem C1`)** | **`[PROVED]`** | Proved unconditionally across all walk lengths (including $< 2q$) at $k = 2q$: $|\operatorname{wind}_c(\alpha_1\alpha_2) - \operatorname{wind}_c(\alpha_1) - \operatorname{wind}_c(\alpha_2)| \le 1$. Pure 1-splice + 4-way-swap defect LP on $F_3$ ($L \le 10$) gives $D^* = 1/2 > 0$ (certifying $F_3 \not\to G_5$, not crossing $D^* > 1$ for $G_6$). |
| **NEW Breakthrough: Exact $r$-Jet Integral Cocycle Depth-Obstruction Theorem (`Theorem C2`)** | **`[PROVED]`** | **Flagship positive breakthrough.** Proves unconditionally that if $k \le r + q$ (so $r$-prefix rectangles vanish), then $\operatorname{wind}_c$ is an exact integral 1-cocycle $\phi : E(L^r(F)) \to \mathbb{Z}$. Exact rational Farkas certificates on $L^r(F)$ (**zero enumeration of $G_k$!**) rigorously prove: **$F_3(q=3) \not\to G_6, G_7, G_8$** (including a **6-cycle hand-verifiable integer proof of $F_3 \not\to G_6$**!), **$F_4(q=3) \not\to G_6, G_7$**, **$F_5(q=3) \not\to G_6$**, **$F_3(q=4) \not\to G_8, G_9$**, **$F_3(q=5) \not\to G_{10}$** (**6-cycle denominator-1 integer proof!**), **$F_3(q=7) \not\to G_{14}$**, and **$C_{8..13}^{1,2} \not\to G_6/G_7$** — bypassing `V49 §3.4 Eq. (16)` (which is vacuous for $a \le 27$) and resolving $F_3, F_4, F_5 \not\to G_6$ without touching the `22,299`-vertex host! |

---

## 1. Adaptive Priority Causal Shielding, Cole–Vishkin Separation, and Exact Obstruction to Moonshot Theorem 5.2

Fix $q \ge 3$, $p := 2q + 1$, $b_0 := \frac{2}{p}$, and a finite $q$-free digraph $F = (V, E)$ of order $h = |V|$ with positive in- and out-degrees. For any vertex priority permutation $\pi : \{0, \dots, h-1\} \xrightarrow{\sim} V$ with rank function $\operatorname{rk}_\pi(v) := \pi^{-1}(v)$ (smaller rank = higher priority), let $M_\pi(w) \subseteq \mathbb{Z}$ be the greedy LFMIS mark set on a valid $q$-free bi-infinite walk $w \in V^{\mathbb{Z}}$ (`V49 §4.2`): set $M_0(w) = \emptyset$, and for $s = 0, \dots, h-1$,
$$M_{s+1}(w) := M_s(w) \cup \bigl\{t \in \mathbb{Z} : w_t = \pi(s) \text{ and } M_s(w) \cap [t - q, t + q] = \emptyset\bigr\}, \qquad M_\pi(w) := M_h(w).$$
Because $F$ is $q$-free, distinct occurrences of $\pi(s)$ lie at distance $\ge q + 1$, so simultaneous marking at stage $s$ preserves distance $\ge q + 1$. Maximality forces consecutive marks $t_1 < t_2$ in $M_\pi(w)$ to satisfy $q + 1 \le g := t_2 - t_1 \le 2q + 1 = p$. Assigning color $0 \pmod p$ to every mark and interpolating each gap $g$ by $p - g$ steps of $+2$ followed by $2g - p$ steps of $+1$ produces the sliding-block homomorphism $c_\pi : L^{2R}(F) \to C_p^{1,2}$ for any $R \ge (h + 2)q + 1$ (e.g., $R = (h + 3)q$), since membership in $M_s(w)$ depends on radius $sq$, membership in $M_\pi(w)$ on radius $(h-1)q$, and the bracketing marks of $t$ lie within $[t - p, t + p]$ (radius $\le (h-1)q + 2q + 1 \le R$).

For a four-walk configuration $(h_1, h_2; \gamma f_1, \gamma f_2)$ with shared $(q-1)$-edge prefix $\gamma = (v_0 \to v_1 \to \cdots \to v_{q-1})$ placed at times $0, 1, \dots, q-1$, let $w_{ab}$ ($a, b \in \{1, 2\}$) be any valid $q$-free bi-infinite extension of $h_a \gamma f_b$ (agreeing with $h_a$ on $[-2R, 0]$ and with $\gamma f_b$ on $[0, 2R]$). Then $T(h_a, \gamma f_b) = \sum_{t = -R}^{R-1} \tilde{\epsilon}_{M_\pi(w_{ab})}(t, t+1)$ and $\Delta(h_1, h_2; \gamma f_1, \gamma f_2) = T(h_1, \gamma f_1) + T(h_2, \gamma f_2) - T(h_1, \gamma f_2) - T(h_2, \gamma f_1) \in p\mathbb{Z}$.

### 1.1 `[PROVED]` Theorem A1 (Exact Causal Barrier `Theorem 5.1+`, Tight-Ball `Lemma 5.1b`, & `Lemma 5.1`)

**Theorem A1 (`[PROVED]`).** *Under the setup above, for any $q$-free digraph $F$, any $\pi \in S_h$, and any four-walk configuration $(h_1, h_2; \gamma f_1, \gamma f_2)$ sharing $\gamma = (v_0, \dots, v_{q-1})$:*

1. *(Exact Causal Barrier — `Theorem 5.1+`):* *If there exists $r \in \{0, \dots, q-1\}$ such that $r \in \bigcap_{a,b \in \{1,2\}} M_\pi(w_{ab})$, then $M_\pi(w_{a1}) \cap [-R-p, r] = M_\pi(w_{a2}) \cap [-R-p, r]$ for each $a \in \{1, 2\}$ and $M_\pi(w_{1b}) \cap [r, R+p] = M_\pi(w_{2b}) \cap [r, R+p]$ for each $b \in \{1, 2\}$. Consequently $T(h_a, \gamma f_b) = \Phi_{\mathrm{left}}(h_a, \gamma_{[0,r]}) + \Phi_{\mathrm{right}}(\gamma_{[r, q-1]}, f_b)$, and*
   $$\Delta(h_1, h_2; \gamma f_1, \gamma f_2) = 0.$$
2. *(Tight-Ball Shielding — `Lemma 5.1b`):* *If there exists $r \in \{0, \dots, q-1\}$ such that $\operatorname{rk}_\pi(v_r) < \operatorname{rk}_\pi(u)$ for every $u \in \bigl(\bigcup_{a,b} w_{ab}([r-q, r+q])\bigr) \setminus \{v_r\}$ (in particular, if $\operatorname{rk}_\pi(v_r)$ is strictly smaller than the rank of every vertex in $\mathrm{Reach}_{\le q-r}^-(v_0) \cup \mathrm{Reach}_{\le r+1}^+(v_{q-1}) \cup (V(\gamma)\setminus\{v_r\})$), then $r \in \bigcap_{a,b} M_\pi(w_{ab})$ and hence $\Delta = 0$.*
3. *(Blueprint A `Lemma 5.1`):* *If the $\pi$-highest-priority vertex of $U_{\mathrm{loc}} := \bigcup_{a,b} w_{ab}([-q, 2q-1])$ lies in $V(\gamma)$ (in particular whenever $\pi(0) \in V(\gamma)$), then (2) holds and $\Delta = 0$.*
4. *(Zero-Gap Decoupling Criterion):* *Even if $M_\pi(w_{ab}) \cap [0, q-1] = \emptyset$ for all $a, b$, suppose the bracketing marks $t_1(a, b) \le -1$ and $t_2(a, b) \ge q$ satisfy $t_1(a, b) = t_1(a)$, $t_2(a, b) = t_2(b)$, and left/right mark decoupling outside $(t_1(a), t_2(b))$. Since every single gap $[t_1(a), t_2(b)]$ contributes constant step sum $+p$, $T(h_a, \gamma f_b) = \Phi_{\mathrm{left}}(h_a) + p + \Phi_{\mathrm{right}}(f_b)$ and $\Delta = 0$ still holds.*

**Proof.**
**(1)** Fix $a \in \{1, 2\}$ and set $w^{(1)} := w_{a1}$, $w^{(2)} := w_{a2}$, which agree identically on $[-2R, q-1] \supseteq [-2R, r]$. We prove by induction on $s = 0, 1, \dots, h$ that
$$M_s(w^{(1)}) \cap [-2R + sq, r] = M_s(w^{(2)}) \cap [-2R + sq, r].$$
The base case $s = 0$ is immediate ($M_0 = \emptyset$). Assume the equality at stage $s$. Because $r \in M_\pi(w^{(j)})$ for both $j \in \{1, 2\}$ and $M_\pi$ has minimum spacing $\ge q + 1$, we have $M_{s+1}(w^{(j)}) \cap [r - q, r - 1] = \emptyset$ for both $j \in \{1, 2\}$. At site $t = r$, since $w^{(1)}_r = w^{(2)}_r = v_r$ and $r \in M_\pi(w^{(j)})$, site $r$ is inserted at the unique stage $\operatorname{rk}_\pi(v_r)$, so $r \in M_{s+1}(w^{(j)}) \iff s \ge \operatorname{rk}_\pi(v_r)$, independent of $j$. Finally, for any site $t \in [-2R + (s+1)q, r - q - 1]$, its entire $q$-ball satisfies $[t - q, t + q] \subseteq [-2R + sq, r - 1]$, where $M_s(w^{(1)})$ and $M_s(w^{(2)})$ coincide by the induction hypothesis; since $w^{(1)}_t = w^{(2)}_t$, $t \in M_{s+1}(w^{(1)}) \iff t \in M_{s+1}(w^{(2)})$. This completes the induction. At $s = h$, since $R \ge (h+2)q + 1$, we have $-2R + hq \le -R - 2q - 1 = -R - p$, giving $M_\pi(w_{a1}) \cap [-R-p, r] = M_\pi(w_{a2}) \cap [-R-p, r]$. By left-right symmetry on $[r, 2R]$, $M_\pi(w_{1b}) \cap [r, R+p] = M_\pi(w_{2b}) \cap [r, R+p]$.

Now split $T(h_a, \gamma f_b) = \sum_{t=-R}^{r-1} \tilde{\epsilon}(t, t+1) + \sum_{t=r}^{R-1} \tilde{\epsilon}(t, t+1)$. Because $r \in M_\pi(w_{ab})$, for every $t \in [-R, r-1]$ its bracketing marks satisfy $-R - p \le t_1 \le t < t_2 \le r$, so the first sum depends solely on $M_\pi(w_{ab}) \cap [-R-p, r]$, hence solely on $(h_a, \gamma_{[0,r]})$. Dually, for every $t \in [r, R-1]$ its bracketing marks satisfy $r \le t_1 \le t < t_2 \le R + p$, so the second sum depends solely on $(\gamma_{[r,q-1]}, f_b)$. Taking the alternating sum over $(a, b) \in \{1, 2\}^2$ gives $\Delta = 0$.

**(2)** Under the Tight-Ball hypothesis at $r$, let $s_* := \operatorname{rk}_\pi(v_r)$. By $q$-freeness, $v_r$ cannot repeat in $[r-q, r+q]\setminus\{r\}$. Every site in $[r-q, r+q]\setminus\{r\}$ has rank $> s_*$, so $M_{s_*}(w_{ab}) \cap [r-q, r+q] = \emptyset$ for all $a, b$. Hence $r \in M_{s_*+1}(w_{ab}) \subseteq M_\pi(w_{ab})$ for all $a, b$, and (1) gives $\Delta = 0$. (For graph-walk reachability, sites in $[r-q, -1]$ are at backward distance $1, \dots, q-r$ from $v_0$, and sites in $[q, r+q]$ are at forward distance $1, \dots, r+1$ from $v_{q-1}$.)

**(3)** For every $r \in \{0, \dots, q-1\}$, $[r-q, r+q] \subseteq [-q, 2q-1]$, so (3) follows directly from (2).

**(4)** Split $T(h_a, \gamma f_b)$ into $[-R, t_1(a)-1]$, $[t_1(a), t_2(b)-1]$, and $[t_2(b), R-1]$; the middle sum equals $p$ identically, and the outer sums depend only on $a$ and $b$ respectively. $\square$

### 1.2 `[DISPROVED]` / `[PROVED]` Theorem A2 (Cole–Vishkin Separation & Hybrid Compressed Shielding)

**Theorem A2 (`[DISPROVED]` for raw CV; `[PROVED]` for Hybrid Top-$m$-Priority + CV).**
1. *(Failure of static vertex shielding under raw Cole–Vishkin):* In `V49 §4.2`'s compressed-depth Cole–Vishkin thinning, bit-difference relabeling `label[i] ^ label[nxt[i]]` makes every vertex's 6-color class depend on its future neighbor `nxt[i]`. Consequently, no fixed vertex $v \in V(F)$ is unconditionally marked, and $v \in V(\gamma)$ does **not** force $\Delta = 0$. Directly witnessed on $F_3 = C_{10}^{1,2,3}$: out of $40$ random four-walks with $0 \in V(\gamma)$, **`9/40` produced $\Delta \ne 0$** (whereas on the `11/40` quads where raw CV happened to mark $0$ in all four walks, `0/11` had $\Delta \ne 0$).
2. *(Hybrid Top-$m$-Priority + Cole–Vishkin Compressed Shielding — `[PROVED]`):* For any $1 \le m \le h$ and any top-$m$ priority list $(\pi(0), \dots, \pi(m-1))$, define $c_{\pi, m}^{\mathrm{CV}}$ by first executing $m$ greedy distance-$q$ marking stages for $\pi(0), \dots, \pi(m-1)$ (radius $mq$), setting $U := \{t \in \mathbb{Z} : \text{dist}(t, M_{\mathrm{pre}}) > q\}$, and running Cole–Vishkin local thinning (`V49 §4.2`) strictly on $U$ (inserting midpoints on gaps $\ge 2R$ among $M_{\mathrm{pre}} \cup \text{retained}$ only when the midpoint lies in $U$).
   - **Validity & compressed depth:** Every stage $R \le q + 1$ preserves spacing $\ge R$ and inserts midpoints whenever a gap $\ge 2R$ arises (at $R = q + 1$, a gap $g \ge 2q + 2$ from a pre-mark has midpoint at distance $\ge q + 1$ from both endpoints, so the midpoint automatically lies in $U$!). Total locality radius is $O(q(m + \log^* h))$.
   - **Exact top-$m$ causal shielding:** If $v_r \in \{\pi(0), \dots, \pi(m-1)\}$ satisfies the Tight-Ball condition at $r \in \{0, \dots, q-1\}$, then $r \in \bigcap_{a,b} M_{\mathrm{pre}}(w_{ab})$, blocking $[r-q, r+q]\setminus\{r\}$ from $U$. Any $t_- \in U \cap (-\infty, r)$ and $t_+ \in U \cap (r, +\infty)$ satisfy $t_+ - t_- \ge 2q + 2 > q + 1 = R_{\max}$, so **no Cole–Vishkin edge `(i, nxt[i])` at any scale $R \le q+1$ can ever cross $r$**. Thus left and right markings decouple completely across $r$, forcing $\Delta(h_1, h_2; \gamma f_1, \gamma f_2) = 0$ identically! Verified **`0/40`** nonzero $\Delta$ on $F_3$ with $m = 1$. $\square$

### 1.3 `[PROVED]` Closed-Form Exponential-Race Shielding Probabilities & Kill-Test 1 Results

Under an independent exponential-race (Plackett–Luce) priority distribution $\tau_v \sim \mathrm{Exp}(\lambda_v)$ ($\lambda_v > 0$, sorting vertices by increasing $\tau_v$), the memoryless race identity $\mathbb{P}(\arg\min_{u \in S} \tau_u \in A) = \lambda(A)/\lambda(S)$ gives the **exact** shielding probability for any $(q-1)$-prefix $\gamma = (v_0, \dots, v_{q-1})$:
$$\mathbb{P}_{\mathrm{Exp}(\lambda)}\bigl(\gamma \text{ shielded by Lemma 5.1}\bigr) = \frac{\lambda(V(\gamma))}{\lambda\bigl(V(\gamma) \cup \mathrm{Reach}_{\le q}^-(v_0) \cup \mathrm{Reach}_{\le q}^+(v_{q-1})\bigr)},$$
$$\mathbb{P}_{\mathrm{Exp}(\lambda)}\bigl(\gamma \text{ shielded by Tight-Ball 5.1b}\bigr) \le \sum_{r=0}^{q-1} \frac{\lambda(v_r)}{\lambda\bigl(V(\gamma) \cup \mathrm{Reach}_{\le q-r}^-(v_0) \cup \mathrm{Reach}_{\le r+1}^+(v_{q-1})\bigr)}.$$
When $\operatorname{diam}(F) \le q$ (as on every step-circle $F_a = C_{qa+1}^{1,\dots,a}$ and dense extremal candidates), $V(\gamma) \cup \mathrm{Reach}_{\le q}^-(v_0) \cup \mathrm{Reach}_{\le q}^+(v_{q-1}) = V(F)$, so for $\lambda = x$ ($\lambda(V) = s$), the Lemma 5.1 shielding probability collapses to $\frac{x(V(\gamma))}{s} \le \frac{q \max_v x_v}{s} = O(q/a) \to 0$ on $F_a$!

#### Kill-Test 1 Experimental Table (`Eq. 14` CH Thresholds: $q=3$: Edge $\frac{1}{70} \approx 0.01429$, Vert $\frac{1}{5} = 0.2000$; $q=4$: Edge $\frac{1}{126} \approx 0.00794$, Vert $\frac{1}{7} \approx 0.1429$)

For each graph $F$ with exact equilibrium $Ax = A^\top p = \mathbf{1}$ ($x, p > 0$, $s = \sum x_i < \frac{2q+1}{2}$), we computed minimum weighted prefix-hitting edge mass $e_z := \sum_{(i,j)\in B} z_i z_j$ and vertex mass $v_z := z(S)$ ($z \in \{x, p\}$) across `dec-x` (L5.1 & TB), `dec-p`, `dec-(x+p)`, 1,000 Plackett–Luce races ($\lambda \in \{x, x^2, x+p, \mathbf{1}\}$), 2-opt local swap optimization, and **actual realized** $\Delta_{c_\pi} \ne 0$ rectangles:

| Graph $F$ ($h, s, x \text{ vs } p$) | Method | Best $\min(e_x, e_p)$ | Ratio vs. CH Edge | Best $\min(v_x, v_p)$ | Ratio vs. CH Vert | Actual Realized $\Delta \ne 0$ (MILP LB) |
|---|---|---:|---:|---:|---:|---|
| $F_3(q=3) = C_{10}^{1..3}$ ($10, \frac{10}{3}, x=p$) | MILP | `1.6667` | **`116.7×`** | `1.6667` | **`8.3×`** | `ex ≥ 0.778 (54.4×)`, `vx ≥ 1.000 (5.0×)` *(analytic all-$\pi$ LP LB: `0.833 = 58.3×`)* |
| $F_4(q=3) = C_{13}^{1..4}$ ($13, \frac{13}{4}, x=p$) | MILP | `1.6875` | **`118.1×`** | `2.0000` | **`10.0×`** | `ex ≥ 1.188 (83.1×)`, `vx ≥ 1.500 (7.5×)` *(analytic all-$\pi$ LP LB: `1.000 = 70.0×`)* |
| $F_5(q=3) = C_{16}^{1..5}$ ($16, \frac{16}{5}, x=p$) | MILP | `1.7600` | **`123.2×`** | `2.0000` | **`10.0×`** | *(analytic all-$\pi$ LP LB: `1.040 = 72.8×`, `vx ≥ 1.000 = 5.0×`)* |
| $F_3[C_4, 1..](q=3)$ ($13, \frac{33}{10}, x \ne p, 4\times$ ratio) | MILP | `1.5400` | **`107.8×`** | `1.6000` | **`8.0×`** | `ex ≥ 0.940 (65.8×)`, `vx ≥ 1.300 (6.5×)` (`55/130` unsh realized) |
| $F_3[F_3, 1..](q=3)$ ($19, \frac{79}{24}, x \ne p, 10\times$ ratio) | LP-LB | `1.2292` | **`86.0×`** | `0.9583` | **`4.8×`** | *(LP lower bound on TB-unshielded hitting sets)* |
| $F_3(q=4) = C_{13}^{1..3}$ ($13, \frac{13}{3}, x=p$) | MILP | `1.6667` | **`210.0×`** | `2.0000` | **`14.0×`** | *(analytic all-$\pi$ LP LB: `0.833 = 105.0×`, `vx ≥ 0.833 = 5.8×`)* |
| $F_4(q=4) = C_{17}^{1..4}$ ($17, \frac{17}{4}, x=p$) | LP-LB | `1.2500` | **`157.5×`** | `1.0000` | **`7.0×`** | *(analytic all-$\pi$ LP LB: `0.958 = 120.8×`, `vx ≥ 0.875 = 6.1×`)* |
| $F_3[C_5, 1..](q=4)$ ($17, \frac{56}{13}, x \ne p, 5\times$ ratio) | LP-LB | `1.1795` | **`148.6×`** | `0.9808` | **`6.9×`** | *(LP lower bound on TB-unshielded hitting sets)* |

### 1.4 `[PROVED]` / `[OBSTRUCTED]` Theorem A3 (Complete All-$q$ Obstruction to Moonshot Theorem 5.2 & Exact Sharpness of `Eq. 14`)

Why did **every** permutation strategy (including 1,000 exponential races and $10\times$ irregular $x$-ratios) overshoot `Eq. 14` by $50\times$–$210\times$? Because on dense small-diameter $q$-free graphs, top-priority vertex $\pi(0)$ shields only $(q-1)$-walks passing *through* $\pi(0)$, while simultaneously acting as an unconditional LFMIS blocker in $[r-q, r+q]$ across the entire complement $F \setminus \{\pi(0)\}$, actively *creating* 1-gap vs. 2-gap transitions ($\Delta = +p$) on a $\Theta(1)$ fraction of all $(q-1)$-prefixes!

**Theorem A3 (All-$q$ Obstruction to Moonshot `Theorem 5.2` & `Eq. 14` Packing Sharpness — `[PROVED]`).** *Let $q \ge 3$, $a \ge 3$, and $F_a = C_{qa+1}^{1,\dots,a}$ (with $x_v = p_v = 1/a$, $s = q + 1/a \downarrow q$). Then:*

1. *(Universal All-$\pi$ Local-Shielding Obstruction — `Lemma 5.1` & `Tight-Ball 5.1b`):* *For **every** $\pi \in S_{qa+1}$, every non-wrapping $(q-1)$-edge walk $\gamma = (v_0, \dots, v_{q-1})$ in the unwrapped linear interval $F_a \setminus \{\pi(0)\} \cong \{1, \dots, qa\}$ ($1 \le v_0 < \dots < v_{q-1} \le qa$) is unshielded under BOTH `Lemma 5.1` and `Tight-Ball Lemma 5.1b`. Consequently, every vertex hitting set $S$ and edge hitting set $B$ of unshielded $(q-1)$-prefixes satisfies:*
   $$x(S) \ge q - \frac{q(q-1)}{a} \xrightarrow{a\to\infty} q \gg \frac{1}{2q-1}, \qquad \sum_{(i,j)\in B} x_i x_j \ge \frac{q+1}{2(q-1)} - \frac{1}{2a} \xrightarrow{a\to\infty} \frac{q+1}{2(q-1)} \gg \frac{1}{2(2q+1)(2q-1)}.$$
2. *(Universal All-$\pi$ **Actual Realized** $\Delta_{c_\pi} = +(2q+1)$ Obstruction):* *Assume $a \ge q + 2$ and $\pi \in S_{qa+1}$ is **arbitrary** (WLOG $\pi(0) = 0$). Then **every** non-wrapping $(q-1)$-edge walk $\gamma = (v_0, \dots, v_{q-1})$ in the interior interval $q + 1 \le v_0 < \dots < v_{q-1} \le qa - q$ admits an explicit four-walk configuration $(h_1, h_2; \gamma f_1, \gamma f_2)$ with exact winding defect*
   $$\Delta_{c_\pi}(h_1, h_2; \gamma f_1, \gamma f_2) = +(2q + 1) \ne 0.$$
   *Therefore, for **every** $\pi \in S_{qa+1}$, every prefix-hitting vertex set $S_{\mathrm{pre}}(c_\pi)$ and prefix-hitting edge set $B_{\mathrm{pre}}(c_\pi)$ of **actual** nonzero $(q-1)$-prefix rectangles of $c_\pi$ satisfies:*
   $$x\bigl(S_{\mathrm{pre}}(c_\pi)\bigr) \ge q - \frac{q(q+1)}{a} \xrightarrow{a\to\infty} q, \qquad \sum_{(i,j)\in B_{\mathrm{pre}}(c_\pi)} x_i x_j \ge \frac{q+1}{2(q-1)} - \frac{5q-1}{2(q-1)a} \xrightarrow{a\to\infty} \frac{q+1}{2(q-1)} > \frac{1}{2},$$
   *exceeding the `Eq. 14` CH edge threshold $\frac{1}{2(2q+1)(2q-1)}$ by a $\Theta(q^2)$ factor ($\ge 70\times$ at $q = 3$, $\ge 105\times$ at $q = 4$)!*
3. *(All-Coloring Full-4-Walk Packing Obstruction & Sharpness):* *For **every** coloring $c : L^k(F_a) \to C_{2q+1}^{1,2}$ at **every** depth $k \ge 0$ (not just $c_\pi$), and **every** full-4-walk vertex hitting set $S_{\mathrm{full}}$ and edge hitting set $B_{\mathrm{full}}$ (allowed to hit anywhere in the 4 walks, so $\beta(F_a \setminus S_{\mathrm{full}}) \le b_0$ and $\beta(F_a \setminus B_{\mathrm{full}}) \le b_0$ by `V49 §2`):*
   - *(Vertex obstruction — factor $\sim \frac{2}{3}q$ above CH):* $F_a$ contains $M := \lfloor \frac{qa+1}{3q+1} \rfloor$ pairwise vertex-disjoint subgraphs isomorphic to $F_3 = C_{3q+1}^{1,2,3}$ ($\beta(F_3) = \frac{3}{3q+1} > \frac{2}{2q+1}$), forcing
     $$x(S_{\mathrm{full}}) \ge \frac{1}{a}\left\lfloor \frac{qa+1}{3q+1} \right\rfloor \xrightarrow{a\to\infty} \frac{q}{3q+1} \gg \frac{1}{2q-1}.$$
   - *(Edge sharpness — matching `Eq. 14`'s $\Theta(1/q^2)$ scale):* For every $M' \le \lfloor \frac{a-4}{3q+1} \rfloor$ with $\gcd(M', 6(3q-2)(3q-1)(3q)) = 1$ (e.g., any prime $M' > 3q$), $F_a$ contains the complete blowup $F_3[\overline{K}_{M'}]$, which decomposes via $u_j^{(c,d)} = (c + jd) \bmod M'$ into $(M')^2$ pairwise **edge-disjoint** copies of $F_3$, forcing
     $$\sum_{(i,j)\in B_{\mathrm{full}}} x_i x_j \ge \frac{(M')^2}{a^2} \xrightarrow{a\to\infty} \frac{1}{(3q+1)^2} \qquad \text{(vs. Eq. (14) CH threshold } \frac{1}{8q^2 - 2}\text{)}.$$

**Proof.**
**(1)** By vertex-transitivity, assume $\pi(0) = 0$. Let $1 \le v_0 < \dots < v_{q-1} \le qa$ be any non-wrapping $(q-1)$-walk in $F_a \setminus \{0\}$, and fix any $r \in \{0, \dots, q-1\}$. If $v_0 \le (q-r)a$, then $0$ reaches $v_0$ in $\le q-r$ steps, so $0 \in \mathrm{Reach}_{\le q-r}^-(v_0)$. If $v_0 > (q-r)a$, then $v_{q-1} > (q-r)a$, so $(qa + 1) - v_{q-1} < ra + 1 \le (r+1)a$, meaning $v_{q-1}$ reaches $0$ in $\le r+1$ steps and $0 \in \mathrm{Reach}_{\le r+1}^+(v_{q-1})$. Thus every non-wrapping $(q-1)$-walk in $\{1, \dots, qa\}$ is unshielded under Tight-Ball `5.1b` (and a fortiori `Lemma 5.1`).
If $S$ hits all such walks, then $H := \{1, \dots, qa\} \setminus S$ contains no $(q-1)$-edge walk, so $H$ is a DAG of height $\le q - 1$, hence a union of $\le q - 1$ independent sets. Since any two non-adjacent vertices in $F_a$ are at cyclic distance $\ge a + 1$, $\alpha(F_a) \le \lfloor \frac{qa+1}{a+1} \rfloor \le q$, giving $|V(H)| \le q(q-1)$ and $x(S) = |S|/a \ge (qa - q(q-1))/a = q - q(q-1)/a$.
For edges, the exact number of non-wrapping $(q-1)$-walks in $\{1, \dots, qa\}$ is $N_{\mathrm{nw}} = \sum_{s_1, \dots, s_{q-1} \in \{1..a\}} (qa - \sum s_j) = a^{q-1}(qa - (q-1)\frac{a+1}{2}) = \frac{(q+1)a - (q-1)}{2} a^{q-1}$. Each edge of $F_a \setminus \{0\}$ lies in at most $(q-1)a^{q-2}$ such walks, so $|B| \ge N_{\mathrm{nw}} / ((q-1)a^{q-2})$ and $\sum_B x_i x_j = |B|/a^2 \ge \frac{(q+1)a - (q-1)}{2(q-1)a}$.

**(2)** Fix $\gamma = (v_0, \dots, v_{q-1})$ with $q + 1 \le v_0 < \dots < v_{q-1} \le qa - q$. Set $d_1 := \lceil v_0 / a \rceil \in \{1, \dots, q\}$ and $d_2 := \lceil (qa + 1 - v_{q-1}) / a \rceil \in \{1, \dots, q\}$. Write $v_0 = ka + r_0$ ($0 \le k \le q-1, 1 \le r_0 \le a$), so $d_1 = k + 1$. Since $v_{q-1} \ge v_0 + q - 1$, $qa + 1 - v_{q-1} \le (q-k)a - (r_0 + q - 2) < (q-k)a$, giving $d_2 \le q - k$ and hence $d_1 + d_2 \le q + 1$. Now set $d_1' := q + 2 - d_2 \in [d_1+1, q+1]$ and $d_2' := q + 2 - d_1 \in [d_2+1, q+1]$. Because $d_1 < d_1' \le q + 1 \le v_0 \le d_1 a < d_1' a$, both $d_1$-step and $d_1'$-step non-wrapping walks from $0$ to $v_0$ avoiding $0$ internally exist; symmetrically, both $d_2$-step and $d_2'$-step non-wrapping walks from $v_{q-1}$ to $0$ avoiding $0$ internally exist. Extend left of $0$ and right of $0$ by repeating a $(q+1)$-cycle through $0$ to build $h_1, h_2, f_1, f_2$ placing $\pi(0) = 0$ at $-d_1$ (in $h_1$), $-d_1'$ (in $h_2$), $q - 1 + d_2$ (in $f_1$), and $q - 1 + d_2'$ (in $f_2$).
- In $(h_1, f_1)$: $0$ is unconditionally marked at $-d_1$ and $q-1+d_2$; gap $g_{11} = q-1+d_1+d_2 \in [q+1, 2q]$ $\implies$ 0 interior marks, **1 turn**.
- In $(h_1, f_2)$: gap $g_{12} = q-1+d_1+(q+2-d_1) = 2q+1$ $\implies$ every interior site is within $q$ of an endpoint, 0 interior marks, **1 turn**.
- In $(h_2, f_1)$: gap $g_{21} = q-1+(q+2-d_2)+d_2 = 2q+1$ $\implies$ 0 interior marks, **1 turn**.
- In $(h_2, f_2)$: gap $g_{22} = 3q+3-(d_1+d_2) \ge 2q+2$. The unblocked interval strictly between $-d_1' + q$ and $q - 1 + d_2' - q$ is $[d_2 - 1, q - d_1] \subseteq [0, q-1]$, of size $q + 2 - (d_1 + d_2) \in [1, q]$. Since its size is $\le q$ and $g_{22} \ge 2q+2$, **exactly one** site $r \in [d_2 - 1, q - d_1]$ (the $\pi$-highest vertex there) is marked in $(h_2, f_2)$, splitting $[-d_1', q-1+d_2']$ into two valid gaps $\implies$ **2 turns**.

Applying `Theorem 5.1+` at the unconditional $\pi(0)$-barriers $-d_1, -d_1', q-1+d_2, q-1+d_2'$ cancels all steps outside those brackets in the alternating sum, yielding $\Delta_{c_\pi}(h_1, h_2; \gamma f_1, \gamma f_2) = (1 + 2 - 1 - 1)p = +(2q+1)$ for **every** $\pi \in S_{qa+1}$! Counting non-wrapping $(q-1)$-walks inside $[q+1, qa-q]$ (length $qa - 2q$) gives $x(S_{\mathrm{pre}}) \ge q - \frac{q(q+1)}{a}$ and $\sum_{B_{\mathrm{pre}}} x_i x_j \ge \frac{q+1}{2(q-1)} - \frac{5q-1}{2(q-1)a}$.

**(3)** Set $B := 3q + 1$ and $b_j := \lfloor \frac{j(qa+1)}{B} \rfloor$ for $j \in \{0, \dots, 3q\}$. For each $c \in \{0, \dots, M-1\}$ ($M = \lfloor \frac{qa+1}{B} \rfloor$), the sets $C_c := \{b_j + c \pmod{qa+1} : 0 \le j \le 3q\}$ are pairwise vertex-disjoint (as $b_{j+1} - b_j \ge M$), and for every $j$ and $s \in \{1, 2, 3\}$, $(b_{j+s} - b_j) \bmod (qa+1) \le \lceil \frac{3(qa+1)}{3q+1} \rceil = \lceil a - \frac{a-3}{3q+1} \rceil \le a$, so each $C_c$ contains a subgraph isomorphic to $F_3$. Any $S_{\mathrm{full}}$ with $\beta(F_a \setminus S_{\mathrm{full}}) \le \frac{2}{2q+1} < \frac{3}{3q+1} = \beta(F_3)$ must intersect every $C_c$, forcing $|S_{\mathrm{full}}| \ge M$.
For edges, take disjoint blocks $V_j := \{b_j, \dots, b_j + M' - 1\}$ of size $M' \le \lfloor \frac{a-4}{3q+1} \rfloor$. The worst-case cyclic step from $V_j$ to $V_{j+3}$ is $b_{j+3} - b_j + M' - 1 \le (a - \lceil\frac{a-3}{3q+1}\rceil + 1) + (\lceil\frac{a-3}{3q+1}\rceil - 1) - 1 = a - 1 \le a$, so $F_a[\bigcup_j V_j] \supseteq F_3[\overline{K}_{M'}]$. Defining $(M')^2$ copies $H_{c,d}$ ($c, d \in \mathbb{Z}_{M'}$) with vertex $b_j + ((c + jd) \bmod M')$ in $V_j$, any shared arc from $V_j$ to $V_{(j+s)\bmod B}$ ($s \in \{1, 2, 3\}$) forces either $s(d_1 - d_2) \equiv 0 \pmod{M'}$ (no wrap) or $(B - s)(d_1 - d_2) \equiv 0 \pmod{M'}$ (wrap across $0$, where $B - s \in \{3q-2, 3q-1, 3q\}$). Since $\gcd(M', 6(3q-2)(3q-1)(3q)) = 1$, $d_1 \equiv d_2$ and $c_1 \equiv c_2 \pmod{M'}$. Hence all $(M')^2$ copies of $F_3$ are pairwise edge-disjoint, forcing $|B_{\mathrm{full}}| \ge (M')^2$. By the prime number theorem, choosing the largest prime $M' \le \lfloor \frac{a-4}{3q+1} \rfloor$ gives $(M')^2 / a^2 \to \frac{1}{(3q+1)^2}$. $\square$

> **Strategic Verdict on Moonshot §3.2 (`[OBSTRUCTED]`):** `Lemma 5.1`, `Theorem 5.1+`, and Hybrid Top-$m$-Priority + Cole–Vishkin are clean, unconditional causal-decoupling theorems, **but `Moonshot Theorem 5.2` cannot solve Open Problem B.1(3)**. Any proof attacking Open Problem B.1(3) via the **vertex** bound must genuinely separate $s < q$ from $s = q + 1/a$ (since no coloring at any depth beats $\frac{1}{2q-1}$ on $F_a$), and any proof via the **edge** bound must exploit global non-prefix deletion (not greedy $c_\pi$ prefix hitting sets, which suffer a $\Theta(q^2)$ LFMIS blocking blowup).

---

## 2. Pillar 1: Krieger Syntactic Cover $\mathcal{K}(F, c)$, Exact Spectral Reduction, `Proposition 1.1(1)–(4)`, and Bivariate Winding-Zeta Curves

Let $F$ be a strongly connected $q$-free digraph of order $h$, $P \in \mathbb{Q}_{\ge 0}^{h \times h}$ a positive row-stochastic Markov kernel supported on $E(F)$ (e.g. $P = A\operatorname{diag}(x)$ when $Ax = \mathbf{1}$), and $c : L^k(F) \to C_p^{1,2}$ ($p = 2q+1$) any depth-$k$ window coloring with integer step cocycle $\tilde{\epsilon}(W, W') \in \{1, 2\}$ ($\tilde{\epsilon} \equiv c(W') - c(W) \pmod p$). Define the twisted shift transfer operator on $V(L^k(F))$ by $\widehat{P}(u)_{W, W'} := \mathbf{1}_{W \to W'} u^{\tilde{\epsilon}(W, W')} P_{v_k, v_{k+1}}$ and $\mathcal{Z}_{F,c}(z, u) := \det(I_{L^k(F)} - z\widehat{P}(u))$.

### 2.1 `[PROVED]` Theorem B1 (Exact Krieger Spectral Reduction & Coboundary Minimization)

Recall Krieger's past-equivalence relation on $\operatorname{Hist}_k(v)$:
$$h \sim_{\mathcal{K}} h' \quad\Longleftrightarrow\quad \forall f, f' \in \operatorname{Fut}_k(v),\ \Delta_v(h, h'; f, f') = 0 \quad\Longleftrightarrow\quad f \mapsto T_v(h, f) - T_v(h', f) \text{ is constant on } \operatorname{Fut}_k(v).$$
Let $\mathcal{D}_v := \operatorname{Hist}_k(v) / {\sim_{\mathcal{K}}}$ and $V(\mathcal{K}(F, c)) := \bigsqcup_{v \in V(F)} \mathcal{D}_v$.

**Theorem B1 (Exact Krieger Spectral Reduction — `[PROVED]`).** *For every depth $k \ge 0$ and every coloring $c : L^k(F) \to C_p^{1,2}$:*
1. *(Exact Coboundary Reduction):* *Choosing one representative $h_0 \in \alpha$ for each class $\alpha \in \mathcal{D}_v$ and setting $\phi(h) := T_v(h, f_v) - T_v(h_0, f_v) \in \mathbb{Z}$ (independent of $f_v \in \operatorname{Fut}_k(v)$), every edge $e = (v \to w) \in E(F)$ induces a well-defined deterministic map $\sigma_e : \mathcal{D}_v \to \mathcal{D}_w$ and an exact integer step $\bar{\epsilon}(\alpha, e) \in \mathbb{Z}$ satisfying*
   $$\tilde{\epsilon}(h, e) + \phi(h_e) - \phi(h) = \bar{\epsilon}([h], e) \equiv c_0(w, \sigma_e([h])) - c_0(v, [h]) \pmod p \qquad (\forall h \in \alpha),$$
   *where $c_0(v, \alpha) := c(h_0) \in \{0, \dots, p-1\}$. Setting $k_{\mathcal{K}}(\alpha, e) := \frac{\bar{\epsilon}(\alpha, e) + c_0(v, \alpha) - c_0(w, \sigma_e(\alpha))}{p} \in \mathbb{Z}$ defines the reduced $W$-matrix $\bigl(\widetilde{P}_{\mathcal{K}}(W)\bigr)_{(v,\alpha),(w,\beta)} := \mathbf{1}[\beta = \sigma_e(\alpha)] W^{k_{\mathcal{K}}(\alpha, e)} P_{v, w}$.*
2. *(Unique Periodic-Point Bijection & Fredholm Identity):* *For every closed walk $\gamma$ of length $m \ge 1$ in $F$, the composite fiber map $\sigma_\gamma : \mathcal{D}_{v_0} \to \mathcal{D}_{v_0}$ has constant power $\sigma_\gamma^{\lceil k/m \rceil}$, hence a **unique** fixed point in $\mathcal{D}_{v_0}$. Consequently, closed walks of length $m \ge 1$ in $L^k(F)$, $\mathcal{K}(F, c)$, and its bi-infinite recurrent core $\mathcal{K}_{\mathrm{rec}}(F, c)$ stand in exact weight-preserving bijection with closed walks in $F$, proving unconditionally:*
   $$\widetilde{\mathcal{Z}}_{F,c}(z, W) \;\equiv\; \det\bigl(I_{L^k(F)} - z\widetilde{P}(W)\bigr) \;\equiv\; \det\bigl(I_{\mathcal{K}(F,c)} - z\widetilde{P}_{\mathcal{K}}(W)\bigr) \;\equiv\; \det\bigl(I_{\mathcal{K}_{\mathrm{rec}}(F,c)} - z\widetilde{P}_{\mathcal{K}_{\mathrm{rec}}}(W)\bigr).$$

**Proof.** **(1)** For any $f \in \operatorname{Fut}_k(w)$, letting $f' := (ef)_{[0..k]} \in \operatorname{Fut}_k(v)$, counting $k + 1$ window shifts along $h e f$ in two ways gives $\tilde{\epsilon}(h, e) + T_w(h_e, f) = T_v(h, f') + \tilde{\epsilon}(f', f)$. Subtracting the same identity for $h_0 \in [h]$ cancels $\tilde{\epsilon}(f', f)$ and yields $\tilde{\epsilon}(h, e) - \tilde{\epsilon}(h_0, e) + [T_w(h_e, f) - T_w((h_0)_e, f)] = \phi(h)$. Hence $h_e \sim_{\mathcal{K}} (h_0)_e$ (so $\sigma_e$ is well-defined), and letting $w_0$ be the representative of $\sigma_e([h])$, $T_w(h_e, f) - T_w((h_0)_e, f) = \phi(h_e) - \phi((h_0)_e)$, giving $\tilde{\epsilon}(h, e) + \phi(h_e) - \phi(h) = \tilde{\epsilon}(h_0, e) + \phi((h_0)_e) =: \bar{\epsilon}([h], e)$. Modulo $p$, $\tilde{\epsilon}(h_0, e) \equiv c((h_0)_e) - c(h_0)$ and $\phi((h_0)_e) \equiv c(w_0) - c((h_0)_e)$, so $\bar{\epsilon}([h], e) \equiv c(w_0) - c(h_0) \pmod p$ and $k_{\mathcal{K}}(\alpha, e) \in \mathbb{Z}$.
**(2)** Along $\gamma^\infty$, shifting $k$ edges flushes out any initial $k$-history, so $\sigma_\gamma^{\lceil k/m \rceil}$ is constant on $\operatorname{Hist}_k(v_0)$ and therefore on its quotient $\mathcal{D}_{v_0}$. Any map with a constant power $\sigma_\gamma^N \equiv \alpha_*$ has unique fixed point $\alpha_*$ (since $\sigma_\gamma(\alpha) = \alpha \implies \alpha = \sigma_\gamma^N(\alpha) = \alpha_*$). Around the unique closed lift of $\gamma$, both $\phi(h_e) - \phi(h)$ and $c_0(w, \sigma_e(\alpha)) - c_0(v, \alpha)$ telescope to $0$, leaving exact weight $W^{\operatorname{wind}_c(\gamma)} w_P(\gamma)$. Thus $\operatorname{tr}(\widetilde{P}(W)^m) = \operatorname{tr}(\widetilde{P}_{\mathcal{K}}(W)^m) = \operatorname{tr}(\widetilde{P}_{\mathcal{K}_{\mathrm{rec}}}(W)^m)$ for all $m \ge 1$, and Newton's trace-to-determinant identities yield the exact Fredholm equality. $\square$

### 2.2 `[PROVED]` Theorem B2 (Proposition 1.1(1)–(4) & NEW Sharpened Ruling-Set Newton Cone)

**Theorem B2 (`[PROVED]`).** *For any strongly connected $q$-free digraph $F$, positive stochastic $P$ on $F$, and coloring $c : L^k(F) \to C_p^{1,2}$ ($p = 2q+1$):*
1. *(Gauge Periodicity & Nonnegative $W$-Polynomiality):* *With $D_c(u) := \operatorname{diag}(u^{c(W)})_{W \in V(L^k(F))}$ ($c(W) \in \{0, \dots, p-1\}$),*
   $$\widetilde{P}(W) := D_c(u) \widehat{P}(u) D_c(u)^{-1}, \qquad \widetilde{P}(W)_{W, W'} = \mathbf{1}_{W \to W'} W^{\mathbf{1}[c(W) + \tilde{\epsilon}(W, W') \ge p]} P_{v_k, v_{k+1}} \qquad (W = u^p).$$
   *Hence $\mathcal{Z}_{F,c}(z, u) = \widetilde{\mathcal{Z}}_{F,c}(z, W) = \det(I - z\widetilde{P}(W)) \in \mathbb{Q}[z, W]$ is a polynomial in $(z, W)$ with nonnegative integer exponents.*
2. *(Exact Base Collapse at $W = 1$):* *$\operatorname{tr}(\widetilde{P}(1)^m) = \operatorname{tr}(P^m)$ for all $m \ge 1$, so $\widetilde{\mathcal{Z}}_{F,c}(z, 1) \equiv \det(I_F - zP)$ (all terms of $z$-degree $> h$ cancel identically at $W = 1$).*
3. *(Exact Newton-Polygon Cone & NEW Sharpened Ruling-Set Cone):* *In $\widetilde{\mathcal{Z}}_{F,c}(z, W) = 1 + \sum_{m, \ell} c_{m,\ell} z^m W^\ell$, every nonzero term with $m > 0$ satisfies*
   $$m \ge q + 1 \qquad\text{and}\qquad \frac{m}{2q+1} \le \ell \le \frac{2m}{2q+1}.$$
   ***NEW Sharpening:*** *If $c$ is ANY $(q+1, 2q+1)$-ruling-set coloring (including greedy $c_\pi$, Cole–Vishkin `V49 §4.2`, Hybrid $c_{\pi,m}^{\mathrm{CV}}$, and the cyclic-wrap coloring $c_a$ below), then every closed walk $\gamma$ has at most $\lfloor |\gamma|/(q+1) \rfloor$ marks (one turn per gap), so every nonzero term with $m > 0$ obeys the **strictly sharper Newton cone***
   $$m \ge q + 1 \qquad\text{and}\qquad \frac{m}{2q+1} \le \ell \le \frac{m}{q+1}.$$
   *(Corollary for Pillar 4: under any ruling-set coloring, $\operatorname{wind}_c(\gamma) = 1$ holds for ALL closed walks of length $q+1 \le m \le 2q + 1$, extending Pillar 4's double-girth trace cancellation $\operatorname{tr}(P^m) + \operatorname{tr}(\widehat{P}_\flat^m) = 0$ from $2q$ to **$2q + 1$**!)*
4. *(Exact Vertex-Block Winding-Minor Law):* *The $k$-th power $\widetilde{P}(W)^k$ is supported on pairs $(h, f)$ with $\mathrm{end}(h) = \mathrm{start}(f) = v$, with block $\widetilde{M}_v(W)_{h, f} = W^{K_v(h, f)} w_P(f)$ where $K_v(h, f) = \frac{T_v(h, f) + c(h) - c(f)}{p} \in \mathbb{Z}_{\ge 0}$ counts $0$-wraps along $hf$. Every $2 \times 2$ minor satisfies*
   $$\det \begin{pmatrix} \widetilde{M}_v(W)_{h,f} & \widetilde{M}_v(W)_{h,f'} \\ \widetilde{M}_v(W)_{h',f} & \widetilde{M}_v(W)_{h',f'} \end{pmatrix} = w_P(f) w_P(f') W^{K_v(h, f') + K_v(h', f)} \Bigl(W^{\Delta_v(h, h'; f, f') / p} - 1\Bigr).$$
   *Hence $\operatorname{rank}_{\mathbb{Q}(W)}(\widetilde{M}_v(W)) \le |\mathcal{D}_v|$, and $\widetilde{\mathcal{Z}}_{F,c}(z, W) = \det(I_F - zP) + (W - 1)\mathcal{M}_{F,c}(z, W)$.*

**Proof.** **(1)** For $c(W) \in \{0, \dots, p-1\}$ and $\tilde{\epsilon} \in \{1, 2\}$, $c(W) + \tilde{\epsilon} = c(W') + p \cdot \mathbf{1}[c(W) + \tilde{\epsilon} \ge p]$, giving $(D_c(u)\widehat{P}(u)D_c(u)^{-1})_{W,W'} = u^{c(W)+\tilde{\epsilon}-c(W')} P = W^{\mathbf{1}[c(W)+\tilde{\epsilon}\ge p]} P$. **(2)** Closed $m$-walks in $L^k(F)$ biject with closed $m$-walks in $F$ via periodic wrapping. **(3)** Expand $\det(I - z\widetilde{P}(W)) = \exp(-\sum_{m \ge 1} \frac{z^m}{m}\operatorname{tr}(\widetilde{P}(W)^m))$. Every closed walk $\gamma$ in $\operatorname{tr}(\widetilde{P}(W)^m)$ satisfies $m \ge q+1$ (by $q$-freeness) and $\frac{m}{p} \le \operatorname{wind}_c(\gamma) \le \frac{2m}{p}$ (or $\le \frac{m}{q+1}$ for any $(q+1, 2q+1)$-ruling-set coloring, where each period of length $m$ splits into $r$ gaps of lengths $g_j \in [q+1, p]$, forcing $r(q+1) \le m \le rp$). Since the cones $\{(m, \ell) : \alpha m \le \ell \le \beta m\}$ are additively closed, every nonempty sum of generator pairs $(m_i, \ell_i)$ lies in the same cone with $\sum m_i \ge q+1$. **(4)** A $k$-step shift walk in $L^k(F)$ from $h$ to $f$ exists iff $\mathrm{end}(h) = \mathrm{start}(f) = v$ and is unique, summing $\mathbf{1}[c(W_j) + \tilde{\epsilon}_j \ge p]$ to $K_v(h, f) = (T_v(h, f) + c(h) - c(f))/p$. Evaluating the $2 \times 2$ determinant gives $K_v(h, f) + K_v(h', f') - K_v(h, f') - K_v(h', f) = \Delta_v(h, h'; f, f')/p$. Two rows are proportional over $\mathbb{Q}(W)$ iff all $2 \times 2$ minors vanish iff $h \sim_{\mathcal{K}} h'$, bounding $\operatorname{rank}_{\mathbb{Q}(W)}(\widetilde{M}_v(W)) \le |\mathcal{D}_v|$. Finally, $\widetilde{\mathcal{Z}}(z, 1) = \det(I_F - zP)$ gives divisibility by $W - 1$. $\square$

### 2.3 `[PROVED]` Exact All-$q$ Closed Form for `V49 §3.1`, Cyclic-Wrap Covers on $F_a$, & Amoeba Diagnosis

**Theorem B3 (Exact Closed Form for `V49 §3.1` — `[PROVED]`).** *For `V49 §3.1`'s strongly connected two-path graph $F_{\mathrm{V49}}(q)$ ($|V(F)| = 7q + 4$, period $D_0 = 4q + 2$, depth $k = 2q$, uniform out-degree Markov kernel $P$ with $P_{q-1, (q,0)} = P_{q-1, (q,1)} = 1/2$ and $1$ elsewhere):*
1. $|V(\mathcal{K}(F_{\mathrm{V49}}(q), c))| = 8q + 4$ (for $q = 3$: **`28` states vs. `22,299` in $G_6$ — a `796×` compression!**), and $\tau_{\mathrm{sync}}(\mathcal{K}) = q$ (exactly $1$ above the zero-monodromy threshold $q - 1$).
2. *For **every** $q \ge 3$, its exact bivariate winding-zeta polynomial is:*
   $$\widetilde{\mathcal{Z}}_{F_{\mathrm{V49}}(q), c}(z, W) = 1 - z^{4q+2} W^3 + \frac{1}{4} z^{8q+4} W^5 (W - 1),$$
   *with exact eigenvalues $\lambda^{4q+2} = \frac{W^{5/2}(\sqrt{W} \pm 1)}{2}$, exact mean winding $\psi'(0) = \frac{11}{4(4q+2)}$, exact pressure curvature $\psi''(0) = \frac{1}{16(4q+2)}$, and spin-twisted spectrum ($W = -1$) $\lambda^{4q+2} = \frac{-1 \pm i}{2}$ ($|\lambda| = 2^{-1/(8q+4)} < 1$).*

**Proof.** Take phase $q - 1$ (where the preceding branch $i \in \{0, 1\}$ has color $c(q-1, i) = i q \bmod p$) as the Poincaré section of the $D_0$-periodic graph ($D_0 = 4q + 2$). Along one full $D_0$-step loop transitioning from preceding branch $i \in \{0, 1\}$ to chosen branch $j \in \{0, 1\}$ (each chosen with Markov probability $1/2$):
- From phase $q - 1$ to phase $2q$ ($q + 1$ steps), `V49 §3.1` gives step sums $2q + 2$ for $(0, 0)$ and $(1, 1)$, $q + 1$ for $(0, 1)$, and $q + 2$ for $(1, 0)$.
- From phase $2q$ to the next phase $q - 1$ ($g = 3q + 1$ steps), `V49 §3.1` uses $x = (-1 - g) \bmod p = q$ twos and $g - x = 2q + 1$ ones, contributing step sum $g + x = 4q + 1$ independent of $j$.

Summing both segments gives the exact $D_0$-step integer sums $T_{00} = T_{11} = 6q + 3 = 3p$, $T_{01} = 5q + 2 = 2p + q$, and $T_{10} = 5q + 3 = 3p - q$. Stripping the diagonal color gauge $\operatorname{diag}(u^0, u^q)$ at phase $q - 1$ yields the exact $2 \times 2$ return matrix $M_{D_0}(W) = \frac{1}{2}\begin{pmatrix} W^3 & W^2 \\ W^3 & W^3 \end{pmatrix}$ on the two Krieger states $\{i = 0, i = 1\}$, with $\operatorname{tr}(M_{D_0}(W)) = W^3$ and $\det(M_{D_0}(W)) = \frac{1}{4} W^5 (W - 1)$. Because $\mathcal{K}(F_{\mathrm{V49}}(q), c)$ has 2 states on each shared phase $0, \dots, q - 1$ and 1 state on each branch vertex $(u, b)$ ($q \le u \le D_0 - 1$, $b \in \{0, 1\}$), $|V(\mathcal{K})| = 2q + 2(3q + 2) = 8q + 4$ and $\tau_{\mathrm{sync}}(\mathcal{K}) = q$ (synchronizing precisely upon entering phase $q$). By $D_0$-periodicity, $\widetilde{\mathcal{Z}}(z, W) = \det(I_2 - z^{D_0} M_{D_0}(W)) = 1 - z^{4q+2} W^3 + \frac{1}{4} z^{8q+4} W^5 (W - 1)$, with roots $\lambda^{4q+2} = \frac{W^{5/2}(\sqrt{W} \pm 1)}{2}$. Differentiating $\log \rho(e^\theta) = \frac{1}{D_0}\log\bigl(\frac{e^{3\theta} + e^{5\theta/2}}{2}\bigr)$ at $\theta = 0$ gives $\psi'(0) = \frac{11}{4D_0}$ and $\psi''(0) = \frac{1}{16D_0}$. $\square$

#### Kill-Test 2 Table: Exact Krieger Compression, $\mathbb{Q}[z, W]$ Verification, & Amoeba Metrics (`F_a` via Left-Parity Cyclic-Wrap Coloring $c_a$)

On $F_a = C_{qa+1}^{1,\dots,a}$ ($a \ge 3$), calling $t$ a *wrap site* when $w_{t-1} > w_t$ (so $w_t \in \{0, \dots, a-1\}$), consecutive wrap gaps satisfy $g \ge q$, and any gap $g = q$ forces $w_{t_{j+1}} \le w_{t_j} - 1$; hence every contiguous run of distance-$q$ wrap sites has length $\le a$. Keeping a wrap site iff its left-distance-$q$ run has even length (zero lookahead, bounded past memory $\le aq$) gives spacing $\ge q+1$ and emits $\lceil g / (2q+1) \rceil$ turns per gap (subdividing each gap $g \ge q+1$ evenly into $m = \lceil g/p \rceil$ sub-gaps in $[q+1, p]$, since $g/m \ge q+1$ for all $m \ge 2$). Applying exact Coboundary Partition Refinement (`Theorem B1`) gives:

| Graph & Coloring | $|V(F)|$ | $|V(\mathcal{K})|$ | Ratio $|V(\mathcal{K})|/|V(F)|$ | vs. $|V(G_6)| = 22{,}299$ | $\tau_{\mathrm{sync}}$ | Exact $\mathbb{Q}[z,W]$ (terms, $z$-deg, slope) | $\psi'(0)$ | $\psi''(0)$ | Rel. Gap ($\theta \in [-8, 8]$) |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|
| `V49 §3.1` ($q=3, k=6$) | 25 | **28** | `1.120` | **`796×`** | 3 ($=q$) | `4` terms, $z^{28}$, $\frac{\ell}{m} \in [\frac{5}{28}, \frac{3}{14}]$ | `0.19643` | `0.004464` | `0.00000` (14-per; non-Frob `0.00261`) |
| `V49 §3.1` ($q=4, k=8$) | 32 | **36** | `1.125` | — | 4 ($=q$) | `4` terms, $z^{36}$, $\frac{\ell}{m} \in [\frac{5}{36}, \frac{1}{6}]$ | `0.15278` | `0.003472` | `0.00000` (18-per; non-Frob `0.00203`) |
| $F_2(q=3) = G_0$ ($k=0$) | 7 | **7** | `1.000` | `3,186×` | 0 | `6` terms, $z^{7}$, $[\frac{1}{7}, \frac{2}{7}]$ | `0.21429` | `0.005102` | `0.07159` ($\to 0$ as $W \to \infty$) |
| $F_3(q=3)$ ($s=3.333$) | 10 | **38** | `3.800` | **`587×`** | 13 | `44` terms, $z^{27}$, $[\frac{1}{7}, \frac{1}{4}]$ *(sharp cone!)* | `0.20019` | `0.006252` | `0.04503` |
| $F_4(q=3)$ ($s=3.250$) | 13 | **64** | `4.923` | `348×` | 20 | *(verified via $\widetilde{P}_{\mathcal{K}}(W)$)* | `0.19587` | `0.006898` | `0.04253` |
| $F_5(q=3)$ ($s=3.200$) | 16 | **89** | `5.562` | `251×` | $>25$ | *(verified via $\widetilde{P}_{\mathcal{K}}(W)$)* | `0.19392` | `0.007379` | `0.03947` |
| $F_2(q=4) = G_0$ ($k=0$) | 9 | **9** | `1.000` | — | 0 | `7` terms, $z^{9}$, $[\frac{1}{9}, \frac{2}{9}]$ | `0.16667` | `0.003087` | `0.04953` |
| $F_3(q=4)$ ($s=4.333$) | 13 | **57** | `4.385` | — | 17 | `59` terms, $z^{35}$, $[\frac{1}{9}, \frac{1}{5}]$ *(sharp cone!)* | `0.15458` | `0.003901` | `0.04306` |
| $F_4(q=4)$ ($s=4.250$) | 17 | **100** | `5.882` | — | $>25$ | *(verified via $\widetilde{P}_{\mathcal{K}}(W)$)* | `0.15003` | `0.004504` | `0.03498` |
| $F_5(q=4)$ ($s=4.200$) | 21 | **145** | `6.905` | — | $>25$ | *(verified via $\widetilde{P}_{\mathcal{K}}(W)$)* | `0.14806` | `0.005050` | `0.03087` |

**Amoeba Diagnosis for Candidate Main Theorem 1.2 (`[OBSTRUCTED]` as standalone):**
1. **Linear Krieger compression succeeds dramatically:** $|V(\mathcal{K}(F_a, c_a))| / |V(F_a)|$ grows linearly ($3.80 \to 4.92 \to 5.56$ for $q=3$), delivering a $587\times$–$796\times$ state collapse relative to $G_6$.
2. **Standalone Amoeba Pinch Fails to Separate $s < q$ from $s > q$:** On *every* primitive $q$-free graph containing a periodic maximum-slope subshift (already on $F_2 = G_0 = C_7^{1,2}$ with $s = 3.5$, where the all-step-2 cycle of period $7$ attains max slope $2/7$!), as $W \to +\infty$ and $W \to 0^+$ the relative Perron-to-nonreal margin $\frac{\rho(W) - |\lambda_2(W)|}{\rho(W)} \to 0$ (dropping to `0.0195` at $\theta = \pm 20$). Conversely, at $W = 1$, the base Perron gap $1 - |\lambda_2(P)|$ on $F_a$ *increases* toward $1 - \frac{3\sqrt{3}}{2\pi} \approx 0.1730$ as $s = 3 + 1/a \downarrow 3$. Thus Pillar 1's bivariate curve $\widetilde{\mathcal{Z}}_{F,c}(z, W)$ is a high-leverage compression and algebraic coupling engine (connecting $W = 1$ untwisted $P$ to $W = -1$ spin-twisted $\widehat{P}_\flat$), rather than a standalone amoeba-pinch proof of CH.

---

## 3. Coloring-Free $(q-1)$-Jet Bavard Filling Inequality & THE NEW `$r$-Jet Integral Cocycle Depth-Obstruction Theorem`

### 3.1 `[PROVED]` Theorem C1 (All-Length $(q-1)$-Jet Splice Lemma & Bavard Filling Inequality at $k = 2q$)

**Theorem C1 (`[PROVED]`).** *Let $F$ be a finite $q$-free digraph ($q \ge 3$, $p = 2q+1$) admitting a depth-$2q$ coloring $c : L^{2q}(F) \to C_p^{1,2}$.*
1. *(All-Length $(q-1)$-Jet Splice Lemma):* *For **any** two closed directed walks $\alpha_1, \alpha_2$ in $F$ (of **arbitrary** lengths $L_1, L_2 \ge q + 1$, including $< 2q$!) beginning with the same $(q-1)$-edge walk $\pi \in V(L^{q-1}(F))$, the spliced closed walk $\alpha_1 \alpha_2$ preserves exact $E(L^{q-1}(F))$ ($q$-walk) marginals and satisfies:*
   $$\bigl|\operatorname{wind}_c(\alpha_1 \alpha_2) - \operatorname{wind}_c(\alpha_1) - \operatorname{wind}_c(\alpha_2)\bigr| \;\le\; 1.$$
2. *(Coloring-Free $(q-1)$-Jet Bavard Filling Inequality):* *For any formal difference $Z_1 - Z_0 \in \mathcal{Z}_1^{(q-1)}(F)$ of positive closed-walk circulations with identical $q$-walk marginals on $E(L^{q-1}(F))$,*
   $$\sum_{\gamma \in Z_1} w_1(\gamma)\left\lceil\frac{|\gamma|}{2q+1}\right\rceil - \sum_{\gamma \in Z_0} w_0(\gamma)\left\lfloor\frac{2|\gamma|}{2q+1}\right\rfloor \;\le\; \|Z_1 - Z_0\|_{\mathrm{sw}, q-1},$$
   *where $\|Z_1 - Z_0\|_{\mathrm{sw}, q-1}$ is the minimum $\ell_1$-mass of elementary $(q-1)$-prefix splices/splits transforming $Z_0$ into $Z_1$ (with any 4-way swap across two $(q-1)$-walks costing $\le 2$).*

**Proof.** **(1)** Write $v_0 = \mathrm{start}(\pi)$. We check all three length regimes:
- *Case 1 ($L_1 \ge 2q$ and $L_2 \ge 2q$):* Let $h_i$ (resp. $f_i$) be the $2q$-edge suffix (resp. prefix) of $\alpha_i$ at $v_0$. In $\alpha_i$, $L_i - 2q$ windows lie strictly inside $\alpha_i$ and $2q$ straddle $v_0$ with step sum $T_{v_0}(h_i, f_i)$. In $\alpha_1 \alpha_2$, all interior windows are unchanged, while the two junctions contribute $T_{v_0}(h_2, f_1) + T_{v_0}(h_1, f_2)$. Hence $\widetilde{T}_c(\alpha_1\alpha_2) - \widetilde{T}_c(\alpha_1) - \widetilde{T}_c(\alpha_2) = -\Delta_{v_0}(h_1, h_2; f_1, f_2)$. Since $f_1, f_2$ share the $(q-1)$-prefix $\pi$, `V49 Eq. (12)` gives $|\Delta_{v_0}| \le 2(2q - (q-1)) = 2q + 2 < 2p$, so $|\operatorname{wind}_c(\alpha_1\alpha_2) - \operatorname{wind}_c(\alpha_1) - \operatorname{wind}_c(\alpha_2)| \le 1$.
- *Case 2 ($q+1 \le L_1 \le 2q-1$ and $L_2 \ge 2q$, or vice versa):* Since $q+1 \le L_1 \le 2q-1$, $\widetilde{T}_c(\alpha_1) = p$ identically. In $\alpha_1 \alpha_2$ vs. $\alpha_2$, the $L_2 - 2q$ interior windows of $\alpha_2$ match, AND the first $q - 1$ shifts past $h_2$ (seeing only the shared prefix $\pi$) match identically! This leaves $2q - (q-1) = q+1$ uncancelled steps in $\alpha_2$ (sum in $[q+1, 2q+2]$) and $L_1 + q + 1$ uncancelled steps in $\alpha_1 \alpha_2$ (sum in $[L_1 + q + 1, 2(L_1 + q + 1)]$). Subtracting $\widetilde{T}_c(\alpha_1) = 2q+1$:
  - Upper bound: $2(L_1 + q + 1) - (2q + 1) - (q + 1) = 2L_1 - q \le 3q - 2 < 2p \implies \text{diff} \le +1$.
  - Lower bound: $(L_1 + q + 1) - (2q + 1) - (2q + 2) = L_1 - 3q - 2 \ge -2q - 1 = -p \implies \text{diff} \ge -1$.
- *Case 3 ($q+1 \le L_1, L_2 \le 2q-1$):* Here $\operatorname{wind}_c(\alpha_1) = \operatorname{wind}_c(\alpha_2) = 1$, while $2q + 2 \le L_1 + L_2 \le 4q - 2$ forces $2 = \lceil \frac{2q+2}{p} \rceil \le \operatorname{wind}_c(\alpha_1 \alpha_2) \le \lfloor \frac{8q-4}{p} \rfloor = 3$, so the difference lies in $\{0, +1\} \subseteq \{-1, 0, +1\}$.

**(2)** Each splice/split changes $\sum w(\gamma)\operatorname{wind}_c(\gamma)$ by at most $1$ per unit mass, and $\lceil |\gamma|/p \rceil \le \operatorname{wind}_c(\gamma) \le \lfloor 2|\gamma|/p \rfloor$ for every closed walk $\gamma$. Summing over the switch chain yields the inequality. $\square$

**Kill-Test 3 Finding (Pure Defect-1 Splice + 4-Way-Swap LP):** On $F_2, F_3, F_4$ ($q = 3$), minimizing the required defect $D^*$ subject to $\lceil L/7 \rceil \le \tau \le \lfloor 2L/7 \rfloor$, all 1-splices ($\le D$), all 4-way swaps ($\le 2D$), and power-additivity yields $D^*(F_2) = 0$, **$D^*(F_3, L \le 10) = 1/2 > 0$** (immediately certifying $F_3 \not\to G_5$!), and under the sharpened ruling-set cone $\tau \le \lfloor L/4 \rfloor$, $D^*_{\mathrm{rs}} = 1/2$ on $F_2, F_3, F_4$. Because $D^* = 1/2 \le 1$, the pure defect-1 splice relaxation at $L \le 10$ does not cross $D^* > 1$ to refute $G_6$ — **which motivated our sharper breakthrough below (`Theorem C2`), which DOES refute $G_6, G_7, G_8, G_9, G_{10}, G_{14}$ completely!**

### 3.2 `[PROVED]` Breakthrough Theorem C2 (Exact $r$-Jet Integral Cocycle Depth-Obstruction Theorem)

**Theorem C2 (`[PROVED]` — Unconditional All-$q$, All-$k$, All-$r$).** *Let $F$ be any strongly connected $q$-free digraph ($q \ge 3$, $p = 2q+1$), $c : L^k(F) \to C_p^{1,2}$ any coloring at depth $k \ge 0$, and $r \ge 0$ any integer such that all $r$-prefix alternating rectangles vanish ($\Delta_v(h, h'; \pi f_1, \pi f_2) = 0$ whenever $|\pi| = r$ — which holds **automatically whenever $k \le r + q$** by `V49 Eq. (12)`, since $2(k - r) \le 2q < p$!). Then:*
1. *(Integral $r$-Jet Cocycle Factorization):* *There exists an **integral 1-cocycle** $\phi : E(L^r(F)) \to \mathbb{Z}$ on the $(r+1)$-edge walks of $F$ such that for **every** closed directed walk $\gamma$ in $F$,*
   $$\operatorname{wind}_c(\gamma) = \sum_{e \in \tilde{\gamma}^{(r)}} \phi(e) \;\in\; \left[\left\lceil\frac{|\gamma|}{2q+1}\right\rceil,\; \left\lfloor\frac{2|\gamma|}{2q+1}\right\rfloor\right],$$
   *where $\tilde{\gamma}^{(r)}$ is the periodic lift of $\gamma$ to $L^r(F)$.*
2. *(Coloring-Free Farkas Depth-Obstruction Principle):* *If there exist positive closed-walk circulations $(Z_1, Z_0)$ in $F$ with **identical $(r+1)$-edge walk marginals** on $E(L^r(F))$ and strictly positive winding surplus*
   $$\sum_{\gamma \in Z_1} w_1(\gamma)\left\lceil\frac{|\gamma|}{2q+1}\right\rceil - \sum_{\gamma \in Z_0} w_0(\gamma)\left\lfloor\frac{2|\gamma|}{2q+1}\right\rfloor \;>\; 0,$$
   *then **no** coloring of $F$ at **any** depth can have $\tau_{\mathrm{sync}}(\mathcal{K}(F, c)) \le r$, and in particular*
   $$F \;\not\longrightarrow\; G_{r + q} \qquad (\text{with zero enumeration of } G_{r+q}!).$$
3. *(Symmetry Averaging on Circulants):* *When $F$ is a circulant digraph $C_n^S$, averaging $\phi$ over the $n$ cyclic vertex shifts produces a shift-invariant rational cocycle $\bar{\phi} : S^{r+1} \to \mathbb{Q}$ obeying the exact same closed-walk bounds, so testing $(r+1)$-step tuple marginals incurs **zero loss of generality**.*

**Proof.** Fix for each $\pi \in V(L^r(F))$ (starting at vertex $v$) a reference $k$-future $F_\pi \in \operatorname{Fut}_k(v)$ starting with $\pi$, and fix integer lifts $\widehat{c}(f) \in \{0, \dots, p-1\}$. Set $g_v^f(h) := \widehat{c}(f) - T_v(h, f)$ (`V49 §2.2`). For any $f \in \operatorname{Fut}_k(v)$ starting with $\pi$, because $\Delta_v(h, h'; f, F_\pi) = 0$ for all $h, h' \in \operatorname{Hist}_k(v)$, the difference $C(f) := g_v^f(h) - g_v^{F_\pi}(h) \in p\mathbb{Z}$ is independent of $h$.
Now let $e = (\pi \to \pi') \in E(L^r(F))$ be an $(r+1)$-edge walk with first edge $e_0 = (v \to w)$. For any $h \in \operatorname{Hist}_k(v)$ and any $f' \in \operatorname{Fut}_k(w)$ starting with $\pi'$, let $f := (e_0 f')_{[0..k]} \in \operatorname{Fut}_k(v)$ (which starts with $\pi$). By the shift identity (`V49 §2.2`), $g_w^{f'}(h_{e_0}) - g_v^f(h) = \tilde{\epsilon}(h, e_0) + B(e_0, f')$ with $B(e_0, f') \in p\mathbb{Z}$ independent of $h$. Substituting $g_v^f(h) = g_v^{F_\pi}(h) + C(f)$ and $g_w^{f'}(h_{e_0}) = g_w^{F_{\pi'}}(h_{e_0}) + C(f')$ yields:
$$g_w^{F_{\pi'}}(h_{e_0}) - g_v^{F_\pi}(h) - \tilde{\epsilon}(h, e_0) \;=\; B(e_0, f') + C(f) - C(f') \in p\mathbb{Z}.$$
The LHS is independent of $f'$ and the RHS is independent of $h$; hence this quantity depends **solely** on the edge $e = (\pi \to \pi') \in E(L^r(F))$. Denote it by $S(e) \in p\mathbb{Z}$ and set $\phi(e) := -S(e)/p \in \mathbb{Z}$.
Finally, for any closed walk $\gamma = (v_0 \to \dots \to v_m = v_0)$ in $F$, wrap $\gamma$ periodically to obtain $h_t \in \operatorname{Hist}_k(v_t)$, $\pi_t \in V(L^r(F))$, and $e_t = (\pi_t \to \pi_{t+1}) \in E(L^r(F))$ with $h_m = h_0$ and $\pi_m = \pi_0$. Summing $g_{v_{t+1}}^{F_{\pi_{t+1}}}(h_{t+1}) - g_{v_t}^{F_{\pi_t}}(h_t) - \tilde{\epsilon}(h_t, u_t) = S(e_t)$ from $t = 0$ to $m - 1$ telescopes the $g$-terms to $0$, giving $-\widetilde{T}_c(\gamma) = \sum_{t=0}^{m-1} S(e_t)$, i.e., $\operatorname{wind}_c(\gamma) = \sum_{t=0}^{m-1} \phi(e_t)$. Parts (2) and (3) follow immediately by linear pairing against $(Z_1, Z_0)$ and cyclic shift averaging. $\square$

### 3.3 `[PROVED]` Exact Human-Verifiable Integer & Sparse-$\mathbb{Q}$ Depth-Obstruction Certificates

#### Corollary C3 (`[PROVED]` — 6-Cycle Pen-and-Paper Integer Proof that $F_3(q=3) = C_{10}^{1,2,3} \not\longrightarrow G_6$!)

Set $q = 3, p = 7, r = 3$ (so $k = 6 = r + q$ and $E(L^3)$ tracks 4-step tuples). Using **only steps $\{1, 3\}$** on $\mathbb{Z}/10\mathbb{Z}$, define:
$$Z_1 := 10\cdot(1^7, 3) + 10\cdot(1^2, 3^6), \qquad Z_0 := 5\cdot(1,1,3,1,1,3) + 2\cdot(1^{10}) + 10\cdot(1^5, 3^5) + 1\cdot(3^{10}).$$
Every single 4-step tuple in $\{1, 3\}^4$ cancels **identically**:
- `(1,1,1,1)`: $40 = 20 + 20$; `(3,3,3,3)`: $30 = 20 + 10$;
- `(1,1,3,1)`, `(1,3,1,1)`, `(3,1,1,3)`: $10 = 10$ (matched by $5 \cdot (1,1,3)^2$);
- `(1,1,1,3)`, `(1,1,3,3)`, `(1,3,3,3)`, `(3,3,3,1)`, `(3,3,1,1)`, `(3,1,1,1)`: $10 = 10$ (matched by $10 \cdot (1^5, 3^5)$);
- all other 4-tuples: $0 = 0$.

Meanwhile, the winding surplus is strictly positive:
$$\underbrace{10\lceil 8/7 \rceil + 10\lceil 8/7 \rceil}_{= \, 20 + 20 \, = \, 40} \;-\; \underbrace{\bigl(5\lfloor 12/7 \rfloor + 2\lfloor 20/7 \rfloor + 10\lfloor 20/7 \rfloor + 1\lfloor 20/7 \rfloor\bigr)}_{= \, 5 + 4 + 20 + 2 \, = \, 31} \;=\; \mathbf{+9 > 0}!$$
By `Theorem C2`, **$F_3 = C_{10}^{1,2,3} \not\longrightarrow G_6$** (and $\tau_{\mathrm{sync}}(\mathcal{K}(F_3, c)) \ge 4$ for every coloring $c$), proved in 6 lines without touching the `22,299`-vertex, `9,612,344`-arc host $G_6$! $\square$

#### Corollary C4 (`[PROVED]` — 6-Cycle Unit-Denominator Integer Proof that $F_3(q=5) = C_{16}^{1,2,3} \not\longrightarrow G_{10}$!)

Set $q = 5, p = 11, r = 5$ (so $k = 10 = r + q$, tracking 6-step tuples on $\{1, 3\}$ mod $16$):
$$Z_1 := 1\cdot(1,3)^4 + 2\cdot(1^3,3,1^3,3,1,3) + 2\cdot(1^9,3,1,3) + 3\cdot(1^5,3)^2,$$
$$Z_0 := 4\cdot(1^5,3,1,3,1,3) + 4\cdot(1^7,3,1^3,3).$$
All 6-step tuple counts cancel identically over $\mathbb{Z}$, while the winding surplus is
$$\bigl(1\lceil 8/11\rceil + 2\lceil 10/11\rceil + 2\lceil 12/11\rceil + 3\lceil 12/11\rceil\bigr) - \bigl(4\lfloor 20/11\rfloor + 4\lfloor 24/11\rfloor\bigr) = (1 + 2 + 4 + 6) - (4 + 8) = \mathbf{+1 > 0}!$$
By `Theorem C2`, **$F_3(q=5) = C_{16}^{1,2,3} \not\longrightarrow G_{10}$**! $\square$

#### Complete Table of Machine-Verified Exact $\mathbb{Q}$ Depth Obstructions (`verify_slot4_shielding_krieger_zeta.py` Part 3)

| Target Graph $F$ | $q$ | Certified $r$ | Proved Non-Embeddability | Minimum Host Depth $k_{\min}(F)$ | Exact $\mathbb{Q}$ Certificate Support ($|Z_1|, |Z_0|$) | Steps / $L_{\max}$ | Comparison vs. `V49 Eq. (16)` |
|---|---:|---:|---|---:|---|---|---|
| $F_3 = C_{10}^{1,2,3}$ | 3 | $r = 3$ | **$F_3 \not\to G_6$** | $\ge 7$ | **`(2, 4)`** (int, denom 9) | `{1,3}`, $L \le 10$ | `Eq. 16` vacuous ($a \le 27$) |
| $F_3 = C_{10}^{1,2,3}$ | 3 | $r = 4$ | **$F_3 \not\to G_7$** | $\ge 8$ | **`(8, 9)`** (denom 16) | `{1,3}`, $L \le 10$ | `Eq. 16` vacuous |
| $F_3 = C_{10}^{1,2,3}$ | 3 | $r = 5$ | **$F_3 \not\to G_8$** | **$\ge 9$** | `(216, 230)` exact $\mathbb{Q}$ | `{1,2,3}`, $L \le 11$ | `Eq. 16` needs $a \ge \text{tower}_5(63)$! |
| $F_4 = C_{13}^{1..4}$ | 3 | $r = 3, 4$ | **$F_4 \not\to G_6, G_7$** | **$\ge 8$** | `(72, 83)`, `(287, 307)` exact $\mathbb{Q}$ | `{1..4}`, $L \le 9$ | `Eq. 16` vacuous |
| $F_5 = C_{16}^{1..5}$ | 3 | $r = 3$ | **$F_5 \not\to G_6$** | **$\ge 7$** | `(22, 24)` (denom 3600) | `{1,2,5}`, $L \le 10$ | `Eq. 16` vacuous |
| $F_3 = C_{13}^{1,2,3}$ | 4 | $r = 4, 5$ | **$F_3 \not\to G_8, G_9$** | **$\ge 10$** | `(60, 60)`, `(209, 244)` exact $\mathbb{Q}$ | `{1,2,3}`, $L \le 11$ | `Eq. 16` vacuous |
| $F_3 = C_{16}^{1,2,3}$ | 5 | $r = 5$ | **$F_3 \not\to G_{10}$** | **$\ge 11$** | **`(4, 2)`** (int, denom 1!) | `{1,3}`, $L \le 13$ | `Eq. 16` vacuous |
| $F_3 = C_{22}^{1,2,3}$ | 7 | $r = 7$ | **$F_3 \not\to G_{14}$** | **$\ge 15$** | **`(8, 9)`** (denom 3!) | `{1,3}`, $L \le 17$ | `Eq. 16` vacuous |
| $C_{8..10}^{1,2}$ ($\beta < \frac{2}{7}$!) | 3 | $r = 3$ | **$C_{8..10}^{1,2} \not\to G_6$** | **$\ge 7$** | Exact LP + $G_0..G_4$ cross-check | `{1,2}`, $L \le 14$ | Homotopy obstruction missed by $\beta$! |
| $C_{11..13}^{1,2}$ ($\beta < \frac{2}{7}$!) | 3 | $r = 4$ | **$C_{11..13}^{1,2} \not\to G_7$** | **$\ge 8$** | Exact LP + $G_0..G_4$ cross-check | `{1,2}`, $L \le 14$ | Homotopy obstruction missed by $\beta$! |

*(Independent Cross-Check: On $C_7^{1,2}, \dots, C_{14}^{1,2}$ against the exact active hosts $G_0, G_1, G_2, G_3, G_4$ of orders `7, 14, 21, 28, 49`, actual homomorphism existence matched `Theorem C2`'s $r$-Jet Cocycle LP with `0` contradictions across all 40 pairs: `True` iff $7 \mid n$.)*

---

## 4. Explicit Wall & Disproof Audit (`W01`–`W44`, `D01`–`D52`)

- **Zero Redundancy with Prior Walls (`W01`–`W44`, `D01`–`D52`):**
  - `Theorem A1` / `A2` / `A3` act on bi-infinite walk markings feeding into `V49 Eq. (14)`, completely orthogonal to static row-priority Hall on $H_2$ (`W44`), local flag SDPs (`W01`), and fractional/Pauli relaxations (`D09`–`D16`).
  - `Theorem B1` / `B2` / `B3` operate directly on the directed walk transfer operator $\widehat{P}(u)$ without Hermitian symmetrization (`D26`), raw GLMY path homology (`D38`), or Sylvester derivations (`W29`, `W35`, `W37`, `W41`).
  - `Theorem C1` / `C2` bypasses Zeno depth-climbing (`W10`, `R01`, `R04`) and the Poljak–Rödl chromatic-tower bottleneck (`V49 §3.4 Eq. 16`) by certifying exact host non-embeddability $F \not\to G_{r+q}$ directly on $L^r(F)$ without enumerating $G_{r+q}$.
- **Three New Scoped Frontier Obstructions Established in Wave 11 Slot 4 (Recommended for Future Ledger Tracking):**
  1. **New Wall `W-S4a` (Diameter-$q$ LFMIS Blocking Inversion Blocking Moonshot `Theorem 5.2`):** On $F_a = C_{qa+1}^{1,\dots,a}$ ($s = q + 1/a \downarrow q$), for *every* $\pi \in S_{qa+1}$, greedy LFMIS $c_\pi$ realizes $\Delta_{c_\pi} = +(2q+1)$ on all interior non-wrapping $(q-1)$-walks avoiding $\pi(0)$, forcing $x(S_{\mathrm{pre}}) \to q$ and $\sum_{B_{\mathrm{pre}}} x_i x_j \ge \frac{q+1}{2(q-1)} > \frac{1}{2}$ ($\Theta(q^2)$ above `Eq. 14`). Also blocks raw Cole–Vishkin static vertex shielding.
  2. **New Wall `W-S4b` (All-Coloring Vertex-Disjoint $F_3$-Packing Floor Against `Eq. 14` Vertex Bound):** Packing $\lfloor\frac{qa+1}{3q+1}\rfloor$ vertex-disjoint copies of $F_3 \subseteq F_a$ forces $x(S_{\mathrm{full}}) \ge \frac{q}{3q+1} \gg \frac{1}{2q-1}$ for **every** coloring $c$ at **every** depth $k$. Hence no density-continuous vertex-hitting upper bound can close Open Problem B.1(3).
  3. **New Wall `W-S4c` (Periodic Max-Slope Amoeba Pinch on $G_0$ Blocking Standalone Main Theorem 1.2):** Even on $F_2 = G_0$ ($s = q + 1/2$), the periodic max-slope subshift drives $\inf_{W>0} \frac{\rho(W)-|\lambda_2(W)|}{\rho(W)} = 0$, preventing a standalone Perron-to-nonreal amoeba exclusion of $s < q$.

---

## 5. Lean 4.35-Ready Formalization Blueprint

Every proved theorem in §§1–3 is pure finite combinatorics / linear algebra over `Finset`, `Matrix`, and `Polynomial` — zero analysis required — and plugs directly into [HalfCircleBreachAndWinding.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/HalfCircleBreachAndWinding.lean) and [CompressedHostDepthAndCriterion.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/CompressedHostDepthAndCriterion.lean):

```lean
-- Target module: LeanCH/DATG/CausalShieldingKriegerRJet.lean (NOT written in this slot)

/-- Theorem A1(1): Exact Causal Barrier (Theorem 5.1+) -/
theorem greedyLFMIS_shared_mark_kills_prefix_rect
    {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ) (hq : 3 ≤ q)
    (F : Digraph V) (hQF : IsQFree F q) (π : Equiv.Perm V)
    (h₁ h₂ f₁ f₂ : Walk F (2 * ((Fintype.card V + 3) * q)))
    (γ : Walk F (q - 1)) (r : Fin q)
    (hMark : ∀ a b : Bool, (r : ℤ) ∈ greedyMarks F q π (concat4 h₁ h₂ γ f₁ f₂ a b)) :
    altRectDelta (greedyColoring F q π) h₁ h₂ (γ.append f₁) (γ.append f₂) = 0

/-- Theorem A3(2): Universal All-π Actual Δ = +(2q+1) Witness on F_a -/
theorem stepCircle_allPerm_actual_delta_witness
    (q a : ℕ) (hq : 3 ≤ q) (ha : q + 2 ≤ a) (π : Equiv.Perm (ZMod (q * a + 1)))
    (γ : Walk (stepCircle q a) (q - 1))
    (hInt : IsInteriorNonWrapping (π 0) γ) :
    ∃ h₁ h₂ f₁ f₂, altRectDelta (greedyColoring (stepCircle q a) q π)
      h₁ h₂ (γ.append f₁) (γ.append f₂) = (2 * q + 1 : ℤ)

/-- Theorem B1 + B2(1)–(4): Krieger Reduction & Sharpened Ruling-Set Newton Cone -/
theorem krieger_winding_zeta_reduction_and_newton_cone
    {V : Type*} [Fintype V] [DecidableEq V] (q k : ℕ) (hq : 3 ≤ q)
    (F : Digraph V) (hSC : IsStronglyConnected F) (hQF : IsQFree F q)
    (P : Matrix V V ℚ) (c : WindowColoring F q k) :
    charPoly (twistedShiftOp P c) = charPoly (kriegerOp P c) ∧
    (evalW 1 (bivariateZeta P c) = charPoly P) ∧
    (∀ m ℓ, coeff (bivariateZeta P c) m ℓ ≠ 0 → 0 < m →
      q + 1 ≤ m ∧ m ≤ ℓ * (2 * q + 1) ∧ ℓ * (2 * q + 1) ≤ 2 * m)

/-- Theorem C2: Exact r-Jet Integral Cocycle Depth-Obstruction Theorem -/
theorem rJet_integral_cocycle_of_host_hom
    {V : Type*} [Fintype V] [DecidableEq V] (q k r : ℕ) (hq : 3 ≤ q)
    (F : Digraph V) (hSC : IsStronglyConnected F) (hQF : IsQFree F q)
    (hkr : k ≤ r + q) (hHom : DigraphHom F (hostTower q k)) :
    ∃ φ : Edge (iterLineDigraph F r) → ℤ,
      ∀ γ : ClosedWalk F,
        let L := γ.length
        (L + 2 * q) / (2 * q + 1) ≤ (γ.liftEdges r).sum φ ∧
        (γ.liftEdges r).sum φ ≤ (2 * L) / (2 * q + 1)

/-- Corollary C3: 6-Cycle Exact Integer Non-Embeddability F_3(3) ⇸ G_6 -/
theorem stepCircle_F3_q3_not_hom_G6 :
    ¬ Nonempty (DigraphHom (stepCircle 3 3) (hostTower 3 6))
```

---

## 6. Verification & Strategic Conclusions

1. **Complete Standalone Reproducibility:** Running `python -u -B -W error verify_slot4_shielding_krieger_zeta.py` executes Parts 1, 2, and 3 end-to-end in ~66s, exiting with code `0` and `0` warnings, checking 240 direct LFMIS walk quads, 40 raw vs. hybrid Cole–Vishkin quads, 8 regular/irregular Kill-Test 1 benchmarks (with 1,000 Plackett–Luce races each), 90 exact analytic $\Delta = +p$ witnesses, 3 edge-disjoint $F_3[\overline{K}_{M'}]$ packings, exact $\mathbb{Q}[z, W]$ Krieger covers and bivariate zeta polynomials on `V49 §3.1` and $F_a$, 10 exact rational `r`-Jet depth-obstruction certificates, the 1-splice + 4-way-swap Bavard LP, and a 40-instance zero-contradiction cross-check against exact active hosts $G_0..G_4$.
2. **Where to Push Next in DATG:**
   - **Retire** adaptive priority prefix-shielding (`Moonshot Theorem 5.2`) and standalone Perron-amoeba pinch (`Candidate Main Theorem 1.2`) cleanly — both are now rigorously obstructed (`W-S4a`, `W-S4b`, `W-S4c`).
   - **Promote** the two genuine positive breakthroughs from Slot 4:
     1. **`Theorem C2` ($r$-Jet Integral Cocycle Engine)** — instantly separates $F_3, F_4, F_5 \not\to G_6$ (and $F_3(q) \not\to G_{2q}$ for $q = 3, 4, 5, 7$) with 6-cycle exact integer certificates, and immediately invites a follow-up question: *does an explicit $r$-Jet cocycle certificate (or its coupling with `Pillar 2`'s biclique nerve $\mathcal{N}_{U,T}$ / `Pillar 4`'s spin-twisted $\widehat{P}_\flat$) prove $\beta(G_{2q}) \le 1/q$ or even $\beta(G_6) = 2/7$?*
     2. **`Theorem B1` + `Theorem B2(3)` (Krieger Spectral Reduction & Sharpened Ruling-Set Cone)** — compresses $L^k(F)$ by $587\times$–$796\times$ with zero spectral loss and extends Pillar 4's double-girth trace cancellation $\operatorname{tr}(P^m) + \operatorname{tr}(\widehat{P}_\flat^m) = 0$ to $m = 2q + 1$.
