/-!
# Zero-Import Pure-`Nat` Kernel Verifiers for Unconditional General `CHdegAt q (q + 1)` (`9 ≤ q ≤ 363`)
(`checkpoints/subdiagonal/GeneralSubdiagCerts.lean`)

Zero-Mathlib, zero-`native_decide`, pure-`Nat` `decide +kernel` certificates closing the ENTIRE
unconditional (non-bi-regular!) finite box **`9 ≤ q ≤ 363`** for the first subdiagonal
`CHdegAt q (q + 1)` (complementing `RootStratifiedAllQ.chdegAt_subdiag1_ge_364` for all `q ≥ 364`):

- **Tier 0A (`112 ≤ q ≤ 363`, both parities, `BallWalkAllQ`):** Zero-`k`-loop, zero-`e`-loop,
  zero-`N`-loop, zero-`dpIter`-loop `cDpLinPAlt` bound (`M₀ ≥ max(d² + 3, d + 3q + 3)`).
- **Tier 0B (`88 ≤ q ≤ 111`, both parities, `BallWalkAllQ`):** Zero-`k`-loop exact `cDpRaw` bound.
- **Tier 1 (`30 ≤ q ≤ 87` even, `33 ≤ q ≤ 87` odd):** Pure-`P_alt` `D(D + 1)` monotonicity
  reduction (ZERO `c_k`, ZERO `shift`, ZERO `P_boost`, ZERO Weapon 6, ZERO Case B):
  - even `36..86`: `BallWalkAllQ` (`strat = 1`, `kMax = b - 2`),
  - even `30, 32, 34`: `Weapon4And5` (`strat = 2`, `kMax = b - 1`),
  - odd `33..87`: `TiltedBallWalk` (`strat = 0`, `kMax = b - 1`).
- **Tier 2 (`9 ≤ q ≤ 31` odd, `10 ≤ q ≤ 28` even):** Exact fan-budget induction with
  `c_cap(L, s) = min(completeFansIn(S(s - 1)), s / 2)`, covering BOTH `shift ∈ {0, 1}` via the
  4-line `shift = 1 ⇒ shift = 0` reduction (`g(1) ≤ 2(W₁ - 1)`), ALL `c_k ≤ k / 2`, and ALL
  `dc ≥ 0, dc2 ≥ 0` (`dcF, dc2F ∈ {0, 1}`), with:
  - odd `9..31`: `TiltedBallWalk` (`strat = 0`, `kMax = b - 1`),
  - even `q = 10`: `BallWalkAllQ` (`strat = 1`, `kMax = 3`, ZERO W4/W6/Case B),
  - even `12..28`: `Weapon4And5` (`strat = 2`, `kMax = b - 1`; `q = 26, 28` need ZERO Case B;
    on `q ∈ {12..24}`, Case A/B fires ONLY at `k = b - 1, dc = dc2 = x = 0, e ∈ {0, 1}, N = q + e`).
- **Standalone Special Certificates (13 singletons + Case B2b):**
  - `cert_dual_3line`: 4 singletons closed by the 3-line LP-dual bound (ZERO Weapon 6!),
  - `cert_i1_std_q14/16/19`: 3 singletons closed by exact `i₁`-split + `A₀ = T₁ ∪ outN(t_sink)` (ZERO Weapon 6!),
  - `cert_w6d_q12/14/18_*`: 5 singletons closed by `Weapon6EvenClose` (`Sink` + 7-way `Weapon 6D`),
  - `cert_i1_w6d_q16_i1..i6`: 1 singleton (`q = 16, k = 7, c_k = 1, e = 1, N = 17`) closed by `i₁`-split + `Weapon 6D`,
  - `cert_caseB_high_m`: Subcase B2b (`b + 1 ≤ m ≤ N - 1`, `S ⊆ M`, zero deficiency, zero peel) for `q ∈ {12..24}`.
-/

set_option autoImplicit false

namespace LeanCH.Subdiagonal.GeneralCerts

/-! ### 1. Strict Forcing Combinators & Core Pure-`Nat` Primitives -/

@[inline] def cForceNat {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

@[inline] def cForceBool {α : Type} (b : Bool) (f : Bool → α) : α :=
  match b with
  | false => f false
  | true => f true

def cForceNatList {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | x :: xs, f => cForceNat x fun x' => cForceNatList xs fun xs' => f (x' :: xs')

def cForceTbl {α : Type} : List (Nat × List Nat) → (List (Nat × List Nat) → α) → α
  | [], f => f []
  | (a, xs) :: rest, f =>
    cForceNat a fun a' => cForceNatList xs fun xs' =>
      cForceTbl rest fun rest' => f ((a', xs') :: rest')

def cForcePairSpine {α : Type} : List (Nat × List Nat) → (List (Nat × List Nat) → α) → α
  | [], f => f []
  | (a, xs) :: rest, f =>
    cForceNat a fun a' => cForcePairSpine rest fun rest' => f ((a', xs) :: rest')

def cForceTailTbl {α : Type} : List (Nat × List Nat) → (List (Nat × List Nat) → α) → α
  | [], f => f []
  | (a, []) :: rest, f => cForceTailTbl rest fun rest' => f ((a, []) :: rest')
  | (a, _ :: ms) :: rest, f => cForceTailTbl rest fun rest' => f ((a, ms) :: rest')

def cForceTailCkList {α : Type} (sameAB : Bool) :
    List (Nat × List (Nat × List Nat) × List (Nat × List Nat)) →
    (List (Nat × List (Nat × List Nat) × List (Nat × List Nat)) → α) → α
  | [], f => f []
  | (ck, dpA, dpB) :: rest, f =>
    cForceTailTbl dpA fun dpA' =>
      if sameAB then
        cForceTailCkList true rest fun rest' => f ((ck, dpA', dpA') :: rest')
      else
        cForceTailTbl dpB fun dpB' =>
          cForceTailCkList false rest fun rest' => f ((ck, dpA', dpB') :: rest')

def cForceCkList {α : Type} (sameAB : Bool) :
    List (Nat × List (Nat × List Nat) × List (Nat × List Nat)) →
    (List (Nat × List (Nat × List Nat) × List (Nat × List Nat)) → α) → α
  | [], f => f []
  | (ck, dpA, dpB) :: rest, f =>
    cForceNat ck fun ck' =>
      cForceTbl dpA fun dpA' =>
        if sameAB then
          cForceCkList true rest fun rest' => f ((ck', dpA', dpA') :: rest')
        else
          cForceTbl dpB fun dpB' =>
            cForceCkList false rest fun rest' => f ((ck', dpA', dpB') :: rest')

@[inline] def cNatMax (a b : Nat) : Nat :=
  cForceNat a fun a' => cForceNat b fun b' => if a'.ble b' then b' else a'

@[inline] def cNatMin (a b : Nat) : Nat :=
  cForceNat a fun a' => cForceNat b fun b' => if a'.ble b' then a' else b'

@[inline] def cPeelCap (q m : Nat) : Nat :=
  cForceNat (m / q) fun k => (q * k * (k - 1)) / 2 + (m % q) * k

def cPeelSharpAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _, _, _, 0 => 0
  | fuel + 1, q, n, h + 1 =>
    if n.ble q then 0
    else if (2 * q).blt n then cPeelCap q n - cPeelCap q (n - (h + 1))
    else
      cForceNat (n - q) fun k =>
        if k.beq 1 then 1
        else if k.beq 2 && (2).ble (h + 1) then 1
        else
          cForceNat (cNatMax 1 (q / (2 * k - 1))) fun L =>
            cForceNat (cNatMin (h + 1) L) fun p =>
              cNatMin
                (cNatMax (cPeelSharpAux fuel q (n - 1) h)
                  (1 + cPeelSharpAux fuel q (n - p) (h + 1 - p)))
                (cPeelCap q n - cPeelCap q (n - (h + 1)))

@[inline] def cPeelSharp (q n h : Nat) : Nat :=
  cPeelSharpAux h q n h

def cDpStep (q d M_prev M_curr : Nat) : Nat :=
  if M_curr.ble 0 then d
  else
    cForceNat (q * d) fun qd =>
      let s1 := cNatMin d (d + 1 - (M_curr + q - 1) / q)
      cForceNat (M_curr - M_prev) fun dM =>
        let s2 :=
          if M_curr.ble qd && (0).blt dM then
            cNatMin d (cNatMin dM (1 + (qd - M_curr) / dM))
          else 0
        cNatMax s1 s2

def cDpIter (q d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, M_curr => M_curr
  | steps + 1, M_prev, M_curr =>
    cForceNat (cDpStep q d M_prev M_curr) fun st =>
      if st.ble 0 then M_curr
      else cForceNat (M_curr + st) fun nxt => cDpIter q d steps M_curr nxt

/-! ### 2. Floor Functions (`P_alt`, Fan-Budget Regular & Fan Floors, Prefix `P_min`) -/

@[inline] def cPAlt (q s : Nat) : Nat :=
  (q + 1) * s - s / 2

/-- Strategy code `strat`: `0 = odd_tilted` (`TiltedBallWalk`), `1 = even_std` (`BallWalkAllQ`),
`2 = even_w4` (`Weapon4And5`). -/
@[inline] def cAVal (q strat s : Nat) : Nat :=
  if strat.beq 0 then (if (q / 2 + 1).ble s then 1 else 0)
  else if strat.beq 2 then (if (q / 2).ble s then 1 else 0)
  else 0

@[inline] def cPReg (q strat cap s : Nat) : Nat :=
  if s.beq 0 then 0
  else
    cNatMax ((q + 1) * s - cNatMin (s / 2) cap - cAVal q strat s) (cPAlt q s)

@[inline] def cPFan (q strat cap s : Nat) : Nat :=
  if s.beq 0 then 0
  else
    (q + 1) * s + (s - 1) - cNatMin ((s - 1) / 2) cap - cAVal q strat s

@[inline] def cPVal (q strat cap : Nat) (isFan : Bool) (s : Nat) : Nat :=
  if isFan then cPFan q strat cap s else cPReg q strat cap s

@[inline] def cPMin (q ck j : Nat) : Nat :=
  if j.beq 0 then 0 else (q + 1) * j - cNatMin ck (j / 2)

@[inline] def cDPMin (q ck j : Nat) : Nat :=
  cPMin q ck j - cPMin q ck (j - 1)

def cDpRaw (q d R nmh strat cap0 cap1 : Nat) (isFan : Bool) (t : Nat) : Nat :=
  if R.ble t then cPVal q strat cap0 isFan R
  else
    cForceNat (if t.beq 0 then 0 else cPVal q strat cap0 isFan (t - 1)) fun mPrev =>
      cForceNat (cPVal q strat cap0 isFan t) fun mCurr =>
        cForceNat (cNatMax (mCurr + cDpStep q d mPrev mCurr)
            (cNatMax mCurr (cPVal q strat cap1 isFan (t + 1) - nmh))) fun m1 =>
          cDpIter q d (R - (t + 1)) mCurr m1

def cDpMonoListAux (q d R nmh strat cap0 cap1 : Nat) (isFan : Bool) :
    Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | rem + 1, t, cur =>
    cForceNat (cNatMax cur (cDpRaw q d R nmh strat cap0 cap1 isFan t)) fun nxt =>
      nxt :: cDpMonoListAux q d R nmh strat cap0 cap1 isFan rem (t + 1) nxt

@[inline] def cDpMonoList (q d R nmh strat cap0 cap1 : Nat) (isFan : Bool) (k : Nat) : List Nat :=
  cDpMonoListAux q d R nmh strat cap0 cap1 isFan k 0 0

@[inline] def cDpLinPAlt (q d R t : Nat) : Nat :=
  if R.ble t then cPAlt q R
  else
    cForceNat (cPAlt q t) fun pt =>
      cForceNat (cNatMin d (cPAlt q (t + 1) + d - (q + 1) - pt)) fun delta =>
        if delta.ble 0 then pt
        else cNatMin (q * d - (d - 1) * d) (pt + (R - t) * delta)

def cEllGen (q k R nCard hW loss strat cap0 cap1 cap2 : Nat) (isFan : Bool) (j : Nat) : Nat :=
  cForceNat (k - j) fun t =>
    if R.ble t then cPVal q strat cap0 isFan R
    else
      cForceNat (cPVal q strat cap0 isFan t) fun v0 =>
        cForceNat (if (t + 1).ble R then cNatMax v0 (cPVal q strat cap1 isFan (t + 1) - (nCard - hW)) else v0) fun v1 =>
          if (t + 2).ble R then
            cNatMax v1 (cPVal q strat cap2 isFan (t + 2) + loss + 1 - (q + 1) - (nCard - hW))
          else v1

@[inline] def cEllShiftGen (q k nx lb strat cap2 j : Nat) : Nat :=
  cForceNat (k - j) fun t =>
    cPReg q strat cap2 (t + 2) + lb + 1 - (q + 1) - nx

@[inline] def cBillNested (q loss nCard hW d : Nat) : Nat :=
  cForceNat (cNatMax hW (cNatMax 1 (nCard + d - (q + 1)))) fun h =>
    cForceNat (if loss.beq 0 && nCard.beq (q + 1) then 0 else cPeelSharp q nCard h) fun peel =>
      (h - hW) + h * (d - (loss + 1)) + peel

/-! ### 3. Tier 0A (`112..363`) & Tier 0B (`88..111`): Zero-`k`-Loop Root-Stratified `O(1)` Verifier -/

@[inline] def cCheckLowDepthRS (q k : Nat) : Bool :=
  cForceNat (q / 2) fun dL =>
    ((q + 1) * k + cNatMax (dL * dL + 1) (dL + 2 * q + 2)).ble (q * dL)

def cLowDepthEndRSAux (q kMax : Nat) : Nat → Nat → Nat
  | 0, k => k
  | rem + 1, k =>
    if kMax.blt k then k
    else if cCheckLowDepthRS q k then cLowDepthEndRSAux q kMax rem (k + 1)
    else k

@[inline] def cLowDepthEndRS (q kMax : Nat) : Nat :=
  cLowDepthEndRSAux q kMax kMax 1

def cO1LazyRS (useLin : Bool) (q k d a : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _, _, ok1, ok2 => ok1 && ok2
  | rem + 1, t0, curMax, sumM, sumP, ok1, ok2 =>
    cForceNat (t0 - 1) fun s =>
      let raw := if useLin then cDpLinPAlt q d a s else cDpRaw q d a (q + 1 - d) 1 q q false s
      cForceNat (cNatMax curMax raw) fun m =>
        cForceNat (sumM + m) fun sM =>
          cForceNat (sumP + cPAlt q s) fun sP =>
            cForceBool (ok1 ||
              (2 * q * q * t0 * (sP + t0 * (d * d + 1)) +
                q * t0 * (q + 1) * k * (2 * q + k + 1) +
                2 * (q + 1) * (q + 1) * k * k).blt (2 * q * q * t0 * sM)) fun ok1' =>
              cForceBool (ok2 ||
                (2 * q * (sP + t0 * (d + q + 2)) +
                  (q + 1) * k * (6 * q + k + 1)).blt (2 * q * sM)) fun ok2' =>
                if ok1' && ok2' then true
                else cO1LazyRS useLin q k d a rem (t0 + 1) m sM sP ok1' ok2'

def cCheckO1LimRS (useLin : Bool) (q k lim d : Nat) : Bool :=
  cForceNat d fun d' =>
    if !(2).ble d' || !d'.ble q then false
    else
      cForceNat (q - k) fun a =>
        cForceNat (if useLin then cDpLinPAlt q d' a 0 else cDpRaw q d' a (q + 1 - d') 1 q q false 0) fun m0 =>
          if !(cNatMax (d' * d' + 3) (d' + 3 * q + 3)).ble m0 then false
          else cO1LazyRS useLin q k d' a lim 1 0 0 0 false false

def cCheckQFastRS (useLin : Bool) (q : Nat) : Bool :=
  cForceNat (q - q / 2 - 2) fun kMax =>
    cForceNat (cLowDepthEndRS q kMax) fun kLo =>
      if kMax.blt kLo then true
      else cCheckO1LimRS useLin q kMax kLo (q / 4 + 1) ||
           cCheckO1LimRS useLin q kMax kLo (q / 3)

/-! ### 4. Coupled Shifted-Box & Precomputed-Leaf Evaluators (Exact Copy of `BiregPAltCerts`) -/

@[inline] def cMaxConcProd (a0 b0 span : Nat) : Nat :=
  if b0.ble a0 then a0 * b0
  else if (a0 + 2 * span).ble b0 then (a0 + span) * (b0 - span)
  else cForceNat (a0 + b0) fun s => (s / 2) * ((s + 1) / 2)

def cBillBoxCoupled (q lb nx d e0 e1 x0 : Nat) : Nat :=
  cForceNat
    (if d.blt (e1 + lb + 1) then
      cForceNat (nx + e1 - x0) fun nHi =>
        cForceNat (cNatMax 1 (nHi + d - (q + 1))) fun hHi =>
          hHi + (cPeelCap q nHi - cPeelCap q (nHi - hHi))
    else 0) fun vA =>
    if (e0 + lb + 1).ble d then
      cForceNat (cNatMin e1 (d - 1 - lb)) fun eB1 =>
        cForceNat (cNatMax vA (d - (e0 + lb))) fun v1 =>
          if (q + 2 + x0).ble (nx + eB1 + d) then
            cForceNat (cNatMax e0 (q + 2 + x0 - (nx + d))) fun eS =>
              cForceNat (nx + eS + d - (q + 1 + x0)) fun aS =>
                cForceNat (d - (eS + lb)) fun bS =>
                  cForceNat (eB1 - eS) fun sp =>
                    cForceNat (cNatMax v1 (cMaxConcProd aS bS sp)) fun v2 =>
                      if (q + x0).blt (nx + eB1) then
                        cForceNat (cNatMax eS (q + 1 + x0 - nx)) fun eP =>
                          cForceNat (nx + eP + d - (q + 1 + x0)) fun aP =>
                            cForceNat (d - (eP + lb) + 1) fun bP1 =>
                              cForceNat (eB1 - eP) fun spP =>
                                cNatMax v2 (cMaxConcProd aP bP1 spP - (d - 1))
                      else v2
          else v1
    else vA

def cBillPlusXBox (q lb nx d e0 e1 x0 x1 : Nat) : Nat :=
  cForceNat (cBillBoxCoupled q lb nx d e0 e1 x0 + x0) fun c1 =>
    if (nx + e0 + d).ble (q + 1 + x1) then
      cForceNat (1 + (d - (e0 + lb + 1)) + x1) fun c2a =>
        cForceNat (cNatMax (d + nx - 1 - lb) (1 + x1)) fun c2b =>
          cNatMax c1 (cNatMin c2a c2b)
    else c1

def cBestSubWith (base : Nat) (tbl : List (Nat × List Nat)) : Nat :=
  tbl.foldl (fun best pair =>
    match pair.2 with
    | [] => best
    | m :: _ => cNatMax best (m - pair.1)) base

def cEvalShiftedFwd (q k nx lb strat cap2 ckPrefix : Nat) (useP0 sameAB : Bool) :
    Nat → Nat → List (Nat × List Nat) → List (Nat × List Nat) → Nat → Nat × Nat
  | 0, _, _, _, acc => (acc, 0)
  | rem + 1, j, tblA, tblB, acc =>
    cForceNat (cEllShiftGen q k nx lb strat cap2 j) fun es =>
      cForceNat (cBestSubWith es tblA) fun ba =>
        cForceNat (if sameAB then ba + ba else ba + cBestSubWith es tblB) fun fj =>
          cForceNat (if useP0 then q + 1 else cDPMin q ckPrefix j) fun dPj =>
            cForceNat (acc + dPj * fj) fun acc' =>
              match rem with
              | 0 => (acc', fj)
              | _ + 1 =>
                cForceTailTbl tblA fun tblA' =>
                  cForceNat (j + 1) fun j' =>
                    if sameAB then
                      cEvalShiftedFwd q k nx lb strat cap2 ckPrefix useP0 true rem j' tblA' tblA' acc'
                    else
                      cForceTailTbl tblB fun tblB' =>
                        cEvalShiftedFwd q k nx lb strat cap2 ckPrefix useP0 false rem j' tblA' tblB' acc'

def cCheckShiftedBox (q k b nx pk lb strat cap2 ckPrefix e0 e1 x0 x1 xEval : Nat)
    (useP0 sameAB : Bool) (dpA dpB : List (Nat × List Nat)) : Bool :=
  if (pk + cBillPlusXBox q lb nx b e0 e1 x0 x1).ble (q * b) then true
  else
    cForcePairSpine (dpA.map (fun p => (cBillPlusXBox q lb nx p.1 e0 e1 x0 x1, p.2))) fun tblA =>
      let res :=
        if sameAB then cEvalShiftedFwd q k nx lb strat cap2 ckPrefix useP0 true k 1 tblA tblA 0
        else
          cForcePairSpine (dpB.map (fun p => (cBillPlusXBox q lb nx p.1 e0 e1 x0 x1, p.2))) fun tblB =>
            cEvalShiftedFwd q k nx lb strat cap2 ckPrefix useP0 false k 1 tblA tblB 0
      match res with
      | (acc, fk) =>
        cForceNat acc fun acc' =>
          cForceNat fk fun fk' =>
            (pk * (pk - 1)).blt (acc' + xEval * (fk' + xEval + 1))

def cEvalLeafPrecompFwd (q k b nCard loss strat cap0 cap1 cap2 ckPrefix : Nat)
    (useP0 sameAB : Bool) :
    Nat → Nat → List (Nat × List Nat) → List (Nat × List Nat) → Nat → Nat × Nat
  | 0, _, _, _, acc => (acc, 0)
  | rem + 1, j, tblA, tblB, acc =>
    cForceNat (cBestSubWith (cEllGen q k (q - b) nCard 0 loss strat cap0 cap1 cap2 false j) tblA) fun ga =>
      cForceNat (if sameAB then ga + ga
                 else ga + cBestSubWith (cEllGen q k b nCard 0 loss strat cap0 cap1 cap2 false j) tblB) fun gj =>
        cForceNat (if useP0 then q + 1 else cDPMin q ckPrefix j) fun dPj =>
          cForceNat (acc + dPj * gj) fun acc' =>
            match rem with
            | 0 => (acc', gj)
            | _ + 1 =>
              cForceTailTbl tblA fun tblA' =>
                cForceNat (j + 1) fun j' =>
                  if sameAB then
                    cEvalLeafPrecompFwd q k b nCard loss strat cap0 cap1 cap2 ckPrefix useP0 true rem j' tblA' tblA' acc'
                  else
                    cForceTailTbl tblB fun tblB' =>
                      cEvalLeafPrecompFwd q k b nCard loss strat cap0 cap1 cap2 ckPrefix useP0 false rem j' tblA' tblB' acc'

def cCheckLeafPrecomp (q k b nx pk lb strat cap0 cap1 cap2 ckPrefix e xPrime xLo : Nat)
    (useP0 sameAB : Bool) (dpA dpB : List (Nat × List Nat)) : Bool :=
  cForceNat (nx + e - xPrime) fun nCard =>
    cForceNat (e + lb) fun loss =>
      cForcePairSpine (dpA.map (fun p => (cBillNested q loss nCard 0 p.1, p.2))) fun tblA =>
        let res :=
          if sameAB then cEvalLeafPrecompFwd q k b nCard loss strat cap0 cap1 cap2 ckPrefix useP0 true k 1 tblA tblA 0
          else
            cForcePairSpine (dpB.map (fun p => (cBillNested q loss nCard 0 p.1, p.2))) fun tblB =>
              cEvalLeafPrecompFwd q k b nCard loss strat cap0 cap1 cap2 ckPrefix useP0 false k 1 tblA tblB 0
        match res with
        | (acc, gk) =>
          cForceNat acc fun acc' =>
            cForceNat gk fun gk' =>
              cForceNat (pk + xLo) fun u0 =>
                cForceNat (pk + xPrime) fun u1 =>
                  (u0 * (u0 - 1)).blt (acc' + xLo * gk') &&
                  (u1 * (u1 - 1)).blt (acc' + xPrime * gk')

/-! ### 5. Exact Singleton Leaf Verifier (With Sound `min_{1 ≤ j ≤ k-1}` Fan Boost!) -/

def cMaxLists : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => cNatMax x y :: cMaxLists xs ys

def cSubList (bl : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x - bl) :: cSubList bl xs

def cZeros : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: cZeros n

def cAllDsValid (q nCard hW : Nat) : List Nat → Bool
  | [] => true
  | d :: ds =>
    (2).ble d && d.ble q &&
    (cNatMax hW (cNatMax 1 (nCard + d - (q + 1)))).ble nCard &&
    cAllDsValid q nCard hW ds

def cDeltaList (q k R nCard hW loss strat cap0 cap1 : Nat) (isFan : Bool) :
    List Nat → List Nat → List Nat
  | [], acc => acc
  | d :: ds, acc =>
    cForceNat (cNatMax hW (cNatMax 1 (nCard + d - (q + 1)))) fun h =>
      cForceNat (cBillNested q loss nCard hW d) fun bl =>
        let row := cSubList bl (cDpMonoList q d R (nCard - h) strat cap0 cap1 isFan k)
        cDeltaList q k R nCard hW loss strat cap0 cap1 isFan ds (cMaxLists acc row)

def cSReachNested (q R nCard hW loss : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc =>
    cForceNat (cDpIter q d R 0 0 - cBillNested q loss nCard hW d) fun v =>
      cSReachNested q R nCard hW loss ds (cNatMax acc v)

def cAccumSum (q k b nCard hW loss strat cap0 cap1 cap2 ckPrefix : Nat) (useP0 sameAB : Bool) :
    Nat → Nat → List Nat → List Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, acc, gk => (acc, gk)
  | rem + 1, j, da, db, acc, _ =>
    let daV := match da with | [] => 0 | x :: _ => x
    let dbV := match db with | [] => 0 | x :: _ => x
    let daT := match da with | [] => [] | _ :: xs => xs
    let dbT := match db with | [] => [] | _ :: xs => xs
    cForceNat (if useP0 then q + 1 else cDPMin q ckPrefix j) fun dPj =>
      cForceNat (cNatMax (cEllGen q k (q - b) nCard hW loss strat cap0 cap1 cap2 false j) daV) fun ga =>
        cForceNat (if sameAB then ga + ga
                   else ga + cNatMax (cEllGen q k b nCard hW loss strat cap0 cap1 cap2 false j) dbV) fun gj =>
          cForceNat (acc + dPj * gj) fun acc' =>
            cAccumSum q k b nCard hW loss strat cap0 cap1 cap2 ckPrefix useP0 sameAB rem (j + 1) daT dbT acc' gj

def cMinBoostDiff (q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 : Nat) (sameAB : Bool) :
    Nat → Nat → List Nat → List Nat → List Nat → List Nat → Nat → Bool → Nat
  | 0, _, _, _, _, _, cur, _ => cur
  | rem + 1, j, da, db, daf, dbf, cur, isFirst =>
    let daV := match da with | [] => 0 | x :: _ => x
    let dbV := match db with | [] => 0 | x :: _ => x
    let dafV := match daf with | [] => 0 | x :: _ => x
    let dbfV := match dbf with | [] => 0 | x :: _ => x
    let daT := match da with | [] => [] | _ :: xs => xs
    let dbT := match db with | [] => [] | _ :: xs => xs
    let dafT := match daf with | [] => [] | _ :: xs => xs
    let dbfT := match dbf with | [] => [] | _ :: xs => xs
    cForceNat (cNatMax (cEllGen q k (q - b) nCard hW loss strat cap0 cap1 cap2 false j) daV) fun ga =>
      cForceNat (if sameAB then ga + ga
                 else ga + cNatMax (cEllGen q k b nCard hW loss strat cap0 cap1 cap2 false j) dbV) fun gj =>
        cForceNat (cNatMax (cEllGen q k (q - b) nCard hW loss strat cf0 cf1 cf2 true j) dafV) fun gfa =>
          cForceNat (if sameAB then gfa + gfa
                     else gfa + cNatMax (cEllGen q k b nCard hW loss strat cf0 cf1 cf2 true j) dbfV) fun gfj =>
            cForceNat (gfj - gj) fun df =>
              cForceNat (if isFirst then df else cNatMin cur df) fun cur' =>
                cMinBoostDiff q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 sameAB
                  rem (j + 1) daT dbT dafT dbfT cur' false

def cCheckPointEval (q k pk nCard hW loss strat cap0 cap1 cap2 ckPrefix xLo xHi b : Nat)
    (useP0 useBoost : Bool) (ckBoost dropBoost : Nat) (ds : List Nat) (da db : List Nat) : Bool :=
  cForceBool ((q - b).beq b) fun sameAB =>
    match cAccumSum q k b nCard hW loss strat cap0 cap1 cap2 ckPrefix useP0 sameAB k 1 da db 0 0 with
    | (lhs, gk) =>
      cForceNat lhs fun lhs' =>
        cForceNat gk fun gk' =>
          cForceNat (if useBoost && (0).blt ckBoost && (2).ble k then
              cForceNat (cap0 - dropBoost) fun cf0 =>
                cForceNat (if cap1.beq q then q else cap1 - dropBoost) fun cf1 =>
                  cForceNat (if cap2.beq q then q else cap2 - dropBoost) fun cf2 =>
                    cForceNatList (cDeltaList q k (q - b) nCard hW loss strat cf0 cf1 true ds (cZeros k)).reverse fun daf =>
                      if sameAB then
                        ckBoost * (q + 1) *
                          cMinBoostDiff q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 true (k - 1) 1 da da daf daf 0 true
                      else
                        cForceNatList (cDeltaList q k b nCard hW loss strat cf0 cf1 true ds (cZeros k)).reverse fun dbf =>
                          ckBoost * (q + 1) *
                            cMinBoostDiff q k b nCard hW loss strat cap0 cap1 cap2 cf0 cf1 cf2 false (k - 1) 1 da db daf dbf 0 true
            else 0) fun boost =>
            cForceNat (if hW.beq 0 then 0 else
                cForceNat (cSReachNested q (q - b) nCard hW loss ds 0) fun sA =>
                  cForceNat (if sameAB then sA else cSReachNested q b nCard hW loss ds 0) fun sB =>
                    hW * (sA + sB)) fun stot =>
              cForceNat (pk + xLo + hW) fun u0 =>
                cForceNat (pk + xHi + hW) fun u1 =>
                  (u0 * (u0 - 1)).blt (lhs' + boost + xLo * gk' + stot) &&
                  (u1 * (u1 - 1)).blt (lhs' + boost + xHi * gk' + stot)

def cCheckPointWith (q k pk lb strat cap0 cap1 cap2 ckPrefix e nCard xLo xHi hW b : Nat)
    (useP0 useBoost : Bool) (ckBoost dropBoost : Nat) (ds : List Nat) : Bool :=
  hW.ble nCard &&
  (hW.beq 0 || nCard.ble (q + 1) || (nCard.beq (q + 2) && (2).ble hW)) &&
  (1).ble b && b.blt q && cAllDsValid q nCard hW ds &&
  cForceNat (e + lb) fun loss =>
    cForceNatList (cDeltaList q k (q - b) nCard hW loss strat cap0 cap1 false ds (cZeros k)).reverse fun da =>
      if (q - b).beq b then
        cCheckPointEval q k pk nCard hW loss strat cap0 cap1 cap2 ckPrefix xLo xHi b useP0 useBoost ckBoost dropBoost ds da da
      else
        cForceNatList (cDeltaList q k b nCard hW loss strat cap0 cap1 false ds (cZeros k)).reverse fun db =>
          cCheckPointEval q k pk nCard hW loss strat cap0 cap1 cap2 ckPrefix xLo xHi b useP0 useBoost ckBoost dropBoost ds da db

/-! ### 6. Tier 1 (`30..87` even, `33..87` odd): Pure-`P_alt` `D(D+1)` Verifier -/

def cTier1Strat (q : Nat) : Nat :=
  if (q % 2).beq 1 then 0 else if (36).ble q then 1 else 2

def cTier1KMax (q : Nat) : Nat :=
  if (q % 2).beq 0 && (36).ble q then q / 2 - 2 else q / 2 - 1

def cRectDsT1 (q : Nat) : List Nat :=
  if (46).ble q then [q / 4 + 1, q / 3 + 1]
  else [q / 4 + 1, q / 3 + 1, (2 * q) / 3]

/-- Per-`q` minimal hint table for Tier 1 (`(k, e, nCard, hW, b, ds)`). -/
def tier1HintsFor (q : Nat) : List (Nat × Nat × Nat × Nat × Nat × List Nat) :=
  match q with
  | 30 => [
    (14, 0, 30, 6, 15, [6, 7]),
    (14, 1, 31, 8, 15, [7, 8]),
    (14, 2, 32, 8, 15, [7]),
    (13, 0, 31, 4, 15, [7]),
    (12, 0, 31, 5, 11, [5, 9]),
    (12, 1, 32, 6, 11, [4, 9]),
    (12, 2, 33, 0, 11, [4, 8]),
    (11, 0, 31, 6, 15, [7]),
    (11, 1, 32, 6, 15, [7]),
    (11, 2, 33, 0, 15, [7])
  ]
  | 32 => [
    (15, 0, 32, 7, 16, [8]),
    (15, 1, 33, 7, 16, [6, 7]),
    (15, 2, 34, 4, 16, [8]),
    (14, 0, 33, 0, 16, [8]),
    (13, 0, 33, 7, 16, [6, 7]),
    (13, 1, 34, 8, 16, [6, 7]),
    (13, 2, 35, 0, 13, [5, 9]),
    (12, 0, 33, 3, 16, [7]),
    (12, 1, 34, 3, 16, [7]),
    (12, 2, 35, 0, 16, [7]),
    (11, 0, 33, 0, 16, [7]),
    (11, 1, 34, 0, 16, [7])
  ]
  | 33 => [
    (15, 0, 34, 3, 16, [8]),
    (14, 0, 34, 6, 13, [5, 7, 9]),
    (14, 1, 35, 8, 13, [6, 9]),
    (14, 2, 36, 0, 13, [5, 9]),
    (13, 0, 34, 6, 16, [8]),
    (13, 1, 35, 6, 16, [8]),
    (13, 2, 36, 0, 16, [7]),
    (12, 0, 34, 0, 16, [7]),
    (12, 1, 35, 0, 16, [7])
  ]
  | 34 => [
    (16, 0, 34, 3, 17, [8]),
    (16, 1, 35, 6, 17, [8]),
    (14, 0, 35, 7, 17, [6, 7]),
    (14, 1, 36, 9, 17, [8]),
    (14, 2, 37, 0, 17, [7, 8]),
    (13, 0, 35, 0, 17, [8]),
    (13, 1, 36, 0, 17, [8])
  ]
  | 35 => [
    (15, 0, 36, 4, 14, [6, 10]),
    (15, 1, 37, 4, 14, [6, 10]),
    (15, 2, 38, 0, 15, [6, 9]),
    (14, 0, 36, 2, 17, [8]),
    (14, 1, 37, 2, 17, [8])
  ]
  | 36 => [
    (16, 0, 37, 8, 18, [7, 9]),
    (16, 1, 38, 9, 18, [7, 8]),
    (16, 2, 39, 0, 15, [7, 10]),
    (15, 0, 37, 5, 18, [8]),
    (15, 1, 38, 5, 18, [8]),
    (15, 2, 39, 0, 18, [8]),
    (14, 0, 37, 0, 18, [8]),
    (14, 1, 38, 0, 18, [8])
  ]
  | 37 => [
    (16, 0, 38, 6, 18, [9]),
    (16, 1, 39, 6, 18, [9]),
    (16, 2, 40, 0, 18, [8]),
    (15, 0, 38, 0, 18, [8]),
    (15, 1, 39, 0, 18, [8])
  ]
  | 38 => [
    (17, 0, 39, 8, 19, [9]),
    (17, 1, 40, 8, 19, [9]),
    (17, 2, 41, 0, 19, [9]),
    (16, 0, 39, 0, 19, [9]),
    (16, 1, 40, 0, 19, [9])
  ]
  | 39 => [
    (17, 0, 40, 0, 19, [9]),
    (17, 1, 41, 0, 19, [9])
  ]
  | 40 => [
    (18, 0, 41, 3, 20, [9]),
    (18, 1, 42, 3, 20, [9]),
    (18, 2, 43, 0, 20, [9]),
    (17, 0, 41, 0, 20, [8]),
    (17, 1, 42, 0, 20, [8])
  ]
  | 41 => [
    (18, 0, 42, 0, 20, [9]),
    (18, 1, 43, 0, 20, [9])
  ]
  | 42 => [
    (19, 0, 43, 0, 21, [9]),
    (19, 1, 44, 0, 21, [9])
  ]
  | _ => []

def lookupT1Hint (k e nCard : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × List Nat) → Option (Nat × Nat × List Nat)
  | [] => none
  | (k', e', n', hW, b, ds) :: rest =>
    if k'.beq k && e'.beq e && n'.beq nCard then some (hW, b, ds)
    else lookupT1Hint k e nCard rest

def cCheckT1Leaf (q k b nx pk lb strat e xPrime : Nat) (sameAB : Bool)
    (dpA dpB : List (Nat × List Nat))
    (hints : List (Nat × Nat × Nat × Nat × Nat × List Nat)) : Bool :=
  cForceNat (nx + e - xPrime) fun nCard =>
    cForceNat (if nCard.beq q then xPrime - 1 else xPrime) fun xLo =>
      if cCheckLeafPrecomp q k b nx pk lb strat q q q 0 e xPrime xLo true sameAB dpA dpB then true
      else
        match lookupT1Hint k e nCard hints with
        | some (hW, bH, ds) =>
          cCheckPointWith q k pk lb strat q q q 0 e nCard xLo xPrime hW bH true false 0 0 ds
        | none => false

def cBisectT1 (q k b nx pk lb strat : Nat) (sameAB : Bool)
    (dpA dpB : List (Nat × List Nat))
    (hints : List (Nat × Nat × Nat × Nat × Nat × List Nat)) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, e0, e1, x0, x1 =>
    cForceNat (nx + e1 - 1) fun xMax =>
      if xMax.blt x0 then true
      else
        cForceNat (cNatMin x1 xMax) fun x1' =>
          if e1.blt e0 || x1'.blt x0 then true
          else if cCheckShiftedBox q k b nx pk lb strat q 0 e0 e1 x0 x1' 0 true sameAB dpA dpB then true
          else if e0.beq e1 && x0.beq x1' then
            cCheckT1Leaf q k b nx pk lb strat e0 x0 sameAB dpA dpB hints
          else if e0.blt e1 then
            cForceNat ((e0 + e1) / 2) fun em =>
              cBisectT1 q k b nx pk lb strat sameAB dpA dpB hints fuel e0 em x0 x1' &&
              cBisectT1 q k b nx pk lb strat sameAB dpA dpB hints fuel (em + 1) e1 x0 x1'
          else if x0.beq 0 && (2).ble x1' then
            cBisectT1 q k b nx pk lb strat sameAB dpA dpB hints fuel e0 e1 0 0 &&
            cBisectT1 q k b nx pk lb strat sameAB dpA dpB hints fuel e0 e1 1 x1'
          else
            cForceNat ((x0 + x1') / 2) fun xm =>
              cBisectT1 q k b nx pk lb strat sameAB dpA dpB hints fuel e0 e1 x0 xm &&
              cBisectT1 q k b nx pk lb strat sameAB dpA dpB hints fuel e0 e1 (xm + 1) x1'

def cCheckT1K (q k b strat : Nat) (sameAB : Bool)
    (dpA dpB : List (Nat × List Nat))
    (hints : List (Nat × Nat × Nat × Nat × Nat × List Nat)) : Bool :=
  cForceNat (if strat.beq 0 then (if k.beq (b - 1) then 1 else 0)
    else if strat.beq 1 then 0
    else (if k.beq (b - 2) then 1 else 0)) fun lb =>
    cForceNat (if strat.beq 2 && k.beq (b - 1) then q else q + 1) fun nx =>
      if lb.beq 0 && nx.beq (q + 1) && cCheckLowDepthRS q k then true
      else
        cForceNat ((q + 1) * k) fun pk =>
          cForceNat (q - 1 - lb) fun eHi =>
            cBisectT1 q k b nx pk lb strat sameAB dpA dpB hints 18 0 eHi 0 (nx + eHi - 1)

def cCheckT1KDown (q b strat : Nat) (sameAB : Bool)
    (hints : List (Nat × Nat × Nat × Nat × Nat × List Nat)) :
    Nat → List (Nat × List Nat) → List (Nat × List Nat) → Bool
  | 0, _, _ => true
  | k + 1, dpA, dpB =>
    cCheckT1K q (k + 1) b strat sameAB dpA dpB hints &&
    match k with
    | 0 => true
    | _ + 1 =>
      cForceTailTbl dpA fun dpA' =>
        if sameAB then cCheckT1KDown q b strat true hints k dpA' dpA'
        else cForceTailTbl dpB fun dpB' => cCheckT1KDown q b strat false hints k dpA' dpB'

def cCheckTier1Q (q : Nat) : Bool :=
  cForceNat (q / 2) fun b =>
    cForceNat (cTier1Strat q) fun strat =>
      cForceNat (cTier1KMax q) fun kMax =>
        cForceBool ((q - b).beq b) fun sameAB =>
          cForceNatList (cRectDsT1 q) fun ds =>
            let hints := tier1HintsFor q
            cForceTbl (ds.map (fun d => (d, (cDpMonoList q d (q - b) (q + 1 - d) strat q q false kMax).reverse))) fun dpA =>
              if sameAB then
                cCheckT1KDown q b strat true hints kMax dpA dpA
              else
                cForceTbl (ds.map (fun d => (d, (cDpMonoList q d b (q + 1 - d) strat q q false kMax).reverse))) fun dpB =>
                  cCheckT1KDown q b strat false hints kMax dpA dpB

/-! ### 7. Tier 2 (`9..31` odd, `10..28` even): Full Fan-Budget Induction Verifier -/

def cTier2Strat (q : Nat) : Nat :=
  if (q % 2).beq 1 then 0 else if q.beq 10 then 1 else 2

def cTier2KMax (q : Nat) : Nat :=
  if q.beq 10 then 3 else q / 2 - 1

def cDedupDs : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | d :: ds, acc =>
    if acc.any (fun x => x.beq d) then cDedupDs ds acc
    else cDedupDs ds (d :: acc)

def cRectDsT2 (q : Nat) : List Nat :=
  cDedupDs [q / 4 + 1, q / 3 + 1, (2 * q) / 3, cNatMax 2 ((3 * q) / 4)] []

/-- Exact whitelist of the 13 standalone special leaves (ALL have `dcF = dc2F = x = 0`),
discharged by `cert_dual_3line`, `cert_i1_std_*`, `cert_w6d_*`, and `cert_i1_w6d_q16_*`. -/
def cIsSpecialTier2 (q k ck dcF dc2F e nCard : Nat) : Bool :=
  dcF.beq 0 && dc2F.beq 0 &&
  ((q.beq 12 && k.beq 5 && ck.beq 0 && e.beq 1 && nCard.beq 13) ||
   (q.beq 12 && k.beq 5 && ck.beq 1 && e.beq 1 && nCard.beq 13) ||
   (q.beq 14 && k.beq 6 && ck.beq 0 && e.beq 1 && nCard.beq 15) ||
   (q.beq 14 && k.beq 6 && ck.beq 1 && e.beq 0 && nCard.beq 14) ||
   (q.beq 14 && k.beq 6 && ck.beq 1 && e.beq 1 && nCard.beq 15) ||
   (q.beq 16 && k.beq 7 && ck.beq 1 && e.beq 0 && nCard.beq 16) ||
   (q.beq 16 && k.beq 7 && ck.beq 1 && e.beq 1 && nCard.beq 17) ||
   (q.beq 16 && k.beq 7 && ck.beq 2 && e.beq 1 && nCard.beq 17) ||
   (q.beq 18 && k.beq 8 && ck.beq 1 && e.beq 1 && nCard.beq 19) ||
   (q.beq 18 && k.beq 8 && ck.beq 2 && e.beq 1 && nCard.beq 19) ||
   (q.beq 19 && k.beq 7 && ck.beq 1 && e.beq 0 && nCard.beq 20) ||
   (q.beq 20 && k.beq 9 && ck.beq 2 && e.beq 1 && nCard.beq 21) ||
   (q.beq 21 && k.beq 8 && ck.beq 2 && e.beq 0 && nCard.beq 22))

/-- Per-`q` minimal hint table for Tier 2:
`(k, ck, dcF, dc2F, e, nCard, hW, b, ds, ubFlag, caseAFlag)`.
`caseAFlag = 1` is permitted ONLY on `W4_even`, `q ≤ 24`, `k = b - 1`, `dcF = dc2F = x = 0`, `e ≤ 1`! -/
def tier2HintsFor (q : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat × Nat) :=
  match q with
  | 9 => [
    (3, 0, 0, 0, 0, 10, 0, 2, [4], 0, 0),
    (3, 0, 0, 0, 7, 17, 0, 4, [7], 0, 0),
    (3, 0, 0, 1, 6, 16, 0, 4, [7], 0, 0),
    (3, 0, 1, 0, 7, 16, 0, 4, [7], 0, 0),
    (3, 1, 0, 0, 0, 10, 3, 4, [2], 0, 0),
    (3, 1, 0, 0, 1, 11, 0, 3, [3], 0, 0),
    (3, 1, 0, 0, 3, 13, 0, 4, [5], 0, 0),
    (3, 1, 0, 0, 6, 16, 0, 4, [7], 0, 0),
    (3, 1, 0, 0, 7, 17, 0, 4, [7], 0, 0),
    (3, 1, 0, 0, 7, 16, 0, 4, [7], 0, 0),
    (2, 0, 0, 0, 0, 10, 0, 2, [3], 0, 0),
    (2, 0, 0, 0, 1, 11, 0, 2, [3], 0, 0),
    (2, 0, 0, 0, 7, 17, 0, 4, [7], 0, 0),
    (2, 0, 0, 0, 8, 18, 0, 4, [7], 0, 0),
    (2, 0, 0, 0, 8, 17, 0, 4, [7], 0, 0),
    (2, 0, 0, 1, 7, 17, 0, 4, [7], 0, 0),
    (2, 0, 1, 0, 8, 17, 0, 4, [7], 0, 0),
    (2, 1, 0, 0, 7, 17, 0, 4, [7], 0, 0),
    (2, 1, 0, 0, 8, 18, 0, 4, [7], 0, 0),
    (2, 1, 0, 0, 8, 17, 0, 4, [7], 0, 0)
  ]
  | 10 => [
    (3, 0, 0, 0, 0, 11, 2, 2, [4], 0, 0),
    (3, 0, 0, 0, 0, 10, 1, 5, [3], 0, 0),
    (3, 0, 0, 0, 1, 12, 4, 2, [4], 0, 0),
    (3, 0, 0, 0, 1, 11, 3, 5, [3], 0, 0),
    (3, 0, 0, 0, 2, 13, 0, 2, [3], 0, 0),
    (3, 0, 0, 0, 9, 20, 0, 5, [8], 0, 0),
    (3, 0, 0, 1, 0, 11, 3, 5, [3], 0, 0),
    (3, 0, 1, 0, 0, 10, 0, 2, [4], 0, 0),
    (3, 0, 1, 0, 1, 11, 0, 2, [4], 0, 0),
    (3, 0, 1, 0, 2, 12, 2, 5, [3], 0, 0),
    (3, 0, 1, 0, 9, 19, 0, 5, [8], 0, 0),
    (3, 1, 0, 0, 0, 11, 3, 2, [4], 1, 0),
    (3, 1, 0, 0, 0, 10, 0, 2, [4], 0, 0),
    (3, 1, 0, 0, 1, 12, 4, 4, [3], 1, 0),
    (3, 1, 0, 0, 1, 11, 0, 2, [4], 0, 0),
    (3, 1, 0, 0, 2, 13, 0, 2, [4], 0, 0),
    (3, 1, 0, 0, 2, 12, 2, 5, [3], 0, 0),
    (3, 1, 0, 0, 3, 14, 0, 4, [4], 0, 0),
    (3, 1, 0, 0, 8, 19, 0, 5, [8], 0, 0),
    (3, 1, 0, 0, 9, 20, 0, 5, [8], 0, 0),
    (3, 1, 0, 0, 9, 19, 0, 5, [8], 0, 0),
    (3, 1, 0, 1, 0, 11, 4, 5, [2], 0, 0),
    (3, 1, 0, 1, 8, 19, 0, 5, [8], 0, 0),
    (3, 1, 1, 0, 0, 10, 2, 5, [3], 0, 0),
    (3, 1, 1, 0, 1, 11, 4, 5, [2], 0, 0),
    (3, 1, 1, 0, 9, 19, 0, 5, [8], 0, 0)
  ]
  | 11 => [
    (4, 0, 0, 0, 0, 12, 0, 3, [4], 0, 0),
    (4, 1, 0, 0, 0, 12, 4, 4, [2, 4], 0, 0),
    (4, 1, 0, 0, 1, 13, 2, 5, [3], 0, 0),
    (4, 1, 0, 0, 3, 15, 0, 5, [5], 0, 0),
    (4, 1, 0, 0, 4, 16, 0, 5, [5], 0, 0),
    (4, 2, 0, 0, 0, 12, 3, 3, [4], 0, 0),
    (4, 2, 0, 0, 4, 16, 0, 5, [5], 0, 0),
    (3, 0, 0, 0, 0, 12, 0, 2, [4], 0, 0),
    (3, 0, 0, 0, 1, 13, 0, 2, [4], 0, 0),
    (3, 0, 0, 0, 1, 12, 0, 3, [4], 0, 0),
    (3, 0, 1, 0, 0, 11, 0, 3, [3], 0, 0),
    (3, 0, 1, 0, 1, 12, 0, 2, [4], 0, 0),
    (3, 1, 0, 0, 0, 12, 0, 2, [4], 0, 0),
    (3, 1, 0, 0, 0, 11, 0, 3, [4], 0, 0),
    (3, 1, 0, 0, 1, 13, 0, 2, [4], 0, 0),
    (3, 1, 0, 0, 1, 12, 0, 2, [4], 0, 0),
    (3, 1, 0, 0, 2, 14, 0, 2, [3], 0, 0),
    (3, 1, 0, 1, 0, 12, 0, 3, [4], 0, 0),
    (3, 1, 1, 0, 1, 12, 0, 3, [4], 0, 0)
  ]
  | 12 => [
    (5, 0, 0, 0, 0, 12, 2, 6, [3], 0, 1),
    (5, 0, 0, 0, 2, 14, 3, 6, [3], 0, 0),
    (5, 0, 0, 0, 2, 13, 1, 6, [4], 0, 0),
    (5, 0, 1, 0, 0, 11, 2, 6, [4], 0, 0),
    (5, 0, 1, 0, 1, 12, 3, 6, [3], 0, 0),
    (5, 0, 1, 0, 2, 13, 4, 6, [3], 0, 0),
    (5, 1, 0, 0, 0, 12, 3, 5, [3, 4], 1, 1),
    (5, 1, 0, 0, 0, 11, 1, 6, [4], 0, 0),
    (5, 1, 0, 0, 1, 12, 3, 6, [2, 4], 0, 0),
    (5, 1, 0, 0, 2, 14, 5, 6, [3], 0, 0),
    (5, 1, 0, 0, 2, 13, 4, 6, [3], 0, 0),
    (5, 1, 0, 0, 3, 15, 0, 5, [4], 0, 0),
    (5, 1, 0, 0, 6, 18, 0, 6, [6], 0, 0),
    (5, 1, 0, 1, 0, 12, 1, 6, [4], 0, 0),
    (5, 1, 0, 1, 1, 13, 1, 6, [4], 0, 0),
    (5, 1, 1, 0, 1, 12, 1, 6, [4], 0, 0),
    (5, 1, 1, 0, 2, 13, 1, 6, [4], 0, 0),
    (5, 2, 0, 0, 0, 12, 1, 4, [4], 1, 0),
    (5, 2, 0, 0, 1, 13, 3, 6, [2, 3], 1, 0),
    (5, 2, 0, 0, 1, 12, 2, 6, [4], 0, 0),
    (5, 2, 0, 0, 2, 14, 4, 6, [3], 0, 0),
    (5, 2, 0, 0, 2, 13, 2, 6, [4], 0, 0),
    (4, 0, 0, 0, 0, 13, 1, 6, [3], 0, 0),
    (4, 1, 0, 0, 0, 13, 1, 3, [5], 0, 0),
    (4, 1, 0, 0, 1, 14, 0, 6, [3], 0, 0),
    (4, 2, 0, 0, 0, 13, 4, 6, [3], 0, 0),
    (3, 0, 0, 0, 0, 13, 3, 6, [3], 0, 0),
    (3, 0, 0, 0, 1, 14, 3, 6, [3], 0, 0),
    (3, 0, 0, 0, 2, 15, 0, 6, [3], 0, 0),
    (3, 1, 0, 0, 0, 13, 0, 2, [4], 0, 0),
    (3, 1, 0, 0, 1, 14, 0, 2, [4], 0, 0),
    (3, 1, 0, 0, 2, 15, 0, 4, [3], 0, 0)
  ]
  | 13 => [
    (5, 0, 0, 0, 0, 14, 2, 6, [4], 0, 0),
    (5, 1, 0, 0, 0, 14, 4, 5, [2, 3, 4], 0, 0),
    (5, 1, 0, 0, 1, 15, 3, 6, [3], 0, 0),
    (5, 2, 0, 0, 0, 14, 4, 6, [2, 4], 0, 0),
    (5, 2, 0, 0, 1, 15, 2, 6, [3], 0, 0),
    (4, 0, 0, 0, 0, 14, 0, 3, [4], 0, 0),
    (4, 0, 0, 0, 1, 15, 0, 3, [4], 0, 0),
    (4, 0, 0, 0, 1, 14, 0, 4, [4], 0, 0),
    (4, 0, 0, 0, 2, 16, 0, 6, [3], 0, 0),
    (4, 0, 1, 0, 0, 13, 0, 3, [4], 0, 0),
    (4, 0, 1, 0, 1, 14, 0, 3, [4], 0, 0),
    (4, 0, 1, 0, 2, 15, 0, 4, [4], 0, 0),
    (4, 1, 0, 0, 0, 14, 5, 3, [4, 5], 0, 0),
    (4, 1, 0, 0, 0, 13, 0, 3, [4], 0, 0),
    (4, 1, 0, 0, 1, 15, 5, 3, [2, 5], 0, 0),
    (4, 1, 0, 0, 1, 14, 0, 3, [5], 0, 0),
    (4, 1, 0, 0, 2, 16, 0, 3, [3, 4], 0, 0),
    (4, 1, 0, 0, 2, 15, 0, 4, [4], 0, 0),
    (4, 1, 0, 1, 0, 14, 0, 3, [4], 0, 0),
    (4, 1, 1, 0, 0, 13, 0, 4, [4], 0, 0),
    (4, 1, 1, 0, 1, 14, 0, 3, [4], 0, 0),
    (4, 2, 0, 0, 0, 14, 3, 3, [5], 0, 0),
    (4, 2, 0, 0, 0, 13, 0, 4, [4], 0, 0),
    (4, 2, 0, 0, 1, 15, 4, 3, [5], 0, 0),
    (4, 2, 0, 0, 1, 14, 0, 3, [4], 0, 0),
    (4, 2, 0, 0, 2, 16, 0, 3, [4], 0, 0),
    (4, 2, 0, 1, 0, 14, 0, 5, [4], 0, 0),
    (4, 2, 1, 0, 1, 14, 0, 5, [4], 0, 0),
    (3, 0, 0, 0, 0, 14, 0, 5, [3], 0, 0),
    (3, 0, 0, 0, 1, 15, 0, 5, [3], 0, 0)
  ]
  | 14 => [
    (6, 0, 0, 0, 0, 14, 2, 7, [4], 0, 1),
    (6, 0, 0, 0, 2, 16, 5, 7, [4], 0, 0),
    (6, 0, 0, 0, 2, 15, 2, 7, [4], 0, 0),
    (6, 0, 1, 0, 0, 13, 2, 7, [3, 4], 0, 0),
    (6, 0, 1, 0, 1, 14, 3, 7, [3, 4], 0, 0),
    (6, 0, 1, 0, 2, 15, 4, 7, [3], 0, 0),
    (6, 1, 0, 0, 0, 13, 1, 7, [4], 0, 0),
    (6, 1, 0, 0, 1, 14, 3, 7, [3, 4], 0, 0),
    (6, 1, 0, 0, 2, 16, 5, 7, [3, 4], 0, 0),
    (6, 1, 0, 0, 2, 15, 5, 7, [4], 0, 0),
    (6, 1, 0, 0, 3, 17, 0, 5, [4, 5], 0, 0),
    (6, 1, 0, 1, 0, 14, 2, 7, [4], 0, 0),
    (6, 1, 0, 1, 1, 15, 2, 7, [4], 0, 0),
    (6, 1, 1, 0, 1, 14, 2, 7, [4], 0, 0),
    (6, 1, 1, 0, 2, 15, 2, 7, [4], 0, 0),
    (6, 2, 0, 0, 0, 14, 3, 7, [3, 4], 1, 0),
    (6, 2, 0, 0, 1, 15, 4, 7, [3, 4], 1, 1),
    (6, 2, 0, 0, 1, 14, 3, 7, [4], 0, 0),
    (6, 2, 0, 0, 2, 16, 5, 7, [3], 0, 0),
    (6, 2, 0, 0, 2, 15, 3, 7, [4], 0, 0),
    (6, 3, 0, 0, 0, 14, 3, 7, [3, 4], 0, 0),
    (6, 3, 0, 0, 1, 15, 3, 7, [4], 1, 0),
    (6, 3, 0, 0, 2, 16, 3, 7, [4], 0, 0),
    (5, 1, 0, 0, 0, 15, 3, 7, [2, 4], 0, 0),
    (5, 1, 0, 0, 1, 16, 2, 7, [3], 0, 0),
    (5, 2, 0, 0, 0, 15, 4, 7, [4], 0, 0),
    (4, 0, 0, 0, 0, 15, 0, 4, [4], 0, 0),
    (4, 0, 0, 0, 1, 16, 4, 7, [3], 0, 0),
    (4, 0, 1, 0, 0, 14, 3, 7, [4], 0, 0),
    (4, 0, 1, 0, 1, 15, 4, 7, [3], 0, 0),
    (4, 1, 0, 0, 0, 15, 0, 3, [5], 0, 0),
    (4, 1, 0, 0, 0, 14, 1, 7, [4], 0, 0),
    (4, 1, 0, 0, 1, 16, 0, 3, [5], 0, 0),
    (4, 1, 0, 0, 1, 15, 3, 7, [4], 0, 0),
    (4, 1, 0, 0, 2, 17, 0, 3, [4], 0, 0),
    (4, 1, 0, 1, 0, 15, 2, 7, [4], 0, 0),
    (4, 1, 1, 0, 1, 15, 2, 7, [4], 0, 0),
    (4, 2, 0, 0, 0, 15, 0, 3, [4], 0, 0),
    (4, 2, 0, 0, 1, 16, 0, 3, [4], 0, 0),
    (4, 2, 0, 0, 1, 15, 2, 7, [4], 0, 0),
    (4, 2, 0, 0, 2, 17, 0, 4, [4], 0, 0)
  ]
  | 15 => [
    (6, 0, 0, 0, 0, 16, 1, 7, [4], 0, 0),
    (6, 0, 1, 0, 0, 15, 2, 5, [5], 0, 0),
    (6, 0, 1, 0, 1, 16, 3, 5, [5], 0, 0),
    (6, 1, 0, 0, 0, 16, 5, 5, [2, 4, 5], 0, 0),
    (6, 1, 0, 0, 1, 17, 3, 7, [4], 0, 0),
    (6, 2, 0, 0, 0, 16, 4, 7, [3, 4], 0, 0),
    (6, 2, 0, 0, 1, 17, 2, 7, [4], 0, 0),
    (6, 3, 0, 0, 0, 16, 3, 7, [2, 4], 0, 0),
    (5, 0, 0, 0, 0, 16, 3, 4, [5], 0, 0),
    (5, 0, 0, 0, 1, 17, 4, 4, [5], 0, 0),
    (5, 0, 1, 0, 0, 15, 0, 4, [5], 0, 0),
    (5, 0, 1, 0, 1, 16, 5, 4, [5], 0, 0),
    (5, 0, 1, 0, 2, 17, 0, 4, [5], 0, 0),
    (5, 1, 0, 0, 0, 16, 5, 4, [4, 5], 1, 0),
    (5, 1, 0, 0, 0, 15, 0, 4, [5], 0, 0),
    (5, 1, 0, 0, 1, 17, 6, 5, [2, 4, 5], 0, 0),
    (5, 1, 0, 0, 1, 16, 1, 4, [5], 0, 0),
    (5, 1, 0, 0, 2, 18, 0, 4, [2, 5], 0, 0),
    (5, 1, 0, 0, 2, 17, 0, 4, [5], 0, 0),
    (5, 1, 0, 1, 0, 16, 0, 4, [5], 0, 0),
    (5, 1, 1, 0, 0, 15, 0, 4, [5], 0, 0),
    (5, 1, 1, 0, 1, 16, 0, 4, [5], 0, 0),
    (5, 2, 0, 0, 0, 16, 0, 4, [5], 1, 0),
    (5, 2, 0, 0, 0, 15, 0, 4, [5], 0, 0),
    (5, 2, 0, 0, 1, 17, 6, 4, [2, 5], 0, 0),
    (5, 2, 0, 0, 1, 16, 0, 4, [5], 0, 0),
    (5, 2, 0, 0, 2, 18, 0, 4, [5], 0, 0),
    (5, 2, 0, 1, 0, 16, 0, 4, [5], 0, 0),
    (5, 2, 1, 0, 1, 16, 0, 4, [5], 0, 0),
    (4, 1, 0, 0, 0, 16, 0, 4, [5], 0, 0),
    (4, 1, 0, 0, 1, 17, 0, 4, [5], 0, 0),
    (4, 2, 0, 0, 0, 16, 0, 4, [4], 0, 0),
    (4, 2, 0, 0, 1, 17, 0, 4, [4], 0, 0)
  ]
  | 16 => [
    (7, 0, 0, 0, 0, 16, 1, 6, [3, 5], 0, 0),
    (7, 0, 0, 0, 1, 17, 4, 8, [4], 0, 1),
    (7, 0, 0, 0, 2, 18, 5, 8, [4], 0, 0),
    (7, 0, 1, 0, 0, 15, 3, 8, [4, 5], 0, 0),
    (7, 0, 1, 0, 1, 16, 4, 8, [4, 5], 0, 0),
    (7, 0, 1, 0, 2, 17, 5, 8, [4], 0, 0),
    (7, 1, 0, 0, 1, 16, 4, 8, [5], 0, 0),
    (7, 1, 0, 0, 2, 18, 6, 7, [3, 4, 5], 0, 0),
    (7, 1, 0, 0, 2, 17, 5, 8, [5], 0, 0),
    (7, 1, 0, 1, 0, 16, 1, 8, [5], 0, 0),
    (7, 1, 0, 1, 1, 17, 1, 8, [5], 0, 0),
    (7, 1, 1, 0, 1, 16, 3, 8, [4], 0, 0),
    (7, 1, 1, 0, 2, 17, 3, 8, [4], 0, 0),
    (7, 2, 0, 0, 0, 16, 3, 7, [3, 4, 5], 1, 1),
    (7, 2, 0, 0, 1, 16, 4, 8, [5], 0, 0),
    (7, 2, 0, 0, 2, 18, 5, 8, [3, 4], 0, 0),
    (7, 2, 0, 0, 2, 17, 4, 8, [4], 0, 0),
    (7, 3, 0, 0, 0, 16, 3, 8, [4], 1, 0),
    (7, 3, 0, 0, 1, 17, 4, 8, [2, 4], 1, 0),
    (7, 3, 0, 0, 2, 18, 5, 8, [4], 0, 0),
    (6, 0, 0, 0, 0, 17, 0, 8, [4], 0, 0),
    (6, 1, 0, 0, 0, 17, 4, 8, [3, 4], 0, 0),
    (6, 1, 0, 0, 1, 18, 2, 8, [4], 0, 0),
    (6, 2, 0, 0, 0, 17, 4, 8, [2, 4], 0, 0),
    (6, 2, 0, 0, 1, 18, 0, 8, [4], 0, 0),
    (6, 3, 0, 0, 0, 17, 4, 8, [4], 0, 0),
    (6, 3, 0, 0, 1, 18, 0, 8, [4], 0, 0),
    (5, 0, 0, 0, 0, 17, 3, 8, [4], 0, 0),
    (5, 0, 0, 0, 1, 18, 3, 8, [4], 0, 0),
    (5, 0, 1, 0, 0, 16, 0, 5, [5], 0, 0),
    (5, 0, 1, 0, 1, 17, 5, 8, [4], 0, 0),
    (5, 0, 1, 0, 2, 18, 3, 8, [4], 0, 0),
    (5, 1, 0, 0, 0, 17, 2, 4, [6], 0, 0),
    (5, 1, 0, 0, 0, 16, 1, 8, [4], 0, 0),
    (5, 1, 0, 0, 1, 18, 2, 4, [6], 0, 0),
    (5, 1, 0, 0, 1, 17, 4, 8, [4], 0, 0),
    (5, 1, 0, 0, 2, 19, 0, 5, [5], 0, 0),
    (5, 1, 0, 1, 0, 17, 3, 8, [4], 0, 0),
    (5, 1, 1, 0, 0, 16, 1, 8, [4], 0, 0),
    (5, 1, 1, 0, 1, 17, 3, 8, [4], 0, 0),
    (5, 2, 0, 0, 0, 17, 0, 4, [5], 0, 0),
    (5, 2, 0, 0, 0, 16, 0, 8, [4], 0, 0),
    (5, 2, 0, 0, 1, 18, 0, 4, [5], 0, 0),
    (5, 2, 0, 0, 1, 17, 3, 8, [4], 0, 0),
    (5, 2, 0, 0, 2, 19, 0, 5, [5], 0, 0),
    (5, 2, 0, 1, 0, 17, 0, 8, [4], 0, 0),
    (5, 2, 1, 0, 1, 17, 0, 8, [4], 0, 0),
    (4, 0, 0, 0, 0, 17, 0, 8, [3], 0, 0),
    (4, 0, 0, 0, 1, 18, 0, 8, [3], 0, 0),
    (4, 1, 0, 0, 0, 17, 4, 8, [4], 0, 0),
    (4, 1, 0, 0, 1, 18, 4, 8, [4], 0, 0),
    (4, 2, 0, 0, 0, 17, 2, 8, [4], 0, 0),
    (4, 2, 0, 0, 1, 18, 2, 8, [4], 0, 0)
  ]
  | 17 => [
    (7, 0, 0, 0, 0, 18, 1, 8, [4], 0, 0),
    (7, 1, 0, 0, 0, 18, 5, 8, [4, 5], 0, 0),
    (7, 1, 0, 0, 1, 19, 3, 8, [4], 0, 0),
    (7, 2, 0, 0, 0, 18, 5, 8, [4, 5], 0, 0),
    (7, 2, 0, 0, 1, 19, 3, 8, [4], 0, 0),
    (7, 3, 0, 0, 0, 18, 4, 8, [3, 4], 0, 0),
    (7, 3, 0, 0, 1, 19, 2, 8, [4], 0, 0),
    (6, 0, 0, 0, 0, 18, 5, 5, [6], 0, 0),
    (6, 0, 0, 0, 1, 19, 6, 5, [6], 0, 0),
    (6, 0, 0, 0, 2, 20, 0, 8, [4], 0, 0),
    (6, 0, 1, 0, 0, 17, 0, 5, [2, 6], 0, 0),
    (6, 0, 1, 0, 1, 18, 4, 5, [2, 6], 0, 0),
    (6, 0, 1, 0, 2, 19, 3, 5, [5], 0, 0),
    (6, 1, 0, 0, 0, 18, 6, 5, [2, 5, 6], 1, 0),
    (6, 1, 0, 0, 0, 17, 0, 5, [5], 0, 0),
    (6, 1, 0, 0, 1, 19, 6, 5, [2, 4, 6], 0, 0),
    (6, 1, 0, 0, 1, 18, 2, 5, [6], 0, 0),
    (6, 1, 0, 0, 2, 20, 0, 5, [3, 5], 0, 0),
    (6, 1, 0, 0, 2, 19, 0, 5, [5], 0, 0),
    (6, 1, 0, 1, 0, 18, 0, 5, [6], 0, 0),
    (6, 1, 1, 0, 0, 17, 0, 5, [5], 0, 0),
    (6, 1, 1, 0, 1, 18, 3, 5, [5], 0, 0),
    (6, 1, 1, 0, 2, 19, 0, 5, [5], 0, 0),
    (6, 2, 0, 0, 0, 18, 5, 5, [4, 5], 1, 0),
    (6, 2, 0, 0, 0, 17, 0, 5, [5], 0, 0),
    (6, 2, 0, 0, 1, 19, 6, 5, [2, 4, 6], 0, 0),
    (6, 2, 0, 0, 1, 18, 4, 5, [5], 0, 0),
    (6, 2, 0, 0, 2, 20, 0, 5, [3, 5], 0, 0),
    (6, 2, 0, 0, 2, 19, 0, 5, [5], 0, 0),
    (6, 2, 0, 1, 0, 18, 0, 5, [5], 0, 0),
    (6, 2, 1, 0, 0, 17, 0, 5, [5], 0, 0),
    (6, 2, 1, 0, 1, 18, 0, 5, [5], 0, 0),
    (6, 3, 0, 0, 0, 18, 6, 5, [2, 5, 6], 0, 0),
    (6, 3, 0, 0, 0, 17, 0, 5, [5], 0, 0),
    (6, 3, 0, 0, 1, 19, 4, 5, [2, 5], 0, 0),
    (6, 3, 0, 0, 1, 18, 0, 5, [5], 0, 0),
    (6, 3, 0, 0, 2, 20, 0, 5, [5], 0, 0),
    (6, 3, 0, 1, 0, 18, 0, 6, [5], 0, 0),
    (6, 3, 1, 0, 1, 18, 0, 6, [5], 0, 0),
    (5, 0, 0, 0, 0, 18, 0, 8, [4], 0, 0),
    (5, 0, 0, 0, 1, 19, 0, 8, [4], 0, 0),
    (5, 0, 1, 0, 1, 18, 0, 5, [5], 0, 0),
    (5, 1, 0, 0, 0, 18, 0, 4, [5], 0, 0),
    (5, 1, 0, 0, 1, 19, 0, 4, [5], 0, 0),
    (5, 1, 0, 0, 2, 20, 0, 8, [4], 0, 0),
    (5, 2, 0, 0, 0, 18, 0, 4, [5], 0, 0),
    (5, 2, 0, 0, 1, 19, 0, 4, [5], 0, 0),
    (5, 2, 0, 0, 2, 20, 0, 8, [4], 0, 0)
  ]
  | 18 => [
    (8, 0, 0, 0, 0, 18, 2, 9, [5], 0, 0),
    (8, 0, 0, 0, 1, 19, 3, 9, [5], 0, 1),
    (8, 0, 0, 0, 2, 20, 5, 9, [5], 0, 0),
    (8, 0, 1, 0, 1, 18, 5, 9, [5, 6], 0, 0),
    (8, 0, 1, 0, 2, 19, 5, 9, [4], 0, 0),
    (8, 1, 0, 0, 0, 18, 4, 9, [4, 5], 1, 1),
    (8, 1, 0, 0, 1, 18, 3, 9, [5], 0, 0),
    (8, 1, 0, 0, 2, 20, 6, 9, [3, 5], 1, 0),
    (8, 1, 0, 0, 2, 19, 4, 9, [5], 0, 0),
    (8, 1, 0, 1, 1, 19, 1, 9, [5], 0, 0),
    (8, 1, 1, 0, 1, 18, 2, 9, [5], 0, 0),
    (8, 1, 1, 0, 2, 19, 2, 9, [5], 0, 0),
    (8, 2, 0, 0, 0, 18, 4, 9, [4, 5], 1, 1),
    (8, 2, 0, 0, 1, 18, 3, 9, [5], 0, 0),
    (8, 2, 0, 0, 2, 20, 6, 9, [3, 5], 0, 0),
    (8, 2, 0, 0, 2, 19, 3, 9, [5], 0, 0),
    (8, 3, 0, 0, 0, 18, 3, 9, [3, 5], 1, 0),
    (8, 3, 0, 0, 1, 19, 5, 9, [4, 5], 1, 0),
    (8, 3, 0, 0, 2, 20, 6, 9, [4], 0, 0),
    (8, 4, 0, 0, 0, 18, 3, 9, [3, 5], 0, 0),
    (8, 4, 0, 0, 1, 19, 5, 9, [4, 5], 0, 0),
    (8, 4, 0, 0, 2, 20, 2, 9, [5], 0, 0),
    (7, 1, 0, 0, 0, 19, 5, 9, [5], 0, 0),
    (7, 2, 0, 0, 0, 19, 4, 9, [3, 4], 0, 0),
    (7, 3, 0, 0, 0, 19, 4, 9, [5], 0, 0),
    (6, 0, 0, 0, 0, 19, 4, 9, [4], 0, 0),
    (6, 0, 0, 0, 1, 20, 4, 9, [4], 0, 0),
    (6, 0, 1, 0, 0, 18, 0, 5, [5], 0, 0),
    (6, 0, 1, 0, 1, 19, 0, 5, [6], 0, 0),
    (6, 1, 0, 0, 0, 19, 5, 5, [6], 0, 0),
    (6, 1, 0, 0, 1, 20, 6, 5, [6], 0, 0),
    (6, 1, 0, 0, 1, 19, 3, 9, [5], 0, 0),
    (6, 1, 0, 0, 2, 21, 0, 5, [5], 0, 0),
    (6, 1, 0, 1, 0, 19, 2, 9, [5], 0, 0),
    (6, 1, 1, 0, 0, 18, 1, 9, [4], 0, 0),
    (6, 1, 1, 0, 1, 19, 3, 9, [5], 0, 0),
    (6, 2, 0, 0, 0, 19, 6, 5, [6], 0, 0),
    (6, 2, 0, 0, 1, 20, 7, 5, [6], 0, 0),
    (6, 2, 0, 0, 1, 19, 3, 9, [5], 0, 0),
    (6, 2, 0, 0, 2, 21, 0, 5, [5], 0, 0),
    (6, 2, 0, 1, 0, 19, 1, 9, [5], 0, 0),
    (6, 2, 1, 0, 1, 19, 1, 9, [5], 0, 0),
    (6, 3, 0, 0, 0, 19, 0, 5, [6], 0, 0),
    (6, 3, 0, 0, 1, 20, 0, 5, [6], 0, 0),
    (6, 3, 0, 0, 1, 19, 1, 9, [5], 0, 0),
    (6, 3, 0, 0, 2, 21, 0, 9, [4], 0, 0),
    (5, 1, 0, 0, 0, 19, 0, 5, [5], 0, 0),
    (5, 1, 0, 0, 1, 20, 5, 9, [4], 0, 0),
    (5, 2, 0, 0, 0, 19, 4, 9, [4], 0, 0),
    (5, 2, 0, 0, 1, 20, 4, 9, [4], 0, 0)
  ]
  | 19 => [
    (8, 1, 0, 0, 0, 20, 4, 9, [3, 5], 0, 0),
    (8, 2, 0, 0, 0, 20, 5, 9, [4, 5], 0, 0),
    (8, 2, 0, 0, 1, 21, 3, 9, [5], 0, 0),
    (8, 3, 0, 0, 0, 20, 5, 9, [4, 5], 0, 0),
    (8, 3, 0, 0, 1, 21, 2, 9, [5], 0, 0),
    (8, 4, 0, 0, 0, 20, 4, 9, [5], 0, 0),
    (7, 0, 0, 0, 0, 20, 0, 6, [2, 6], 0, 0),
    (7, 0, 0, 0, 1, 21, 6, 9, [5], 0, 0),
    (7, 0, 1, 0, 0, 19, 3, 6, [3, 6], 0, 0),
    (7, 0, 1, 0, 1, 20, 6, 6, [3, 5, 7], 0, 0),
    (7, 1, 0, 0, 0, 19, 0, 6, [6], 0, 0),
    (7, 1, 0, 0, 1, 21, 6, 6, [2, 4, 6], 0, 0),
    (7, 1, 0, 0, 1, 20, 4, 9, [5], 0, 0),
    (7, 1, 0, 0, 2, 22, 0, 6, [3, 6], 0, 0),
    (7, 1, 0, 1, 0, 20, 2, 6, [6], 0, 0),
    (7, 1, 1, 0, 0, 19, 0, 6, [6], 0, 0),
    (7, 1, 1, 0, 1, 20, 5, 6, [6], 0, 0),
    (7, 1, 1, 0, 2, 21, 0, 6, [6], 0, 0),
    (7, 2, 0, 0, 0, 20, 5, 6, [2, 4, 6], 1, 0),
    (7, 2, 0, 0, 0, 19, 1, 6, [6], 0, 0),
    (7, 2, 0, 0, 1, 21, 7, 6, [2, 5, 6], 0, 0),
    (7, 2, 0, 0, 1, 20, 5, 6, [6], 0, 0),
    (7, 2, 0, 0, 2, 22, 0, 6, [3, 6], 0, 0),
    (7, 2, 0, 1, 0, 20, 1, 6, [6], 0, 0),
    (7, 2, 1, 0, 0, 19, 0, 6, [6], 0, 0),
    (7, 2, 1, 0, 1, 20, 2, 6, [6], 0, 0),
    (7, 3, 0, 0, 0, 20, 6, 6, [6], 1, 0),
    (7, 3, 0, 0, 0, 19, 0, 6, [6], 0, 0),
    (7, 3, 0, 0, 1, 21, 6, 6, [2, 4, 6], 0, 0),
    (7, 3, 0, 0, 1, 20, 2, 6, [6], 0, 0),
    (7, 3, 0, 0, 2, 22, 0, 6, [3, 5], 0, 0),
    (7, 3, 0, 1, 0, 20, 0, 6, [5], 0, 0),
    (7, 3, 1, 0, 1, 20, 0, 6, [5], 0, 0),
    (6, 1, 0, 0, 0, 20, 0, 5, [6], 0, 0),
    (6, 1, 0, 0, 1, 21, 0, 5, [6], 0, 0),
    (6, 2, 0, 0, 0, 20, 0, 5, [6], 0, 0),
    (6, 2, 0, 0, 1, 21, 0, 5, [6], 0, 0),
    (6, 3, 0, 0, 0, 20, 0, 5, [5], 0, 0),
    (6, 3, 0, 0, 1, 21, 0, 5, [5], 0, 0)
  ]
  | 20 => [
    (9, 0, 0, 0, 0, 20, 0, 10, [5], 0, 0),
    (9, 0, 0, 0, 1, 21, 0, 10, [5], 0, 1),
    (9, 0, 0, 0, 2, 22, 4, 10, [5], 0, 0),
    (9, 0, 1, 0, 1, 20, 5, 10, [5, 6], 0, 0),
    (9, 0, 1, 0, 2, 21, 6, 10, [5], 0, 0),
    (9, 1, 0, 0, 0, 20, 4, 9, [4, 5, 6], 1, 0),
    (9, 1, 0, 0, 1, 21, 5, 10, [4, 5], 1, 1),
    (9, 1, 0, 0, 1, 20, 1, 10, [6], 0, 0),
    (9, 1, 0, 0, 2, 22, 6, 9, [4, 5, 6], 0, 0),
    (9, 1, 0, 0, 2, 21, 3, 10, [6], 0, 0),
    (9, 1, 1, 0, 1, 20, 3, 10, [5], 0, 0),
    (9, 1, 1, 0, 2, 21, 3, 10, [5], 0, 0),
    (9, 2, 0, 0, 0, 20, 4, 10, [4, 5], 1, 1),
    (9, 2, 0, 0, 1, 20, 4, 10, [5], 0, 0),
    (9, 2, 0, 0, 2, 22, 7, 9, [5, 6], 0, 0),
    (9, 2, 0, 0, 2, 21, 4, 10, [6], 0, 0),
    (9, 2, 0, 0, 3, 23, 0, 10, [5], 0, 0),
    (9, 3, 0, 0, 0, 20, 4, 10, [4, 5], 1, 0),
    (9, 3, 0, 0, 1, 21, 5, 10, [4, 5], 1, 1),
    (9, 3, 0, 0, 1, 20, 1, 10, [6], 0, 0),
    (9, 3, 0, 0, 2, 22, 7, 10, [5], 0, 0),
    (9, 3, 0, 0, 2, 21, 1, 10, [6], 0, 0),
    (9, 4, 0, 0, 0, 20, 4, 10, [4, 5], 0, 0),
    (9, 4, 0, 0, 1, 21, 5, 10, [4, 5], 0, 0),
    (9, 4, 0, 0, 2, 22, 3, 10, [5], 0, 0),
    (8, 1, 0, 0, 0, 21, 3, 10, [5], 0, 0),
    (8, 2, 0, 0, 0, 21, 5, 10, [5], 0, 0),
    (8, 2, 0, 0, 1, 22, 0, 10, [5], 0, 0),
    (8, 3, 0, 0, 0, 21, 4, 10, [5], 0, 0),
    (8, 3, 0, 0, 1, 22, 0, 10, [5], 0, 0),
    (8, 4, 0, 0, 0, 21, 1, 10, [5], 0, 0),
    (7, 0, 0, 0, 0, 21, 1, 10, [5], 0, 0),
    (7, 0, 0, 0, 1, 22, 2, 10, [5], 0, 0),
    (7, 0, 1, 0, 0, 20, 0, 6, [6], 0, 0),
    (7, 0, 1, 0, 1, 21, 0, 5, [7], 0, 0),
    (7, 0, 1, 0, 2, 22, 6, 10, [4], 0, 0),
    (7, 1, 0, 0, 0, 21, 0, 6, [3, 7], 0, 0),
    (7, 1, 0, 0, 1, 22, 6, 10, [4, 5], 0, 0),
    (7, 1, 0, 0, 1, 21, 0, 10, [5], 0, 0),
    (7, 1, 0, 0, 2, 23, 0, 6, [6], 0, 0),
    (7, 1, 0, 1, 0, 21, 1, 10, [5], 0, 0),
    (7, 1, 1, 0, 0, 20, 0, 10, [5], 0, 0),
    (7, 1, 1, 0, 1, 21, 3, 10, [5], 0, 0),
    (7, 1, 1, 0, 2, 22, 0, 10, [5], 0, 0),
    (7, 2, 0, 0, 0, 21, 1, 6, [3, 7], 0, 0),
    (7, 2, 0, 0, 0, 20, 0, 10, [5], 0, 0),
    (7, 2, 0, 0, 1, 22, 2, 6, [3, 7], 0, 0),
    (7, 2, 0, 0, 1, 21, 2, 10, [5], 0, 0),
    (7, 2, 0, 0, 2, 23, 0, 6, [6], 0, 0),
    (7, 2, 0, 1, 0, 21, 1, 10, [5], 0, 0),
    (7, 2, 1, 0, 0, 20, 0, 10, [5], 0, 0),
    (7, 2, 1, 0, 1, 21, 1, 10, [5], 0, 0),
    (7, 3, 0, 0, 0, 21, 7, 6, [7], 0, 0),
    (7, 3, 0, 0, 0, 20, 0, 10, [5], 0, 0),
    (7, 3, 0, 0, 1, 22, 6, 10, [4, 5], 0, 0),
    (7, 3, 0, 0, 1, 21, 0, 10, [5], 0, 0),
    (7, 3, 0, 0, 2, 23, 0, 6, [6], 0, 0),
    (7, 3, 0, 1, 0, 21, 0, 10, [5], 0, 0),
    (7, 3, 1, 0, 1, 21, 0, 10, [5], 0, 0),
    (6, 0, 0, 0, 0, 21, 0, 10, [4], 0, 0),
    (6, 0, 0, 0, 1, 22, 0, 10, [4], 0, 0),
    (6, 1, 0, 0, 0, 21, 3, 10, [5], 0, 0),
    (6, 1, 0, 0, 1, 22, 3, 10, [5], 0, 0),
    (6, 2, 0, 0, 0, 21, 4, 10, [5], 0, 0),
    (6, 2, 0, 0, 1, 22, 4, 10, [5], 0, 0),
    (6, 2, 0, 0, 2, 23, 0, 10, [4], 0, 0),
    (6, 3, 0, 0, 0, 21, 2, 10, [5], 0, 0),
    (6, 3, 0, 0, 1, 22, 2, 10, [5], 0, 0),
    (6, 3, 0, 0, 2, 23, 0, 10, [4], 0, 0),
    (5, 1, 0, 0, 0, 21, 0, 10, [4], 0, 0),
    (5, 1, 0, 0, 1, 22, 0, 10, [4], 0, 0),
    (5, 2, 0, 0, 0, 21, 0, 10, [4], 0, 0),
    (5, 2, 0, 0, 1, 22, 0, 10, [4], 0, 0)
  ]
  | 21 => [
    (9, 1, 0, 0, 0, 22, 5, 10, [5], 0, 0),
    (9, 2, 0, 0, 0, 22, 5, 10, [4, 5], 0, 0),
    (9, 2, 0, 0, 1, 23, 3, 10, [5], 0, 0),
    (9, 3, 0, 0, 0, 22, 5, 10, [4, 5], 0, 0),
    (9, 3, 0, 0, 1, 23, 2, 10, [5], 0, 0),
    (9, 4, 0, 0, 0, 22, 5, 10, [5], 0, 0),
    (9, 4, 0, 0, 1, 23, 0, 10, [5], 0, 0),
    (8, 0, 0, 0, 0, 22, 4, 10, [5], 0, 0),
    (8, 0, 0, 0, 1, 23, 4, 10, [5], 0, 0),
    (8, 0, 1, 0, 0, 21, 3, 7, [3, 5, 7], 0, 0),
    (8, 0, 1, 0, 1, 22, 6, 7, [3, 5, 7], 0, 0),
    (8, 0, 1, 0, 2, 23, 7, 10, [5], 0, 0),
    (8, 1, 0, 0, 0, 22, 4, 7, [3, 4, 6, 7], 1, 0),
    (8, 1, 0, 0, 0, 21, 0, 7, [6], 0, 0),
    (8, 1, 0, 0, 1, 23, 8, 7, [2, 6, 7], 0, 0),
    (8, 1, 0, 0, 1, 22, 3, 10, [5], 0, 0),
    (8, 1, 0, 0, 2, 24, 0, 7, [3, 6], 0, 0),
    (8, 1, 0, 1, 0, 22, 3, 7, [6], 0, 0),
    (8, 1, 1, 0, 0, 21, 3, 7, [6], 0, 0),
    (8, 1, 1, 0, 1, 22, 6, 7, [6], 0, 0),
    (8, 1, 1, 0, 2, 23, 0, 7, [6], 0, 0),
    (8, 2, 0, 0, 0, 21, 2, 7, [6], 0, 0),
    (8, 2, 0, 0, 1, 23, 8, 7, [2, 7], 1, 0),
    (8, 2, 0, 0, 1, 22, 5, 10, [5], 0, 0),
    (8, 2, 0, 0, 2, 24, 0, 7, [3, 6], 0, 0),
    (8, 2, 0, 0, 2, 23, 0, 10, [5], 0, 0),
    (8, 2, 0, 1, 0, 22, 3, 7, [6], 0, 0),
    (8, 2, 0, 1, 1, 23, 0, 10, [5], 0, 0),
    (8, 2, 1, 0, 0, 21, 0, 7, [6], 0, 0),
    (8, 2, 1, 0, 1, 22, 3, 7, [6], 0, 0),
    (8, 2, 1, 0, 2, 23, 0, 10, [5], 0, 0),
    (8, 3, 0, 0, 0, 22, 3, 7, [2, 6], 1, 0),
    (8, 3, 0, 0, 0, 21, 1, 7, [6], 0, 0),
    (8, 3, 0, 0, 1, 23, 8, 7, [2, 6, 7], 0, 0),
    (8, 3, 0, 0, 1, 22, 4, 7, [6], 0, 0),
    (8, 3, 0, 0, 2, 24, 0, 7, [3, 6], 0, 0),
    (8, 3, 0, 0, 2, 23, 0, 10, [5], 0, 0),
    (8, 3, 0, 1, 0, 22, 0, 7, [6], 0, 0),
    (8, 3, 1, 0, 0, 21, 0, 10, [5], 0, 0),
    (8, 3, 1, 0, 1, 22, 0, 7, [6], 0, 0),
    (8, 4, 0, 0, 0, 22, 4, 7, [3, 6], 0, 0),
    (8, 4, 0, 0, 0, 21, 0, 10, [5], 0, 0),
    (8, 4, 0, 0, 1, 23, 4, 7, [3, 6], 0, 0),
    (8, 4, 0, 0, 1, 22, 0, 7, [6], 0, 0),
    (8, 4, 0, 0, 2, 24, 0, 8, [3, 6], 0, 0),
    (7, 0, 0, 0, 0, 22, 0, 10, [5], 0, 0),
    (7, 0, 0, 0, 1, 23, 0, 10, [5], 0, 0),
    (7, 0, 1, 0, 1, 22, 0, 6, [6], 0, 0),
    (7, 1, 0, 0, 0, 22, 0, 6, [6], 0, 0),
    (7, 1, 0, 0, 1, 23, 0, 6, [6], 0, 0),
    (7, 1, 0, 0, 2, 24, 0, 10, [5], 0, 0),
    (7, 1, 1, 0, 1, 22, 0, 10, [5], 0, 0),
    (7, 2, 0, 0, 0, 22, 0, 6, [6], 0, 0),
    (7, 2, 0, 0, 1, 23, 0, 6, [6], 0, 0),
    (7, 2, 0, 0, 1, 22, 0, 10, [5], 0, 0),
    (7, 2, 0, 0, 2, 24, 0, 10, [5], 0, 0),
    (7, 3, 0, 0, 0, 22, 0, 6, [6], 0, 0),
    (7, 3, 0, 0, 1, 23, 0, 6, [6], 0, 0),
    (7, 3, 0, 0, 2, 24, 0, 10, [4], 0, 0),
    (6, 1, 0, 0, 0, 22, 0, 10, [5], 0, 0),
    (6, 1, 0, 0, 1, 23, 0, 10, [5], 0, 0),
    (6, 2, 0, 0, 0, 22, 0, 10, [5], 0, 0),
    (6, 2, 0, 0, 1, 23, 0, 10, [5], 0, 0),
    (6, 3, 0, 0, 0, 22, 0, 10, [4], 0, 0),
    (6, 3, 0, 0, 1, 23, 0, 10, [4], 0, 0)
  ]
  | 22 => [
    (10, 0, 0, 0, 1, 23, 4, 11, [6], 0, 0),
    (10, 1, 0, 0, 0, 22, 5, 11, [5, 6], 0, 0),
    (10, 1, 0, 0, 1, 23, 5, 11, [4, 6], 0, 1),
    (10, 1, 0, 0, 2, 24, 6, 11, [4, 6], 0, 0),
    (10, 2, 0, 0, 0, 22, 5, 10, [5, 6], 0, 1),
    (10, 2, 0, 0, 1, 23, 6, 11, [5, 6], 1, 1),
    (10, 2, 0, 0, 1, 22, 1, 11, [6], 0, 0),
    (10, 2, 0, 0, 2, 24, 7, 11, [5, 6], 0, 0),
    (10, 2, 0, 0, 2, 23, 2, 11, [6], 0, 0),
    (10, 3, 0, 0, 0, 22, 5, 11, [5, 6], 1, 0),
    (10, 3, 0, 0, 1, 23, 6, 10, [5, 6], 1, 0),
    (10, 3, 0, 0, 2, 24, 6, 11, [4, 5], 0, 0),
    (10, 4, 0, 0, 0, 22, 5, 11, [5, 6], 0, 0),
    (10, 4, 0, 0, 1, 23, 6, 11, [5, 6], 0, 0),
    (10, 4, 0, 0, 2, 24, 5, 11, [6], 0, 0),
    (10, 5, 0, 0, 0, 22, 3, 11, [6], 0, 0),
    (10, 5, 0, 0, 1, 23, 6, 11, [5], 0, 0),
    (9, 1, 0, 0, 0, 23, 2, 11, [5], 0, 0),
    (9, 2, 0, 0, 0, 23, 5, 11, [5], 0, 0),
    (9, 3, 0, 0, 0, 23, 5, 11, [5], 0, 0),
    (9, 4, 0, 0, 0, 23, 2, 11, [5], 0, 0),
    (8, 0, 0, 0, 0, 23, 0, 11, [5], 0, 0),
    (8, 0, 0, 0, 1, 24, 0, 11, [5], 0, 0),
    (8, 0, 1, 0, 1, 23, 6, 11, [5, 6], 0, 0),
    (8, 1, 0, 0, 0, 23, 5, 11, [4, 5], 0, 0),
    (8, 1, 0, 0, 1, 24, 6, 11, [4, 5], 0, 0),
    (8, 1, 0, 0, 2, 25, 0, 7, [6], 0, 0),
    (8, 1, 1, 0, 1, 23, 4, 11, [5], 0, 0),
    (8, 2, 0, 0, 0, 23, 0, 7, [3, 7], 0, 0),
    (8, 2, 0, 0, 1, 24, 0, 7, [3, 7], 0, 0),
    (8, 2, 0, 0, 1, 23, 2, 11, [5], 0, 0),
    (8, 2, 0, 0, 2, 25, 0, 9, [4, 6], 0, 0),
    (8, 2, 0, 1, 0, 23, 2, 11, [5], 0, 0),
    (8, 2, 1, 0, 1, 23, 2, 11, [5], 0, 0),
    (8, 3, 0, 0, 0, 23, 0, 7, [3, 7], 0, 0),
    (8, 3, 0, 0, 1, 24, 0, 7, [3, 7], 0, 0),
    (8, 3, 0, 0, 1, 23, 2, 11, [5], 0, 0),
    (8, 3, 0, 0, 2, 25, 0, 7, [7], 0, 0),
    (8, 4, 0, 0, 0, 23, 4, 7, [6], 0, 0),
    (8, 4, 0, 0, 1, 24, 4, 7, [7], 0, 0),
    (8, 4, 0, 0, 2, 25, 0, 11, [5], 0, 0),
    (7, 1, 0, 0, 0, 23, 1, 11, [5], 0, 0),
    (7, 1, 0, 0, 1, 24, 2, 11, [5], 0, 0),
    (7, 2, 0, 0, 0, 23, 4, 11, [5], 0, 0),
    (7, 2, 0, 0, 1, 24, 4, 11, [5], 0, 0),
    (7, 3, 0, 0, 0, 23, 2, 11, [5], 0, 0),
    (7, 3, 0, 0, 1, 24, 2, 11, [5], 0, 0)
  ]
  | 23 => [
    (10, 1, 0, 0, 0, 24, 1, 11, [6], 0, 0),
    (10, 2, 0, 0, 0, 24, 6, 11, [6], 0, 0),
    (10, 3, 0, 0, 0, 24, 6, 11, [6], 0, 0),
    (10, 4, 0, 0, 0, 24, 4, 11, [6], 0, 0),
    (9, 0, 0, 0, 0, 24, 3, 11, [5], 0, 0),
    (9, 0, 0, 0, 1, 25, 3, 11, [5], 0, 0),
    (9, 0, 1, 0, 1, 24, 7, 8, [4, 6, 7], 0, 0),
    (9, 1, 0, 0, 0, 24, 4, 8, [3, 4, 7], 0, 0),
    (9, 1, 0, 0, 1, 25, 5, 8, [3, 7], 0, 0),
    (9, 1, 0, 0, 2, 26, 0, 9, [4, 6], 0, 0),
    (9, 1, 1, 0, 0, 23, 3, 8, [6], 0, 0),
    (9, 1, 1, 0, 1, 24, 7, 8, [7], 0, 0),
    (9, 2, 0, 0, 0, 24, 4, 8, [3, 4, 7], 1, 0),
    (9, 2, 0, 0, 0, 23, 1, 11, [6], 0, 0),
    (9, 2, 0, 0, 1, 25, 8, 8, [2, 3, 6, 7], 0, 0),
    (9, 2, 0, 0, 1, 24, 4, 11, [6], 0, 0),
    (9, 2, 0, 0, 2, 26, 0, 8, [3, 7], 0, 0),
    (9, 2, 0, 1, 0, 24, 3, 8, [6], 0, 0),
    (9, 2, 1, 0, 0, 23, 0, 8, [6], 0, 0),
    (9, 2, 1, 0, 1, 24, 4, 11, [6], 0, 0),
    (9, 3, 0, 0, 0, 24, 4, 8, [4, 7], 1, 0),
    (9, 3, 0, 0, 1, 25, 8, 8, [3, 6, 7], 0, 0),
    (9, 3, 0, 0, 1, 24, 3, 11, [6], 0, 0),
    (9, 3, 0, 0, 2, 26, 0, 8, [3, 6], 0, 0),
    (9, 3, 0, 1, 0, 24, 0, 8, [6], 0, 0),
    (9, 3, 1, 0, 1, 24, 0, 8, [6], 0, 0),
    (9, 4, 0, 0, 0, 24, 4, 8, [3, 7], 0, 0),
    (9, 4, 0, 0, 1, 25, 5, 8, [3, 7], 0, 0),
    (9, 4, 0, 0, 2, 26, 0, 9, [4, 6], 0, 0),
    (8, 1, 0, 0, 0, 24, 0, 7, [7], 0, 0),
    (8, 1, 0, 0, 1, 25, 0, 7, [7], 0, 0),
    (8, 2, 0, 0, 0, 24, 0, 7, [7], 0, 0),
    (8, 2, 0, 0, 1, 25, 0, 7, [7], 0, 0),
    (8, 3, 0, 0, 0, 24, 0, 7, [7], 0, 0),
    (8, 3, 0, 0, 1, 25, 0, 7, [7], 0, 0),
    (8, 4, 0, 0, 0, 24, 0, 7, [6], 0, 0),
    (8, 4, 0, 0, 1, 25, 0, 7, [6], 0, 0),
    (7, 2, 0, 0, 0, 24, 0, 11, [5], 0, 0),
    (7, 2, 0, 0, 1, 25, 0, 11, [5], 0, 0)
  ]
  | 24 => [
    (11, 0, 0, 0, 1, 25, 0, 12, [6], 0, 0),
    (11, 1, 0, 0, 0, 24, 3, 12, [6], 0, 0),
    (11, 1, 0, 0, 1, 25, 6, 12, [5, 6], 0, 0),
    (11, 1, 0, 0, 2, 26, 6, 12, [6], 0, 0),
    (11, 2, 0, 0, 0, 24, 5, 11, [5, 6], 0, 0),
    (11, 2, 0, 0, 1, 25, 6, 12, [5, 6], 0, 1),
    (11, 2, 0, 0, 2, 26, 7, 12, [5, 6], 0, 0),
    (11, 2, 0, 0, 2, 25, 1, 12, [6], 0, 0),
    (11, 2, 0, 0, 3, 27, 0, 12, [6], 0, 0),
    (11, 3, 0, 0, 0, 24, 5, 12, [5, 6], 0, 0),
    (11, 3, 0, 0, 1, 25, 6, 12, [5, 6], 1, 0),
    (11, 3, 0, 0, 2, 26, 7, 12, [6], 0, 0),
    (11, 4, 0, 0, 0, 24, 4, 12, [4, 6], 0, 0),
    (11, 4, 0, 0, 1, 25, 6, 12, [5, 6], 0, 0),
    (11, 4, 0, 0, 2, 26, 4, 12, [6], 0, 0),
    (11, 5, 0, 0, 0, 24, 2, 12, [6], 0, 0),
    (11, 5, 0, 0, 1, 25, 4, 12, [6], 0, 0),
    (11, 5, 0, 0, 2, 26, 0, 12, [6], 0, 0),
    (10, 2, 0, 0, 0, 25, 2, 12, [6], 0, 0),
    (10, 3, 0, 0, 0, 25, 1, 12, [6], 0, 0),
    (10, 4, 0, 0, 0, 25, 0, 12, [6], 0, 0),
    (9, 0, 0, 0, 0, 25, 0, 12, [5], 0, 0),
    (9, 0, 0, 0, 1, 26, 0, 12, [5], 0, 0),
    (9, 0, 1, 0, 1, 25, 6, 12, [5, 6], 0, 0),
    (9, 1, 0, 0, 0, 25, 5, 12, [4, 6], 0, 0),
    (9, 1, 0, 0, 1, 26, 7, 12, [6], 0, 0),
    (9, 1, 0, 0, 2, 27, 0, 12, [6], 0, 0),
    (9, 1, 1, 0, 1, 25, 0, 12, [6], 0, 0),
    (9, 2, 0, 0, 0, 25, 0, 8, [3, 7], 0, 0),
    (9, 2, 0, 0, 1, 26, 7, 12, [5, 6], 0, 0),
    (9, 2, 0, 0, 1, 25, 0, 12, [6], 0, 0),
    (9, 2, 0, 0, 2, 27, 0, 10, [4, 6], 0, 0),
    (9, 2, 0, 1, 0, 25, 0, 12, [6], 0, 0),
    (9, 2, 1, 0, 1, 25, 0, 12, [6], 0, 0),
    (9, 3, 0, 0, 0, 25, 0, 8, [3, 7], 0, 0),
    (9, 3, 0, 0, 1, 26, 7, 12, [5, 6], 0, 0),
    (9, 3, 0, 0, 1, 25, 0, 12, [6], 0, 0),
    (9, 3, 0, 0, 2, 27, 0, 12, [5, 6], 0, 0),
    (9, 4, 0, 0, 0, 25, 6, 12, [5, 6], 0, 0),
    (9, 4, 0, 0, 1, 26, 6, 12, [4, 5], 0, 0),
    (9, 4, 0, 0, 2, 27, 0, 12, [6], 0, 0),
    (8, 1, 0, 0, 0, 25, 0, 12, [6], 0, 0),
    (8, 1, 0, 0, 1, 26, 0, 12, [6], 0, 0),
    (8, 2, 0, 0, 0, 25, 4, 12, [6], 0, 0),
    (8, 2, 0, 0, 1, 26, 4, 12, [6], 0, 0),
    (8, 2, 0, 0, 2, 27, 0, 12, [5], 0, 0),
    (8, 3, 0, 0, 0, 25, 3, 12, [6], 0, 0),
    (8, 3, 0, 0, 1, 26, 3, 12, [6], 0, 0),
    (8, 3, 0, 0, 2, 27, 0, 12, [5], 0, 0),
    (8, 4, 0, 0, 0, 25, 0, 12, [6], 0, 0),
    (8, 4, 0, 0, 1, 26, 0, 12, [6], 0, 0),
    (7, 2, 0, 0, 0, 25, 0, 12, [5], 0, 0),
    (7, 2, 0, 0, 1, 26, 0, 12, [5], 0, 0),
    (7, 3, 0, 0, 0, 25, 0, 12, [5], 0, 0),
    (7, 3, 0, 0, 1, 26, 0, 12, [5], 0, 0)
  ]
  | 25 => [
    (11, 2, 0, 0, 0, 26, 4, 12, [6], 0, 0),
    (11, 3, 0, 0, 0, 26, 4, 12, [6], 0, 0),
    (11, 4, 0, 0, 0, 26, 3, 12, [6], 0, 0),
    (11, 5, 0, 0, 0, 26, 0, 12, [6], 0, 0),
    (10, 0, 0, 0, 0, 26, 0, 12, [6], 0, 0),
    (10, 0, 0, 0, 1, 27, 0, 12, [6], 0, 0),
    (10, 0, 1, 0, 1, 26, 7, 9, [6, 7, 9], 0, 0),
    (10, 1, 0, 0, 0, 26, 3, 9, [4, 7], 0, 0),
    (10, 1, 0, 0, 1, 27, 3, 9, [4, 7], 0, 0),
    (10, 1, 0, 0, 2, 28, 0, 12, [6], 0, 0),
    (10, 1, 1, 0, 0, 25, 0, 12, [6], 0, 0),
    (10, 1, 1, 0, 1, 26, 6, 12, [6], 0, 0),
    (10, 2, 0, 0, 0, 26, 4, 9, [4, 7], 1, 0),
    (10, 2, 0, 0, 1, 27, 7, 10, [5, 6, 7], 0, 0),
    (10, 2, 0, 0, 1, 26, 2, 12, [6], 0, 0),
    (10, 2, 0, 0, 2, 28, 0, 9, [3, 7], 0, 0),
    (10, 2, 0, 1, 0, 26, 0, 9, [7], 0, 0),
    (10, 2, 1, 0, 0, 25, 0, 12, [6], 0, 0),
    (10, 2, 1, 0, 1, 26, 2, 9, [7], 0, 0),
    (10, 3, 0, 0, 0, 26, 3, 9, [4, 7], 1, 0),
    (10, 3, 0, 0, 1, 27, 7, 10, [5, 6, 8], 0, 0),
    (10, 3, 0, 0, 1, 26, 1, 12, [6], 0, 0),
    (10, 3, 0, 0, 2, 28, 0, 9, [3, 7], 0, 0),
    (10, 3, 0, 1, 0, 26, 0, 12, [6], 0, 0),
    (10, 3, 1, 0, 1, 26, 0, 12, [6], 0, 0),
    (10, 4, 0, 0, 0, 26, 4, 9, [3, 4, 8], 0, 0),
    (10, 4, 0, 0, 1, 27, 5, 9, [4, 7], 0, 0),
    (10, 4, 0, 0, 1, 26, 0, 12, [6], 0, 0),
    (10, 4, 0, 0, 2, 28, 0, 10, [4, 7], 0, 0),
    (10, 5, 0, 0, 0, 26, 0, 9, [4, 7], 0, 0),
    (10, 5, 0, 0, 1, 27, 0, 9, [4, 7], 0, 0),
    (10, 5, 0, 0, 2, 28, 0, 12, [6], 0, 0),
    (9, 1, 0, 0, 0, 26, 0, 8, [7], 0, 0),
    (9, 1, 0, 0, 1, 27, 0, 8, [7], 0, 0),
    (9, 2, 0, 0, 0, 26, 0, 7, [8], 0, 0),
    (9, 2, 0, 0, 1, 27, 0, 7, [8], 0, 0),
    (9, 2, 0, 0, 2, 28, 0, 12, [6], 0, 0),
    (9, 3, 0, 0, 0, 26, 0, 8, [7], 0, 0),
    (9, 3, 0, 0, 1, 27, 0, 8, [7], 0, 0),
    (9, 3, 0, 0, 2, 28, 0, 12, [6], 0, 0),
    (9, 4, 0, 0, 0, 26, 0, 8, [7], 0, 0),
    (9, 4, 0, 0, 1, 27, 0, 8, [7], 0, 0),
    (8, 2, 0, 0, 0, 26, 0, 12, [6], 0, 0),
    (8, 2, 0, 0, 1, 27, 0, 12, [6], 0, 0),
    (8, 3, 0, 0, 0, 26, 0, 12, [6], 0, 0),
    (8, 3, 0, 0, 1, 27, 0, 12, [6], 0, 0)
  ]
  | 26 => [
    (12, 1, 0, 0, 0, 26, 1, 13, [6], 0, 0),
    (12, 1, 0, 0, 1, 27, 7, 13, [7], 0, 0),
    (12, 1, 0, 0, 2, 28, 5, 13, [6], 0, 0),
    (12, 2, 0, 0, 0, 26, 5, 13, [5, 6], 0, 0),
    (12, 2, 0, 0, 1, 27, 7, 13, [6, 7], 0, 0),
    (12, 2, 0, 0, 2, 28, 7, 13, [5, 6], 0, 0),
    (12, 3, 0, 0, 0, 26, 5, 13, [5, 6], 0, 0),
    (12, 3, 0, 0, 1, 27, 7, 13, [6, 7], 0, 0),
    (12, 3, 0, 0, 2, 28, 7, 13, [6], 0, 0),
    (12, 4, 0, 0, 0, 26, 5, 13, [6], 0, 0),
    (12, 4, 0, 0, 1, 27, 6, 13, [5, 6], 0, 0),
    (12, 4, 0, 0, 2, 28, 3, 13, [6], 0, 0),
    (12, 5, 0, 0, 0, 26, 2, 13, [6], 0, 0),
    (12, 5, 0, 0, 1, 27, 4, 13, [6], 0, 0),
    (10, 1, 0, 0, 0, 27, 4, 13, [6], 0, 0),
    (10, 1, 0, 0, 1, 28, 4, 13, [6], 0, 0),
    (10, 2, 0, 0, 0, 27, 6, 13, [5, 6], 0, 0),
    (10, 2, 0, 0, 1, 28, 6, 13, [4, 6], 0, 0),
    (10, 2, 0, 0, 2, 29, 0, 13, [6], 0, 0),
    (10, 3, 0, 0, 0, 27, 6, 13, [5, 6], 0, 0),
    (10, 3, 0, 0, 1, 28, 6, 13, [4, 6], 0, 0),
    (10, 3, 0, 0, 2, 29, 0, 13, [6], 0, 0),
    (10, 4, 0, 0, 0, 27, 5, 13, [4, 6], 0, 0),
    (10, 4, 0, 0, 1, 28, 7, 13, [6], 0, 0),
    (10, 4, 0, 0, 2, 29, 0, 13, [6], 0, 0),
    (10, 5, 0, 0, 0, 27, 3, 13, [6], 0, 0),
    (10, 5, 0, 0, 1, 28, 3, 13, [6], 0, 0),
    (9, 2, 0, 0, 0, 27, 1, 13, [6], 0, 0),
    (9, 2, 0, 0, 1, 28, 2, 13, [6], 0, 0),
    (9, 3, 0, 0, 0, 27, 0, 13, [6], 0, 0),
    (9, 3, 0, 0, 1, 28, 0, 13, [6], 0, 0),
    (9, 4, 0, 0, 0, 27, 0, 13, [6], 0, 0),
    (9, 4, 0, 0, 1, 28, 0, 13, [6], 0, 0)
  ]
  | 27 => [
    (12, 2, 0, 0, 0, 28, 1, 13, [7], 0, 0),
    (12, 3, 0, 0, 0, 28, 1, 13, [7], 0, 0),
    (11, 1, 0, 0, 0, 28, 6, 13, [6], 0, 0),
    (11, 1, 0, 0, 1, 29, 6, 13, [6], 0, 0),
    (11, 2, 0, 0, 0, 28, 4, 10, [4, 8], 0, 0),
    (11, 2, 0, 0, 1, 29, 4, 10, [4, 8], 0, 0),
    (11, 2, 0, 0, 2, 30, 0, 11, [5, 7], 0, 0),
    (11, 3, 0, 0, 0, 28, 4, 10, [4, 8], 0, 0),
    (11, 3, 0, 0, 1, 29, 4, 10, [4, 8], 0, 0),
    (11, 3, 0, 0, 2, 30, 0, 11, [5, 7], 0, 0),
    (11, 4, 0, 0, 0, 28, 2, 10, [4, 8], 0, 0),
    (11, 4, 0, 0, 1, 29, 3, 10, [4, 8], 0, 0),
    (11, 4, 0, 0, 2, 30, 0, 12, [5, 7], 0, 0),
    (11, 5, 0, 0, 0, 28, 0, 10, [4, 8], 0, 0),
    (11, 5, 0, 0, 1, 29, 0, 10, [4, 8], 0, 0),
    (10, 2, 0, 0, 0, 28, 0, 9, [8], 0, 0),
    (10, 2, 0, 0, 1, 29, 0, 9, [8], 0, 0),
    (10, 3, 0, 0, 0, 28, 0, 9, [8], 0, 0),
    (10, 3, 0, 0, 1, 29, 0, 9, [8], 0, 0),
    (10, 4, 0, 0, 0, 28, 0, 9, [7], 0, 0),
    (10, 4, 0, 0, 1, 29, 0, 9, [7], 0, 0)
  ]
  | 28 => [
    (13, 1, 0, 0, 1, 29, 2, 14, [7], 0, 0),
    (13, 2, 0, 0, 0, 28, 3, 14, [7], 0, 0),
    (13, 2, 0, 0, 1, 29, 6, 14, [5, 7], 0, 0),
    (13, 2, 0, 0, 2, 30, 5, 14, [7], 0, 0),
    (13, 3, 0, 0, 0, 28, 4, 14, [7], 0, 0),
    (13, 3, 0, 0, 1, 29, 6, 14, [5, 7], 0, 0),
    (13, 3, 0, 0, 2, 30, 5, 14, [7], 0, 0),
    (13, 4, 0, 0, 0, 28, 3, 14, [7], 0, 0),
    (13, 4, 0, 0, 1, 29, 7, 14, [7], 0, 0),
    (13, 4, 0, 0, 2, 30, 2, 14, [7], 0, 0),
    (13, 5, 0, 0, 0, 28, 0, 14, [7], 0, 0),
    (13, 5, 0, 0, 1, 29, 3, 14, [7], 0, 0),
    (13, 5, 0, 0, 2, 30, 0, 14, [7], 0, 0),
    (13, 6, 0, 0, 1, 29, 0, 14, [7], 0, 0),
    (11, 1, 0, 0, 0, 29, 1, 14, [7], 0, 0),
    (11, 1, 0, 0, 1, 30, 2, 14, [6], 0, 0),
    (11, 2, 0, 0, 0, 29, 6, 14, [5, 6], 0, 0),
    (11, 2, 0, 0, 1, 30, 8, 14, [7], 0, 0),
    (11, 2, 0, 0, 2, 31, 0, 14, [6], 0, 0),
    (11, 3, 0, 0, 0, 29, 6, 14, [5, 6], 0, 0),
    (11, 3, 0, 0, 1, 30, 8, 14, [7], 0, 0),
    (11, 3, 0, 0, 2, 31, 0, 14, [6], 0, 0),
    (11, 4, 0, 0, 0, 29, 6, 14, [7], 0, 0),
    (11, 4, 0, 0, 1, 30, 6, 14, [7], 0, 0),
    (11, 4, 0, 0, 2, 31, 0, 14, [6], 0, 0),
    (11, 5, 0, 0, 0, 29, 3, 14, [6], 0, 0),
    (11, 5, 0, 0, 1, 30, 3, 14, [6], 0, 0),
    (11, 5, 0, 0, 2, 31, 0, 14, [6], 0, 0),
    (10, 2, 0, 0, 0, 29, 0, 14, [6], 0, 0),
    (10, 2, 0, 0, 1, 30, 0, 14, [6], 0, 0),
    (10, 3, 0, 0, 0, 29, 0, 14, [6], 0, 0),
    (10, 3, 0, 0, 1, 30, 0, 14, [6], 0, 0),
    (10, 4, 0, 0, 0, 29, 0, 14, [6], 0, 0),
    (10, 4, 0, 0, 1, 30, 0, 14, [6], 0, 0),
    (10, 5, 0, 0, 0, 29, 0, 14, [6], 0, 0),
    (10, 5, 0, 0, 1, 30, 0, 14, [6], 0, 0)
  ]
  | 29 => [
    (12, 1, 0, 0, 0, 30, 2, 14, [7], 0, 0),
    (12, 1, 0, 0, 1, 31, 2, 14, [7], 0, 0),
    (12, 2, 0, 0, 0, 30, 0, 11, [5, 8], 0, 0),
    (12, 2, 0, 0, 1, 31, 0, 11, [5, 8], 0, 0),
    (12, 2, 0, 0, 2, 32, 0, 14, [5, 7], 0, 0),
    (12, 3, 0, 0, 0, 30, 2, 11, [5, 8], 0, 0),
    (12, 3, 0, 0, 1, 31, 2, 11, [5, 8], 0, 0),
    (12, 3, 0, 0, 2, 32, 0, 14, [5, 7], 0, 0),
    (12, 4, 0, 0, 0, 30, 1, 11, [5, 8], 0, 0),
    (12, 4, 0, 0, 1, 31, 2, 11, [4, 8], 0, 0),
    (12, 4, 0, 0, 2, 32, 0, 14, [7], 0, 0),
    (12, 5, 0, 0, 0, 30, 6, 13, [7], 0, 0),
    (12, 5, 0, 0, 1, 31, 6, 13, [7], 0, 0),
    (12, 5, 0, 0, 2, 32, 0, 14, [7], 0, 0),
    (12, 6, 0, 0, 0, 30, 2, 14, [7], 0, 0),
    (12, 6, 0, 0, 1, 31, 2, 14, [7], 0, 0),
    (11, 2, 0, 0, 0, 30, 0, 10, [7], 0, 0),
    (11, 2, 0, 0, 1, 31, 0, 10, [7], 0, 0),
    (11, 3, 0, 0, 0, 30, 0, 10, [7], 0, 0),
    (11, 3, 0, 0, 1, 31, 0, 10, [7], 0, 0),
    (11, 4, 0, 0, 0, 30, 0, 14, [7], 0, 0),
    (11, 4, 0, 0, 1, 31, 0, 14, [7], 0, 0),
    (11, 5, 0, 0, 0, 30, 0, 14, [6], 0, 0),
    (11, 5, 0, 0, 1, 31, 0, 14, [6], 0, 0)
  ]
  | 31 => [
    (13, 2, 0, 0, 0, 32, 5, 15, [7], 0, 0),
    (13, 2, 0, 0, 1, 33, 5, 15, [7], 0, 0),
    (13, 3, 0, 0, 0, 32, 7, 15, [7], 0, 0),
    (13, 3, 0, 0, 1, 33, 7, 15, [7], 0, 0),
    (13, 4, 0, 0, 0, 32, 6, 15, [7], 0, 0),
    (13, 4, 0, 0, 1, 33, 6, 15, [7], 0, 0),
    (13, 5, 0, 0, 0, 32, 4, 15, [7], 0, 0),
    (13, 5, 0, 0, 1, 33, 4, 15, [7], 0, 0),
    (13, 6, 0, 0, 0, 32, 0, 15, [7], 0, 0),
    (13, 6, 0, 0, 1, 33, 0, 15, [7], 0, 0)
  ]
  | _ => []

def lookupT2Hint (k ck dcF dc2F e nCard : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat × Nat) →
    Option (Nat × Nat × List Nat × Nat × Nat)
  | [] => none
  | (k', ck', dc', dc2', e', n', hW, b, ds, ub, cA) :: rest =>
    if k'.beq k && ck'.beq ck && dc'.beq dcF && dc2'.beq dc2F && e'.beq e && n'.beq nCard then
      some (hW, b, ds, ub, cA)
    else lookupT2Hint k ck dcF dc2F e nCard rest

def cCheckT2Leaf (q k b nx pk lb strat ck dcF dc2F cap0 cap1 boxCap2 dropB e xPrime : Nat)
    (sameAB isW4Top : Bool) (dpA dpB : List (Nat × List Nat))
    (hints : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  cForceNat (nx + e - xPrime) fun nCard =>
    if cIsSpecialTier2 q k ck dcF dc2F e nCard then true
    else
      cForceNat (if dcF.beq 1 then 0 else xPrime) fun xLo =>
        if cCheckLeafPrecomp q k b nx pk lb strat cap0 cap1 boxCap2 ck e xPrime xLo false sameAB dpA dpB then true
        else
          match lookupT2Hint k ck dcF dc2F e nCard hints with
          | some (hW, bH, ds, ub, cA) =>
            let ubOk := ub.beq 0 || (dcF.beq 0 && dc2F.beq 0)
            let cAOk := cA.beq 0 || (isW4Top && xPrime.beq 0 && e.ble 1)
            let cap2Use := if cA.beq 1 then ck else boxCap2
            ubOk && cAOk &&
            cCheckPointWith q k pk lb strat cap0 cap1 cap2Use ck e nCard xLo xPrime hW bH false (ub.beq 1) ck dropB ds
          | none => false

def cBisectT2 (q k b nx pk lb strat ck dcF dc2F cap0 cap1 boxCap2 dropB : Nat)
    (sameAB isW4Top : Bool) (dpA dpB : List (Nat × List Nat))
    (hints : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat × Nat)) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, e0, e1, x0, x1 =>
    cForceNat (nx + e1 - 1) fun xMax =>
      if xMax.blt x0 then true
      else
        cForceNat (cNatMin x1 xMax) fun x1' =>
          if e1.blt e0 || x1'.blt x0 then true
          else
            cForceNat (if dcF.beq 1 then 0 else x0) fun xEval =>
              if cCheckShiftedBox q k b nx pk lb strat boxCap2 ck e0 e1 x0 x1' xEval false sameAB dpA dpB then true
              else if e0.beq e1 && x0.beq x1' then
                cCheckT2Leaf q k b nx pk lb strat ck dcF dc2F cap0 cap1 boxCap2 dropB e0 x0 sameAB isW4Top dpA dpB hints
              else if e0.blt e1 then
                cForceNat ((e0 + e1) / 2) fun em =>
                  cBisectT2 q k b nx pk lb strat ck dcF dc2F cap0 cap1 boxCap2 dropB sameAB isW4Top dpA dpB hints fuel e0 em x0 x1' &&
                  cBisectT2 q k b nx pk lb strat ck dcF dc2F cap0 cap1 boxCap2 dropB sameAB isW4Top dpA dpB hints fuel (em + 1) e1 x0 x1'
              else if x0.beq 0 && (2).ble x1' then
                cBisectT2 q k b nx pk lb strat ck dcF dc2F cap0 cap1 boxCap2 dropB sameAB isW4Top dpA dpB hints fuel e0 e1 0 0 &&
                cBisectT2 q k b nx pk lb strat ck dcF dc2F cap0 cap1 boxCap2 dropB sameAB isW4Top dpA dpB hints fuel e0 e1 1 x1'
              else
                cForceNat ((x0 + x1') / 2) fun xm =>
                  cBisectT2 q k b nx pk lb strat ck dcF dc2F cap0 cap1 boxCap2 dropB sameAB isW4Top dpA dpB hints fuel e0 e1 x0 xm &&
                  cBisectT2 q k b nx pk lb strat ck dcF dc2F cap0 cap1 boxCap2 dropB sameAB isW4Top dpA dpB hints fuel e0 e1 (xm + 1) x1'

def cCheckT2Dc2 (q k b a1 lb0 strat ck dcF dc2F pk : Nat) (sameAB : Bool)
    (useDpA useDpB : List (Nat × List Nat))
    (hints : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  cForceNat (lb0 + dc2F) fun lb =>
    if q.ble lb then true
    else
      cForceNat (q + 1 - a1 - dcF) fun nx =>
        cForceNat (q - 1 - lb) fun eHi =>
          cForceBool (strat.beq 2 && k.beq (b - 1) && dcF.beq 0 && dc2F.beq 0 && q.ble 24) fun isW4Top =>
            cForceNat (if dcF.beq 1 then q else ck) fun cap1 =>
              cForceNat (if dcF.beq 1 || dc2F.beq 1 || (strat.beq 2 && k.beq (b - 1)) then q else ck) fun boxCap2 =>
                cForceNat (if dcF.beq 0 && dc2F.beq 0 then
                    if strat.beq 2 && k.beq (b - 1) then (if (2 * ck).blt b then 1 else 0)
                    else 1
                  else 0) fun dropB =>
                  cBisectT2 q k b nx pk lb strat ck dcF dc2F ck cap1 boxCap2 dropB sameAB isW4Top useDpA useDpB hints 18 0 eHi 0 (nx + eHi - 1)

def cCheckT2Dc (q k b a1 lb0 strat ck dcF pk : Nat) (sameAB : Bool)
    (useDpA useDpB : List (Nat × List Nat))
    (hints : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  cForceNat (q + 1 - a1 - dcF) fun nx =>
    cForceNat (q - 1 - lb0) fun eHi =>
      if cCheckShiftedBox q k b nx pk lb0 strat q ck 0 eHi 0 (nx + eHi - 1) 0 false sameAB useDpA useDpB then true
      else
        cCheckT2Dc2 q k b a1 lb0 strat ck dcF 0 pk sameAB useDpA useDpB hints &&
        cCheckT2Dc2 q k b a1 lb0 strat ck dcF 1 pk sameAB useDpA useDpB hints

def cCheckT2CkList (q k b a1 lb0 strat : Nat) (sameAB : Bool)
    (dpPAltA dpPAltB : List (Nat × List Nat))
    (hints : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat × Nat)) :
    List (Nat × List (Nat × List Nat) × List (Nat × List Nat)) → Bool
  | [] => true
  | (ck, dpCkA, dpCkB) :: rest =>
    if (k / 2).blt ck then true
    else
      cForceNat (cPMin q ck k) fun pk =>
        cForceNat (q + 1 - a1) fun nx0 =>
          cForceNat (q - 1 - lb0) fun eHi0 =>
            let okCk :=
              if cCheckShiftedBox q k b nx0 pk lb0 strat q ck 0 eHi0 0 (nx0 + eHi0 - 1) 0 false sameAB dpPAltA dpPAltB then true
              else
                cCheckT2Dc q k b a1 lb0 strat ck 0 pk sameAB dpCkA dpCkB hints &&
                cCheckT2Dc q k b a1 lb0 strat ck 1 pk sameAB dpPAltA dpPAltB hints
            okCk && cCheckT2CkList q k b a1 lb0 strat sameAB dpPAltA dpPAltB hints rest

def cCheckT2K (q k b strat : Nat) (sameAB : Bool)
    (dpPAltA dpPAltB : List (Nat × List Nat))
    (ckList : List (Nat × List (Nat × List Nat) × List (Nat × List Nat)))
    (hints : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  cForceNat (if strat.beq 2 && b.ble (k + 1) then 1 else 0) fun a1 =>
    cForceNat (if strat.beq 0 then (if k.beq (b - 1) then 1 else 0)
      else if strat.beq 2 then (if b.ble (k + 2) then 1 else 0)
      else 0) fun a2 =>
      cForceNat (q + 1 - a1) fun nx0 =>
        cForceNat (a2 - a1) fun lb0 =>
          if lb0.beq 0 && nx0.beq (q + 1) && cCheckLowDepthRS q k then true
          else
            cForceNat (q - 1 - lb0) fun eHi0 =>
              if cCheckShiftedBox q k b nx0 ((q + 1) * k) lb0 strat q 0 0 eHi0 0 (nx0 + eHi0 - 1) 0 true sameAB dpPAltA dpPAltB then true
              else cCheckT2CkList q k b a1 lb0 strat sameAB dpPAltA dpPAltB hints ckList

def cCheckT2KDown (q b strat : Nat) (sameAB : Bool)
    (hints : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat × Nat)) :
    Nat → List (Nat × List Nat) → List (Nat × List Nat) →
    List (Nat × List (Nat × List Nat) × List (Nat × List Nat)) → Bool
  | 0, _, _, _ => true
  | k + 1, dpPAltA, dpPAltB, ckList =>
    cCheckT2K q (k + 1) b strat sameAB dpPAltA dpPAltB ckList hints &&
    match k with
    | 0 => true
    | _ + 1 =>
      cForceTailTbl dpPAltA fun dpA' =>
        cForceTailCkList sameAB ckList fun ckList' =>
          if sameAB then cCheckT2KDown q b strat true hints k dpA' dpA' ckList'
          else cForceTailTbl dpPAltB fun dpB' => cCheckT2KDown q b strat false hints k dpA' dpB' ckList'

def cBuildCkList (q b strat kMax : Nat) (sameAB : Bool) (ds : List Nat) :
    Nat → Nat → List (Nat × List (Nat × List Nat) × List (Nat × List Nat))
  | 0, _ => []
  | rem + 1, ck =>
    cForceTbl (ds.map (fun d => (d, (cDpMonoList q d (q - b) (q + 1 - d) strat ck ck false kMax).reverse))) fun dpA =>
      if sameAB then
        (ck, dpA, dpA) :: cBuildCkList q b strat kMax true ds rem (ck + 1)
      else
        cForceTbl (ds.map (fun d => (d, (cDpMonoList q d b (q + 1 - d) strat ck ck false kMax).reverse))) fun dpB =>
          (ck, dpA, dpB) :: cBuildCkList q b strat kMax false ds rem (ck + 1)

def cCheckTier2Q (q : Nat) : Bool :=
  cForceNat (q / 2) fun b =>
    cForceNat (cTier2Strat q) fun strat =>
      cForceNat (cTier2KMax q) fun kMax =>
        cForceBool ((q - b).beq b) fun sameAB =>
          cForceNatList (cRectDsT2 q) fun ds =>
            let hints := tier2HintsFor q
            cForceTbl (ds.map (fun d => (d, (cDpMonoList q d (q - b) (q + 1 - d) strat q q false kMax).reverse))) fun dpPAltA =>
              cForceCkList sameAB (cBuildCkList q b strat kMax sameAB ds (kMax / 2 + 1) 0) fun ckList =>
                if sameAB then
                  cCheckT2KDown q b strat true hints kMax dpPAltA dpPAltA ckList
                else
                  cForceTbl (ds.map (fun d => (d, (cDpMonoList q d b (q + 1 - d) strat q q false kMax).reverse))) fun dpPAltB =>
                    cCheckT2KDown q b strat false hints kMax dpPAltA dpPAltB ckList

def cCheckRange (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, q => f q && cCheckRange f rem (q + 1)

def cCheckList (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | q :: qs => f q && cCheckList f qs

/-! ### 8. Standalone Special Certificate Verifiers (LP-Dual, `i₁`-Split, `Weapon 6D`, Case B2b) -/

/-- **8A. 3-Line LP-Dual Verifier (ZERO Weapon 6, ZERO layer-distribution assumption!):**
Computes the antitone dual vector `y_j = min(y_{j-1}, g_reg(j), g_fan(j) - β)` for `j < k` and
`y_k = min(y_{k-1}, g_reg(k))`, verifying `∑ ΔP_min(j) · y_j + c_k (q + 1) β + hW · s > W(W - 1)`. -/
def cDualSumAux (q k b nCard hW loss strat ck beta : Nat) (sameAB : Bool) :
    Nat → Nat → List Nat → List Nat → List Nat → List Nat → Nat → Bool → Nat → Nat
  | 0, _, _, _, _, _, _, _, acc => acc
  | rem + 1, j, da, db, daf, dbf, prevY, isFirst, acc =>
    let daV := match da with | [] => 0 | x :: _ => x
    let dbV := match db with | [] => 0 | x :: _ => x
    let dafV := match daf with | [] => 0 | x :: _ => x
    let dbfV := match dbf with | [] => 0 | x :: _ => x
    let daT := match da with | [] => [] | _ :: xs => xs
    let dbT := match db with | [] => [] | _ :: xs => xs
    let dafT := match daf with | [] => [] | _ :: xs => xs
    let dbfT := match dbf with | [] => [] | _ :: xs => xs
    cForceNat (cNatMax (cEllGen q k (q - b) nCard hW loss strat ck ck ck false j) daV) fun ga =>
      cForceNat (if sameAB then ga + ga
                 else ga + cNatMax (cEllGen q k b nCard hW loss strat ck ck ck false j) dbV) fun gj =>
        cForceNat (if rem.beq 0 then
            (if isFirst then gj else cNatMin prevY gj)
          else
            cForceNat (cNatMax (cEllGen q k (q - b) nCard hW loss strat (ck - 1) (ck - 1) (ck - 1) true j) dafV) fun gfa =>
              cForceNat (if sameAB then gfa + gfa
                         else gfa + cNatMax (cEllGen q k b nCard hW loss strat (ck - 1) (ck - 1) (ck - 1) true j) dbfV) fun gfj =>
                cForceNat (cNatMin gj (gfj - beta)) fun v =>
                  if isFirst then v else cNatMin prevY v) fun yj =>
          cForceNat (acc + cDPMin q ck j * yj) fun acc' =>
            cDualSumAux q k b nCard hW loss strat ck beta sameAB rem (j + 1) daT dbT dafT dbfT yj false acc'

def cCheckDual3Line (q k strat ck e nCard hW b : Nat) (ds : List Nat) (beta : Nat) : Bool :=
  hW.ble nCard && nCard.ble (q + 1) && (1).ble b && b.blt q && (1).ble ck &&
  (2 * ck).blt (q / 2) && cAllDsValid q nCard hW ds &&
  cForceBool ((q - b).beq b) fun sameAB =>
    cForceNatList (cDeltaList q k (q - b) nCard hW e strat ck ck false ds (cZeros k)).reverse fun da =>
      cForceNatList (cDeltaList q k (q - b) nCard hW e strat (ck - 1) (ck - 1) true ds (cZeros k)).reverse fun daf =>
        cForceNatList (if sameAB then da else (cDeltaList q k b nCard hW e strat ck ck false ds (cZeros k)).reverse) fun db =>
          cForceNatList (if sameAB then daf else (cDeltaList q k b nCard hW e strat (ck - 1) (ck - 1) true ds (cZeros k)).reverse) fun dbf =>
            cForceNat (cDualSumAux q k b nCard hW e strat ck beta sameAB k 1 da db daf dbf 0 true 0) fun base =>
              cForceNat (if hW.beq 0 then 0 else
                  cForceNat (cSReachNested q (q - b) nCard hW e ds 0) fun sA =>
                    cForceNat (if sameAB then sA else cSReachNested q b nCard hW e ds 0) fun sB =>
                      hW * (sA + sB)) fun stot =>
                cForceNat (cPMin q ck k + hW) fun u =>
                  (u * (u - 1)).blt (base + ck * (q + 1) * beta + stot)

/-- **8B. Exact `i₁`-Split Standard `NestedSuperRelV` Verifier (ZERO Weapon 6!):**
For `c_k = 1`, splits on `i₁ = min {i : N₁ ∩ L_i ≠ ∅} ∈ [1..k-1]`, giving:
- Sharp prefix floor `ΔP(j) = q + 1` for `j ≠ i₁ + 1` and `q` for `j = i₁ + 1` (`completeFansIn(S(i₁-1)) = 0`),
- `N₁ ⊆ L_{i₁..k-1}` (`q + 1` vertices with `P_fan(cap = 0)`),
- Disjoint `A₀ = T₁ ∪ outN(t_sink) ⊆ S(i₁ + 2)` (`2q + 1` vertices if `i₁ + 2 ≤ k - 1`, else `T₁ ⊆ S(i₁ + 1)` of size `q`, all with `P_reg(cap = 0)`). -/
def cI1Accum (q k b nCard hW loss strat i1 : Nat) (sameAB : Bool) :
    Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
    Nat → Nat → Bool → Nat → Bool → Nat × Nat × Nat
  | 0, _, _, _, _, _, _, _, acc, mFan, _, mA0, _ => (acc, mFan, mA0)
  | rem + 1, j, da, db, daf, dbf, da0, db0, acc, mFan, fFan, mA0, fA0 =>
    let daV := match da with | [] => 0 | x :: _ => x
    let dbV := match db with | [] => 0 | x :: _ => x
    let dafV := match daf with | [] => 0 | x :: _ => x
    let dbfV := match dbf with | [] => 0 | x :: _ => x
    let da0V := match da0 with | [] => 0 | x :: _ => x
    let db0V := match db0 with | [] => 0 | x :: _ => x
    let daT := match da with | [] => [] | _ :: xs => xs
    let dbT := match db with | [] => [] | _ :: xs => xs
    let dafT := match daf with | [] => [] | _ :: xs => xs
    let dbfT := match dbf with | [] => [] | _ :: xs => xs
    let da0T := match da0 with | [] => [] | _ :: xs => xs
    let db0T := match db0 with | [] => [] | _ :: xs => xs
    cForceNat (cNatMax (cEllGen q k (q - b) nCard hW loss strat 1 1 1 false j) daV) fun ga =>
      cForceNat (if sameAB then ga + ga
                 else ga + cNatMax (cEllGen q k b nCard hW loss strat 1 1 1 false j) dbV) fun gj =>
        cForceNat (if j.beq (i1 + 1) then q else q + 1) fun dPj =>
          cForceNat (acc + dPj * gj) fun acc' =>
            let (mFan', fFan') :=
              if i1.ble j && j.blt k then
                cForceNat (cNatMax (cEllGen q k (q - b) nCard hW loss strat 0 0 0 true j) dafV) fun gfa =>
                  cForceNat (if sameAB then gfa + gfa
                             else gfa + cNatMax (cEllGen q k b nCard hW loss strat 0 0 0 true j) dbfV) fun gfj =>
                    let df := gfj - gj
                    (if fFan then df else cNatMin mFan df, false)
              else (mFan, fFan)
            let a0Max := if (i1 + 2).blt k then i1 + 2 else if (i1 + 1).blt k then i1 + 1 else 0
            let (mA0', fA0') :=
              if (1).ble a0Max && j.ble a0Max then
                cForceNat (cNatMax (cEllGen q k (q - b) nCard hW loss strat 0 0 0 false j) da0V) fun g0a =>
                  cForceNat (if sameAB then g0a + g0a
                             else g0a + cNatMax (cEllGen q k b nCard hW loss strat 0 0 0 false j) db0V) fun g0j =>
                    let d0 := g0j - gj
                    (if fA0 then d0 else cNatMin mA0 d0, false)
              else (mA0, fA0)
            cI1Accum q k b nCard hW loss strat i1 sameAB rem (j + 1) daT dbT dafT dbfT da0T db0T acc' mFan' fFan' mA0' fA0'

def cCheckI1Std (q k strat e nCard i1 hW b : Nat) (ds : List Nat) : Bool :=
  hW.ble nCard && nCard.ble (q + 1) && (1).ble b && b.blt q && (1).ble i1 && i1.blt k &&
  (2).blt (q / 2) && cAllDsValid q nCard hW ds &&
  cForceBool ((q - b).beq b) fun sameAB =>
    cForceNatList (cDeltaList q k (q - b) nCard hW e strat 1 1 false ds (cZeros k)).reverse fun da =>
      cForceNatList (cDeltaList q k (q - b) nCard hW e strat 0 0 true ds (cZeros k)).reverse fun daf =>
        cForceNatList (cDeltaList q k (q - b) nCard hW e strat 0 0 false ds (cZeros k)).reverse fun da0 =>
          cForceNatList (if sameAB then da else (cDeltaList q k b nCard hW e strat 1 1 false ds (cZeros k)).reverse) fun db =>
            cForceNatList (if sameAB then daf else (cDeltaList q k b nCard hW e strat 0 0 true ds (cZeros k)).reverse) fun dbf =>
              cForceNatList (if sameAB then da0 else (cDeltaList q k b nCard hW e strat 0 0 false ds (cZeros k)).reverse) fun db0 =>
                match cI1Accum q k b nCard hW e strat i1 sameAB k 1 da db daf dbf da0 db0 0 0 true 0 true with
                | (base, mFan, mA0) =>
                  cForceNat base fun base' =>
                    cForceNat mFan fun mFan' =>
                      cForceNat mA0 fun mA0' =>
                        cForceNat (if (i1 + 2).blt k then 2 * q + 1 else if (i1 + 1).blt k then q else 0) fun a0Size =>
                          cForceNat (if hW.beq 0 then 0 else
                              cForceNat (cSReachNested q (q - b) nCard hW e ds 0) fun sA =>
                                cForceNat (if sameAB then sA else cSReachNested q b nCard hW e ds 0) fun sB =>
                                  hW * (sA + sB)) fun stot =>
                            cForceNat ((q + 1) * k - 1 + hW) fun u =>
                              (u * (u - 1)).blt (base' + (q + 1) * mFan' + a0Size * mA0' + stot)

/-- **8C. Exact Mirror of `Weapon6EvenClose.lean` (`Sink` + 7-Way `Weapon 6D` + Optional `i₁`-Split):** -/
@[inline] def cBillSink (_q loss hW d : Nat) : Nat :=
  cForceNat (cNatMax hW (cNatMax 1 d)) fun h =>
    (h - hW) + h * (d - (loss + 1))

@[inline] def cBillFullCollar (q loss hW d : Nat) : Nat :=
  (q + 1 - hW) + (q + 1) * (d - (loss + 1))

def cDeltaListSink (q k R hW loss cap : Nat) (isFan : Bool) : List Nat → List Nat → List Nat
  | [], acc => acc
  | d :: ds, acc =>
    cForceNat (cNatMax hW (cNatMax 1 d)) fun h =>
      cForceNat (cBillSink q loss hW d) fun bl =>
        let row := cSubList bl (cDpMonoList q d R (q + 1 - h) 2 cap cap isFan k)
        cDeltaListSink q k R hW loss cap isFan ds (cMaxLists acc row)

def cSReachSink (q R hW loss : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc =>
    cForceNat (cDpIter q d R 0 0 - cBillSink q loss hW d) fun v =>
      cSReachSink q R hW loss ds (cNatMax acc v)

def cCheckW6DSink (q k ck loss hW b : Nat) (ds : List Nat) : Bool :=
  hW.ble (q + 1) && (1).ble b && b.blt q && (ck.beq 0 || (2 * ck).blt (q / 2)) && cAllDsValid q (q + 1) hW ds &&
  cForceBool ((q - b).beq b) fun sameAB =>
    cForceNatList (cDeltaListSink q k (q - b) hW loss ck false ds (cZeros k)).reverse fun da =>
      cForceNatList (if sameAB then da else (cDeltaListSink q k b hW loss ck false ds (cZeros k)).reverse) fun db =>
        match cAccumSum q k b (q + 1) hW loss 2 ck ck ck ck false sameAB k 1 da db 0 0 with
        | (lhs, _) =>
          cForceNat lhs fun lhs' =>
            cForceNat (if (0).blt ck && (2).ble k then
                cForceNatList (cDeltaListSink q k (q - b) hW loss (ck - 1) true ds (cZeros k)).reverse fun daf =>
                  cForceNatList (if sameAB then daf else (cDeltaListSink q k b hW loss (ck - 1) true ds (cZeros k)).reverse) fun dbf =>
                    ck * (q + 1) * cMinBoostDiff q k b (q + 1) hW loss 2 ck ck ck (ck - 1) (ck - 1) (ck - 1) sameAB (k - 1) 1 da db daf dbf 0 true
              else 0) fun boost =>
              cForceNat (if hW.beq 0 then 0 else
                  cForceNat (cSReachSink q (q - b) hW loss ds 0) fun sA =>
                    cForceNat (if sameAB then sA else cSReachSink q b hW loss ds 0) fun sB =>
                      hW * (sA + sB)) fun stot =>
                cForceNat (cPMin q ck k + hW) fun u =>
                  (u * (u - 1)).blt (lhs' + boost + stot)

def cDeltaListNoSink (q k R hW loss cap : Nat) (isFan : Bool) : List Nat → List Nat → List Nat
  | [], acc => acc
  | d :: ds, acc =>
    cForceNat (cNatMax hW (cNatMax 1 d)) fun h =>
      cForceNat (cBillNested q loss (q + 1) hW d) fun blHd =>
        cForceNat (cBillFullCollar q loss hW d) fun blFc =>
          let row1 := cSubList blHd (cDpMonoList q d R (q + 1 - h) 2 cap cap isFan k)
          let row2 := cSubList blFc (cDpMonoList q d R 0 2 cap cap isFan k)
          cDeltaListNoSink q k R hW loss cap isFan ds (cMaxLists acc (cMaxLists row1 row2))

@[inline] def cDpMono1 (q d R nmh ck : Nat) : Nat :=
  cNatMax (cDpRaw q d R nmh 2 ck ck false 0) (cDpRaw q d R nmh 2 ck ck false 1)

def cReachNoSink (q R hW loss ck : Nat) :
    List Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat
  | [], rStd, rB1, rB2b, rCh1, rCh3 => (rStd, cNatMax rStd rB1, cNatMax rStd rB2b, rCh1, rCh3)
  | d :: ds, rStd, rB1, rB2b, rCh1, rCh3 =>
    cForceNat (cNatMax hW (cNatMax 1 d)) fun h =>
      cForceNat (cBillNested q loss (q + 1) hW d) fun blHd =>
        cForceNat (cBillFullCollar q loss hW d) fun blFc =>
          cForceNat (cPReg q 2 ck 2) fun p02 =>
            cForceNat (cNatMax (cDpIter q d 1 0 d) (1 + cNatMax d h)) fun m2Hd =>
              cForceNat ((if R.beq 1 then d else cDpIter q d (R - 2) d m2Hd) - blHd) fun vStdHd =>
                cForceNat (cNatMax (cDpIter q d 1 0 d) (q + 2)) fun m2Fc =>
                  cForceNat (cNatMax (cDpIter q d 1 d m2Fc) (1 + p02 - (q - loss))) fun m3Fc =>
                    cForceNat ((if R.beq 1 then d else if R.beq 2 then m2Fc else cDpIter q d (R - 3) m2Fc m3Fc) - blFc) fun vStdFc =>
                      cForceNat (1 + cDpMono1 q d (R - 1) (q + 1 - h) ck - blHd) fun vB1Hd =>
                        cForceNat (1 + cDpMono1 q d (R - 1) 0 ck - blFc) fun vB1Fc =>
                          cForceNat (cNatMax (cDpIter q d 1 d m2Fc) (1 + p02 - (q + 1 - h))) fun m3B2Hd =>
                            cForceNat ((if R.beq 1 then d else if R.beq 2 then m2Fc else cDpIter q d (R - 3) m2Fc m3B2Hd) - blHd) fun vB2Hd =>
                              cForceNat (cNatMax (cDpIter q d 1 d m2Fc) (1 + p02)) fun m3B2Fc =>
                                cForceNat ((if R.beq 1 then d else if R.beq 2 then m2Fc else cDpIter q d (R - 3) m2Fc m3B2Fc) - blFc) fun vB2Fc =>
                                  cForceNat (cDpIter q d (R - 1) 0 (cNatMax d (q - 1))) fun c1Raw =>
                                    cForceNat (cDpIter q d (R - 1) 0 (cNatMax d (q + 1))) fun c3Raw =>
                                      cReachNoSink q R hW loss ck ds
                                        (cNatMax rStd (cNatMax vStdHd vStdFc))
                                        (cNatMax rB1 (cNatMax vB1Hd vB1Fc))
                                        (cNatMax rB2b (cNatMax vB2Hd vB2Fc))
                                        (cNatMax rCh1 (cNatMax (c1Raw - blHd) (c1Raw - blFc)))
                                        (cNatMax rCh3 (cNatMax (c3Raw - blHd) (c3Raw - blFc)))

/-- Verifies a single branch `brIdx ∈ 0..6` of `Weapon6EvenClose.closed_layer_noSink_weapon6D_sum`
(`0=B1_all, 1=B2b_one, 2=B2a_i, 3=B2a_ii, 4=B12_i, 5=B12_ii, 6=B12_iii`), with optional `i₁`-split (`i1 > 0`). -/
def cCheckW6DBranch (q k ck loss hW b : Nat) (ds : List Nat) (brIdx i1 : Nat) : Bool :=
  (1).ble hW && hW.ble (q + 1) && (2).ble b && (b + 2).ble q &&
  (ck.beq 0 || (2 * ck).blt (q / 2)) && cAllDsValid q (q + 1) hW ds &&
  (i1.beq 0 || (ck.beq 1 && i1.blt k)) &&
  cForceBool ((q - b).beq b) fun sameAB =>
    cForceNatList (cDeltaListNoSink q k (q - b) hW loss ck false ds (cZeros k)).reverse fun da =>
      cForceNatList (if sameAB then da else (cDeltaListNoSink q k b hW loss ck false ds (cZeros k)).reverse) fun db =>
        let ug :=
          if (0).blt i1 then
            cForceNatList (cDeltaListNoSink q k (q - b) hW loss 0 true ds (cZeros k)).reverse fun daf =>
              cForceNatList (cDeltaListNoSink q k (q - b) hW loss 0 false ds (cZeros k)).reverse fun da0 =>
                cForceNatList (if sameAB then daf else (cDeltaListNoSink q k b hW loss 0 true ds (cZeros k)).reverse) fun dbf =>
                  cForceNatList (if sameAB then da0 else (cDeltaListNoSink q k b hW loss 0 false ds (cZeros k)).reverse) fun db0 =>
                    match cI1Accum q k b (q + 1) hW loss 2 i1 sameAB k 1 da db daf dbf da0 db0 0 0 true 0 true with
                    | (base, mFan, mA0) =>
                      let a0Size := if (i1 + 2).blt k then 2 * q + 1 else if (i1 + 1).blt k then q else 0
                      match cAccumSum q k b (q + 1) hW loss 2 ck ck ck ck false sameAB k 1 da db 0 0 with
                      | (_, gk') => (base + (q + 1) * mFan + a0Size * mA0, gk')
          else
            match cAccumSum q k b (q + 1) hW loss 2 ck ck ck ck false sameAB k 1 da db 0 0 with
            | (base, gk') =>
              let boost :=
                if (0).blt ck && (2).ble k then
                  cForceNatList (cDeltaListNoSink q k (q - b) hW loss (ck - 1) true ds (cZeros k)).reverse fun daf =>
                    cForceNatList (if sameAB then daf else (cDeltaListNoSink q k b hW loss (ck - 1) true ds (cZeros k)).reverse) fun dbf =>
                      ck * (q + 1) * cMinBoostDiff q k b (q + 1) hW loss 2 ck ck ck (ck - 1) (ck - 1) (ck - 1) sameAB (k - 1) 1 da db daf dbf 0 true
                else 0
              (base + boost, gk')
        match ug with
        | (uSum, gk) =>
          cForceNat uSum fun uSum' =>
            cForceNat gk fun gk' =>
              match cReachNoSink q (q - b) hW loss ck ds 0 0 0 0 0 with
              | (raStd, raB1, raB2b, raCh1, raCh3) =>
                match (if sameAB then (raStd, raB1, raB2b, raCh1, raCh3) else cReachNoSink q b hW loss ck ds 0 0 0 0 0) with
                | (rbStd, rbB1, rbB2b, rbCh1, rbCh3) =>
                  cForceNat (raStd + rbStd) fun sStd =>
                    cForceNat (raB1 + rbB1) fun sB1 =>
                      cForceNat (raB2b + rbB2b) fun sB2b =>
                        cForceNat (cNatMax (cEllGen q k (q - b) (q + 1) hW loss 2 ck ck ck false k) raCh1 +
                                   cNatMax (cEllGen q k b (q + 1) hW loss 2 ck ck ck false k) rbCh1) fun gCh1 =>
                          cForceNat (cNatMax (cEllGen q k (q - b) (q + 1) hW loss 2 ck ck ck false k) raCh3 +
                                     cNatMax (cEllGen q k b (q + 1) hW loss 2 ck ck ck false k) rbCh3) fun gCh3 =>
                            cForceNat (gCh1 - gk') fun d1 =>
                              cForceNat (gCh3 - gk') fun d3 =>
                                cForceNat (if brIdx.beq 0 then uSum' + hW * sB1
                                  else if brIdx.beq 1 then uSum' + d3 + hW * sB2b
                                  else if brIdx.beq 2 then uSum' + 3 * d1 + hW * sStd
                                  else if brIdx.beq 3 then
                                    cForceNat ((hW * ((q + 2) / 2) + q) / (q + 1)) fun nhit =>
                                      uSum' + d3 + d1 + nhit * sB2b + (hW - nhit) * sStd
                                  else if brIdx.beq 4 then uSum' + 2 * d1 + sB1 + (hW - 1) * sStd
                                  else if brIdx.beq 5 then uSum' + d3 + sB1 + (hW - 1) * cNatMin sB1 sB2b
                                  else
                                    cForceNat ((hW * (q - 1) + q) / (q + 1)) fun na =>
                                      uSum' + d1 + na * sB1 + (hW - na) * sStd) fun lhs =>
                                  cForceNat (cPMin q ck k + hW) fun u =>
                                    (u * (u - 1)).blt lhs

/-- **8D. Case B2b (`b + 1 ≤ m ≤ N - 1`, `N ∈ {q, q + 1}`) Verifier:**
Any subset `S ⊆ M = N' ∩ N` of size `h_b = max 1 (N + b - (q + 1)) ≤ b < m` achieves out-degree
`≥ b` on EVERY vertex of `U ∪ S` (ZERO deficiency, ZERO peel, `|U ∪ S| - |U| = h_b ≤ b`, `N - h_b = b + 1`),
using unconditional `P_low = P_alt` and `D(D + 1)` `P₀` LHS! -/
def cCaseBSumAux (q k b : Nat) : Nat → Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, j, dpRev, acc =>
    let dm := match dpRev with | [] => 0 | m :: _ => m - b
    let dpT := match dpRev with | [] => [] | _ :: xs => xs
    cForceNat (cNatMax (cEllGen q k b (q + 1) 0 0 1 q q q false j) dm) fun gh =>
      cForceNat (acc + (q + 1) * (2 * gh)) fun acc' =>
        cCaseBSumAux q k b rem (j + 1) dpT acc'

def cCheckCaseBHighM (q : Nat) : Bool :=
  cForceNat (q / 2) fun b =>
    cForceNat (b - 1) fun k =>
      cForceNatList (cDpMonoList q b b (b + 1) 1 q q false k).reverse fun dpRev =>
        cForceNat ((q + 1) * k) fun pk =>
          (pk * (pk - 1)).blt (cCaseBSumAux q k b k 1 dpRev 0)

/-! ### 9. Kernel-Verified Theorems Covering ALL `9 ≤ q ≤ 363` (ZERO `native_decide`!) -/

-- Tier 0A: ALL 112 ≤ q ≤ 363 (252 values, both parities, zero-dpIter O(1)!)
theorem cert_tier0A_112_363 : cCheckRange (cCheckQFastRS true) 252 112 = true := by decide +kernel

-- Tier 0B: ALL 88 ≤ q ≤ 111 (24 values, both parities, zero-k-loop exact dpRaw!)
theorem cert_tier0B_88_111 : cCheckRange (cCheckQFastRS false) 24 88 = true := by decide +kernel

-- Tier 1: Pure-P_alt D(D+1) reduction (even 30..86 & odd 33..87, chunked for fast kernel checking!)
theorem cert_tier1_30_45 :
    cCheckList cCheckTier1Q [30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] = true := by
  decide +kernel

theorem cert_tier1_46_66 : cCheckRange cCheckTier1Q 21 46 = true := by decide +kernel

theorem cert_tier1_67_87 : cCheckRange cCheckTier1Q 21 67 = true := by decide +kernel

-- Tier 2: Full fan-budget induction (odd 9..31 & even 10..28, chunked for < 5s per theorem!)
theorem cert_tier2_9_13 : cCheckList cCheckTier2Q [9, 10, 11, 12, 13] = true := by decide +kernel

theorem cert_tier2_14_16 : cCheckList cCheckTier2Q [14, 15, 16] = true := by decide +kernel

theorem cert_tier2_17_19 : cCheckList cCheckTier2Q [17, 18, 19] = true := by decide +kernel

theorem cert_tier2_20_22 : cCheckList cCheckTier2Q [20, 21, 22] = true := by decide +kernel

theorem cert_tier2_23_25 : cCheckList cCheckTier2Q [23, 24, 25] = true := by decide +kernel

theorem cert_tier2_26_31 : cCheckList cCheckTier2Q [26, 27, 28, 29, 31] = true := by decide +kernel

-- Standalone Special Certificates (13 singletons + Case B2b!)
theorem cert_dual_3line :
    cCheckDual3Line 16 7 2 2 1 17 4 7 [3, 4, 5] 8 = true ∧
    cCheckDual3Line 18 8 2 2 1 19 5 9 [4, 5] 7 = true ∧
    cCheckDual3Line 20 9 2 2 1 21 5 10 [4, 5] 6 = true ∧
    cCheckDual3Line 21 8 0 2 0 22 3 7 [2, 3, 6, 7] 6 = true := by decide +kernel

theorem cert_i1_std_q14 :
    cCheckI1Std 14 6 2 0 14 1 3 7 [3, 4] = true ∧
    cCheckI1Std 14 6 2 0 14 2 2 7 [2, 4] = true ∧
    cCheckI1Std 14 6 2 0 14 3 2 7 [2, 4] = true ∧
    cCheckI1Std 14 6 2 0 14 4 2 7 [2, 4] = true ∧
    cCheckI1Std 14 6 2 0 14 5 0 6 [3, 4] = true := by decide +kernel

theorem cert_i1_std_q16 :
    cCheckI1Std 16 7 2 0 16 1 3 7 [3, 4, 5] = true ∧
    cCheckI1Std 16 7 2 0 16 2 3 8 [3, 4] = true ∧
    cCheckI1Std 16 7 2 0 16 3 3 8 [3, 4] = true ∧
    cCheckI1Std 16 7 2 0 16 4 3 8 [3, 4] = true ∧
    cCheckI1Std 16 7 2 0 16 5 2 6 [2, 3, 5] = true ∧
    cCheckI1Std 16 7 2 0 16 6 0 7 [4] = true := by decide +kernel

theorem cert_i1_std_q19 :
    cCheckI1Std 19 7 0 0 20 1 3 6 [2, 3, 6] = true ∧
    cCheckI1Std 19 7 0 0 20 2 3 6 [2, 3, 6] = true ∧
    cCheckI1Std 19 7 0 0 20 3 3 6 [3, 6] = true ∧
    cCheckI1Std 19 7 0 0 20 4 3 6 [2, 6] = true ∧
    cCheckI1Std 19 7 0 0 20 5 2 6 [3, 6] = true ∧
    cCheckI1Std 19 7 0 0 20 6 0 7 [3, 5] = true := by decide +kernel

theorem cert_w6d_q12_ck0 :
    cCheckW6DSink 12 5 0 1 2 6 [3] = true ∧
    cCheckW6DBranch 12 5 0 1 3 5 [3, 4] 0 0 = true ∧
    cCheckW6DBranch 12 5 0 1 3 6 [3] 1 0 = true ∧
    cCheckW6DBranch 12 5 0 1 3 5 [3, 4] 2 0 = true ∧
    cCheckW6DBranch 12 5 0 1 3 6 [3] 3 0 = true ∧
    cCheckW6DBranch 12 5 0 1 3 5 [3, 4] 4 0 = true ∧
    cCheckW6DBranch 12 5 0 1 3 6 [3] 5 0 = true ∧
    cCheckW6DBranch 12 5 0 1 3 6 [3] 6 0 = true := by decide +kernel

theorem cert_w6d_q12_ck1 :
    cCheckW6DSink 12 5 1 1 3 6 [2, 3] = true ∧
    cCheckW6DBranch 12 5 1 1 4 5 [2, 4] 0 0 = true ∧
    cCheckW6DBranch 12 5 1 1 3 6 [2, 3] 1 0 = true ∧
    cCheckW6DBranch 12 5 1 1 4 5 [2, 4] 2 0 = true ∧
    cCheckW6DBranch 12 5 1 1 3 6 [2, 3] 3 0 = true ∧
    cCheckW6DBranch 12 5 1 1 4 5 [2, 4] 4 0 = true ∧
    cCheckW6DBranch 12 5 1 1 4 5 [2, 4] 5 0 = true ∧
    cCheckW6DBranch 12 5 1 1 3 6 [2, 3] 6 0 = true := by decide +kernel

theorem cert_w6d_q14_ck0 :
    cCheckW6DSink 14 6 0 1 2 7 [4] = true ∧
    cCheckW6DBranch 14 6 0 1 3 7 [3, 4] 0 0 = true ∧
    cCheckW6DBranch 14 6 0 1 3 7 [4] 1 0 = true ∧
    cCheckW6DBranch 14 6 0 1 3 7 [4] 2 0 = true ∧
    cCheckW6DBranch 14 6 0 1 3 7 [4] 3 0 = true ∧
    cCheckW6DBranch 14 6 0 1 3 7 [4] 4 0 = true ∧
    cCheckW6DBranch 14 6 0 1 3 7 [4] 5 0 = true ∧
    cCheckW6DBranch 14 6 0 1 3 7 [4] 6 0 = true := by decide +kernel

theorem cert_w6d_q14_ck1 :
    cCheckW6DSink 14 6 1 1 4 7 [2, 4] = true ∧
    cCheckW6DBranch 14 6 1 1 4 7 [3, 4] 0 0 = true ∧
    cCheckW6DBranch 14 6 1 1 4 7 [3, 4] 1 0 = true ∧
    cCheckW6DBranch 14 6 1 1 4 7 [3, 4] 2 0 = true ∧
    cCheckW6DBranch 14 6 1 1 4 7 [2, 4] 3 0 = true ∧
    cCheckW6DBranch 14 6 1 1 4 7 [3, 4] 4 0 = true ∧
    cCheckW6DBranch 14 6 1 1 4 7 [3, 4] 5 0 = true ∧
    cCheckW6DBranch 14 6 1 1 4 7 [3, 4] 6 0 = true := by decide +kernel

theorem cert_w6d_q18_ck1 :
    cCheckW6DSink 18 8 1 1 4 9 [3, 5] = true ∧
    cCheckW6DBranch 18 8 1 1 5 9 [4, 5] 0 0 = true ∧
    cCheckW6DBranch 18 8 1 1 4 9 [3, 4, 5] 1 0 = true ∧
    cCheckW6DBranch 18 8 1 1 5 9 [4, 5] 2 0 = true ∧
    cCheckW6DBranch 18 8 1 1 4 9 [3, 4, 5] 3 0 = true ∧
    cCheckW6DBranch 18 8 1 1 5 9 [4, 5] 4 0 = true ∧
    cCheckW6DBranch 18 8 1 1 5 9 [3, 5] 5 0 = true ∧
    cCheckW6DBranch 18 8 1 1 5 9 [3, 5] 6 0 = true := by decide +kernel

theorem cert_i1_w6d_q16_i1 :
    cCheckW6DSink 16 7 1 1 4 8 [3, 4] = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 0 1 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 1 1 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 2 1 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 3 1 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 4 1 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 5 1 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 6 1 = true := by decide +kernel

theorem cert_i1_w6d_q16_i2 :
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 0 2 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 1 2 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 2 2 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 3 2 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 4 2 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [3, 4] 5 2 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 6 2 = true := by decide +kernel

theorem cert_i1_w6d_q16_i3 :
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 0 3 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 1 3 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 2 3 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 3 3 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 4 3 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 5 3 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 6 3 = true := by decide +kernel

theorem cert_i1_w6d_q16_i4 :
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 0 4 = true ∧
    cCheckW6DBranch 16 7 1 1 3 8 [2, 4] 1 4 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 2 4 = true ∧
    cCheckW6DBranch 16 7 1 1 3 8 [2, 4] 3 4 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 4 4 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 5 4 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 6 4 = true := by decide +kernel

theorem cert_i1_w6d_q16_i5 :
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 0 5 = true ∧
    cCheckW6DBranch 16 7 1 1 3 8 [2, 4] 1 5 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 2 5 = true ∧
    cCheckW6DBranch 16 7 1 1 3 8 [2, 4] 3 5 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 4 5 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 5 5 = true ∧
    cCheckW6DBranch 16 7 1 1 4 8 [2, 4] 6 5 = true := by decide +kernel

theorem cert_i1_w6d_q16_i6 :
    cCheckW6DBranch 16 7 1 1 1 6 [3, 5] 0 6 = true ∧
    cCheckW6DBranch 16 7 1 1 1 6 [3, 5] 1 6 = true ∧
    cCheckW6DBranch 16 7 1 1 1 7 [3, 5] 2 6 = true ∧
    cCheckW6DBranch 16 7 1 1 1 7 [3, 5] 3 6 = true ∧
    cCheckW6DBranch 16 7 1 1 1 7 [3, 5] 4 6 = true ∧
    cCheckW6DBranch 16 7 1 1 1 6 [3, 5] 5 6 = true ∧
    cCheckW6DBranch 16 7 1 1 1 6 [3, 5] 6 6 = true := by decide +kernel

theorem cert_caseB_high_m :
    cCheckList cCheckCaseBHighM [12, 14, 16, 18, 20, 22, 24] = true := by decide +kernel

end LeanCH.Subdiagonal.GeneralCerts

/-- info: 'LeanCH.Subdiagonal.GeneralCerts.cert_tier0A_112_363' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.GeneralCerts.cert_tier0A_112_363
/-- info: 'LeanCH.Subdiagonal.GeneralCerts.cert_tier2_9_13' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.GeneralCerts.cert_tier2_9_13
/-- info: 'LeanCH.Subdiagonal.GeneralCerts.cert_dual_3line' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.GeneralCerts.cert_dual_3line
/-- info: 'LeanCH.Subdiagonal.GeneralCerts.cert_w6d_q14_ck1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.GeneralCerts.cert_w6d_q14_ck1
/-- info: 'LeanCH.Subdiagonal.GeneralCerts.cert_caseB_high_m' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.GeneralCerts.cert_caseB_high_m
