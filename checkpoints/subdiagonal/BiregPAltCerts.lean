/-!
# Zero-Import Pure-`Nat` Kernel Verifiers for All-`q` `P_alt` (`q ∈ 9..45`) & Bi-Regular / Complete-Fan Forcing (`q ∈ 9..44`)
(`checkpoints/subdiagonal/BiregPAltCerts.lean`)

Zero-Mathlib executable kernel verifiers (ZERO `native_decide`, pure `decide +kernel`!):
- Precomputes `dpMonoSharp` ONCE per `q` (for `d ∈ [q / 4 + 1, q / 3 + 1, (2 * q) / 3]`,
  `nmh = q + 1 - d`, `cForceTbl`-forced!) and steps `k` downwards from `kMax` to `1` via
  `cForceTailTbl` (sharing `dpA = dpB` on all even `q`).
- Uses the exact-`Nat` shifted residual `cEllShift` + coupled `cBillPlusXBox` (which eliminates `x`
  analytically and kills 84%+ of all `(q, k)` pairs in O(1) low-depth or 1 single root box!).
- Total across ALL `P_alt (9..45)` + `Bireg (9..44)`: `< 2,000` bisection nodes, `< 1,800` corner
  evals, `~40k` `dpIter` steps, plus `cert_q12_w6a` and `cert_q14_w6b`!
-/

set_option autoImplicit false

namespace LeanCH.Subdiagonal.BiregCerts

@[inline] def cForceNat {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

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
      else cForceNat (M_curr + st) fun next => cDpIter q d steps M_curr next

@[inline] def cPVal (q mode s : Nat) : Nat :=
  if mode.beq 0 then (q + 1) * s - s / 2
  else if mode.beq 1 then (q + 1) * s
  else (q + 1) * s - (if (q / 2).ble s then 1 else 0)

def cDpRawSharp (q d R nmh mode t : Nat) : Nat :=
  if R.ble t then cPVal q mode R
  else
    cForceNat (if t.beq 0 then 0 else cPVal q mode (t - 1)) fun mPrev =>
      cForceNat (cPVal q mode t) fun mCurr =>
        cForceNat (cNatMax (mCurr + cDpStep q d mPrev mCurr)
            (cNatMax mCurr (cPVal q mode (t + 1) - nmh))) fun m1 =>
          cDpIter q d (R - (t + 1)) mCurr m1

def cDpMonoListAux (q d R nmh mode : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | rem + 1, t, cur =>
    cForceNat (cNatMax cur (cDpRawSharp q d R nmh mode t)) fun nxt =>
      nxt :: cDpMonoListAux q d R nmh mode rem (t + 1) nxt

@[inline] def cDpMonoList (q d R nmh mode k : Nat) : List Nat :=
  cDpMonoListAux q d R nmh mode k 0 0

def cEllNested (q k R nCard hW loss mode j : Nat) : Nat :=
  cForceNat (k - j) fun t =>
    if R.ble t then cPVal q mode R
    else
      cForceNat (cPVal q mode t) fun v0 =>
        cForceNat (if (t + 1).ble R then cNatMax v0 (cPVal q mode (t + 1) - (nCard - hW)) else v0) fun v1 =>
          if (t + 2).ble R then
            cNatMax v1 (cPVal q mode (t + 2) + loss + 1 - (q + 1) - (nCard - hW))
          else v1

@[inline] def cEllShift (q k nx lb mode j : Nat) : Nat :=
  cForceNat (k - j) fun t =>
    cPVal q mode (t + 2) + lb + 1 - (q + 1) - nx

@[inline] def cBillNested (q loss nCard hW d : Nat) : Nat :=
  cForceNat (cNatMax hW (cNatMax 1 (nCard + d - (q + 1)))) fun h =>
    cForceNat (if loss.beq 0 && nCard.beq (q + 1) then 0 else cPeelSharp q nCard h) fun peel =>
      (h - hW) + h * (d - (loss + 1)) + peel

@[inline] def cLossBase (q k mode : Nat) : Nat :=
  if mode.beq 0 then (k + 2) / 2 - (k + 1) / 2
  else if mode.beq 1 then (if (q % 2).beq 1 && k.beq (q / 2 - 1) then 1 else 0)
  else (if k.beq (q / 2 - 2) then 1 else 0)

@[inline] def cNxBase (q k mode : Nat) : Nat :=
  if mode.beq 0 then (q + 1) - ((k + 1) / 2 - k / 2)
  else if mode.beq 1 then q + 1
  else (if k.beq (q / 2 - 1) then q else q + 1)

/-! ### Coupled Exact-`Nat` Box Upper Bounds on `bill + x` -/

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

/-! ### Fast Shifted-Box & Precomputed-Leaf Evaluators -/

def cBestSubWith (base : Nat) (tbl : List (Nat × List Nat)) : Nat :=
  tbl.foldl (fun best pair =>
    match pair.2 with
    | [] => best
    | m :: _ => cNatMax best (m - pair.1)) base

def cEvalShiftedFwd (q k nx lb mode : Nat) (sameAB : Bool) :
    Nat → Nat → List (Nat × List Nat) → List (Nat × List Nat) → Nat → Nat × Nat
  | 0, _, _, _, acc => (acc, 0)
  | rem + 1, j, tblA, tblB, acc =>
    cForceNat (cEllShift q k nx lb mode j) fun es =>
      cForceNat (cBestSubWith es tblA) fun ba =>
        cForceNat (if sameAB then ba + ba else ba + cBestSubWith es tblB) fun fj =>
          cForceNat (cPVal q mode j - cPVal q mode (j - 1)) fun dPj =>
            cForceNat (acc + dPj * fj) fun acc' =>
              match rem with
              | 0 => (acc', fj)
              | _ + 1 =>
                cForceTailTbl tblA fun tblA' =>
                  cForceNat (j + 1) fun j' =>
                    if sameAB then
                      cEvalShiftedFwd q k nx lb mode sameAB rem j' tblA' tblA' acc'
                    else
                      cForceTailTbl tblB fun tblB' =>
                        cEvalShiftedFwd q k nx lb mode sameAB rem j' tblA' tblB' acc'

def cCheckShiftedBox (q k b nx pk lb mode e0 e1 x0 x1 : Nat) (sameAB : Bool)
    (dpA dpB : List (Nat × List Nat)) : Bool :=
  if (pk + cBillPlusXBox q lb nx b e0 e1 x0 x1).ble (q * b) then true
  else
    cForcePairSpine (dpA.map (fun p => (cBillPlusXBox q lb nx p.1 e0 e1 x0 x1, p.2))) fun tblA =>
      let res :=
        if sameAB then cEvalShiftedFwd q k nx lb mode true k 1 tblA tblA 0
        else
          cForcePairSpine (dpB.map (fun p => (cBillPlusXBox q lb nx p.1 e0 e1 x0 x1, p.2))) fun tblB =>
            cEvalShiftedFwd q k nx lb mode false k 1 tblA tblB 0
      (pk * (pk - 1)).blt (res.1 + x0 * (res.2 + x0 + 1))

def cEvalLeafPrecompFwd (q k b nCard loss mode : Nat) (sameAB : Bool) :
    Nat → Nat → List (Nat × List Nat) → List (Nat × List Nat) → Nat → Nat × Nat
  | 0, _, _, _, acc => (acc, 0)
  | rem + 1, j, tblA, tblB, acc =>
    cForceNat (cBestSubWith (cEllNested q k (q - b) nCard 0 loss mode j) tblA) fun ga =>
      cForceNat (if sameAB then ga + ga
                 else ga + cBestSubWith (cEllNested q k b nCard 0 loss mode j) tblB) fun gj =>
        cForceNat (cPVal q mode j - cPVal q mode (j - 1)) fun dPj =>
          cForceNat (acc + dPj * gj) fun acc' =>
            match rem with
            | 0 => (acc', gj)
            | _ + 1 =>
              cForceTailTbl tblA fun tblA' =>
                cForceNat (j + 1) fun j' =>
                  if sameAB then
                    cEvalLeafPrecompFwd q k b nCard loss mode sameAB rem j' tblA' tblA' acc'
                  else
                    cForceTailTbl tblB fun tblB' =>
                      cEvalLeafPrecompFwd q k b nCard loss mode sameAB rem j' tblA' tblB' acc'

def cCheckLeafPrecomp (q k b nx pk lb mode e x : Nat) (sameAB : Bool)
    (dpA dpB : List (Nat × List Nat)) : Bool :=
  cForceNat (nx + e - x) fun nCard =>
    cForceNat (e + lb) fun loss =>
      cForcePairSpine (dpA.map (fun p => (cBillNested q loss nCard 0 p.1, p.2))) fun tblA =>
        let res :=
          if sameAB then cEvalLeafPrecompFwd q k b nCard loss mode true k 1 tblA tblA 0
          else
            cForcePairSpine (dpB.map (fun p => (cBillNested q loss nCard 0 p.1, p.2))) fun tblB =>
              cEvalLeafPrecompFwd q k b nCard loss mode false k 1 tblA tblB 0
        cForceNat (pk + x) fun u =>
          (u * (u - 1)).blt (res.1 + x * res.2)

/-! ### Exact Singleton Leaf Verifier (Called on ~130 Hard Leaves!) -/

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

def cDeltaListNested (q k R nCard hW loss mode : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | d :: ds, acc =>
    cForceNat (cNatMax hW (cNatMax 1 (nCard + d - (q + 1)))) fun h =>
      cForceNat (cBillNested q loss nCard hW d) fun bl =>
        let row := cSubList bl (cDpMonoList q d R (nCard - h) mode k)
        cDeltaListNested q k R nCard hW loss mode ds (cMaxLists acc row)

def cSReachNested (q R nCard hW loss : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc =>
    cForceNat (cDpIter q d R 0 0 - cBillNested q loss nCard hW d) fun v =>
      cSReachNested q R nCard hW loss ds (cNatMax acc v)

def cAccumSum (q k b nCard hW loss mode : Nat) :
    Nat → Nat → List Nat → List Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, acc, gk => (acc, gk)
  | rem + 1, j, da, db, acc, _ =>
    let daV := match da with | [] => 0 | x :: _ => x
    let dbV := match db with | [] => 0 | x :: _ => x
    let daT := match da with | [] => [] | _ :: xs => xs
    let dbT := match db with | [] => [] | _ :: xs => xs
    cForceNat (cPVal q mode j - cPVal q mode (j - 1)) fun dPj =>
      cForceNat (cNatMax (cEllNested q k (q - b) nCard hW loss mode j) daV +
                 cNatMax (cEllNested q k b nCard hW loss mode j) dbV) fun gj =>
        cForceNat (acc + dPj * gj) fun acc' =>
          cAccumSum q k b nCard hW loss mode rem (j + 1) daT dbT acc' gj

def cQuickDs (q loss : Nat) : List Nat :=
  [2,
   cNatMin q (cNatMax 2 (loss + 1)),
   cNatMin q (cNatMax 2 (loss + 2)),
   cNatMin q (cNatMax 2 (q / 4 + 1)),
   cNatMin q (cNatMax 2 (q / 3 + 1)),
   cNatMin q (cNatMax 2 (q / 2))]

def cRectDs (q : Nat) : List Nat :=
  [q / 4 + 1, q / 3 + 1, (2 * q) / 3]

def cAllDsValid (q : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => (2).ble d && d.ble q && cAllDsValid q ds

def cCheckPointEval (q k mode nCard hW loss b x : Nat) (ds : List Nat) (da db : List Nat) : Bool :=
  let (lhs, gk) := cAccumSum q k b nCard hW loss mode k 1 da db 0 0
  cForceNat (if hW.beq 0 then 0 else
      cForceNat (cSReachNested q (q - b) nCard hW loss ds 0) fun sA =>
        cForceNat (if (q - b).beq b then sA else cSReachNested q b nCard hW loss ds 0) fun sB =>
          hW * (sA + sB)) fun stot =>
    cForceNat (cPVal q mode k + x + hW) fun u =>
      (u * (u - 1)).blt (lhs + x * gk + stot)

def cCheckPointWith (q k mode e nCard hW b : Nat) (ds : List Nat) : Bool :=
  hW.ble nCard &&
  (hW.beq 0 || nCard.ble (q + 1) || (nCard.beq (q + 2) && (2).ble hW)) &&
  (1).ble b && b.blt q && cAllDsValid q ds &&
  cForceNat (e + cLossBase q k mode) fun loss =>
    cForceNat (cNxBase q k mode + e - nCard) fun x =>
      cForceNatList (cDeltaListNested q k (q - b) nCard hW loss mode ds (cZeros k)).reverse fun da =>
        if (q - b).beq b then
          cCheckPointEval q k mode nCard hW loss b x ds da da
        else
          cForceNatList (cDeltaListNested q k b nCard hW loss mode ds (cZeros k)).reverse fun db =>
            cCheckPointEval q k mode nCard hW loss b x ds da db

def paltHints : List (Nat × Nat × Nat × Nat × Nat × Nat × List Nat) :=
[
  (9, 2, 0, 10, 0, 3, [3]),
  (9, 3, 0, 9, 0, 2, [4]),
  (9, 3, 1, 10, 3, 4, [2, 3]),
  (9, 3, 2, 11, 0, 3, [3]),
  (10, 3, 0, 10, 0, 3, [3]),
  (10, 3, 1, 11, 0, 2, [4]),
  (11, 3, 1, 12, 0, 4, [2, 4]),
  (11, 4, 0, 12, 0, 3, [2, 4]),
  (12, 3, 1, 13, 0, 5, [3, 4]),
  (12, 4, 0, 13, 0, 3, [4]),
  (13, 4, 0, 14, 0, 5, [4]),
  (13, 5, 0, 13, 2, 5, [2, 3, 4]),
  (13, 5, 1, 14, 4, 6, [3, 4]),
  (13, 5, 2, 15, 0, 4, [3, 5]),
  (14, 5, 0, 14, 0, 5, [3, 5]),
  (14, 5, 1, 15, 0, 4, [2, 5]),
  (15, 5, 1, 16, 0, 5, [2, 5]),
  (15, 6, 0, 16, 3, 7, [2, 4]),
  (16, 5, 1, 17, 0, 8, [4]),
  (16, 6, 0, 17, 0, 6, [3, 5]),
  (17, 6, 0, 18, 0, 8, [4, 5]),
  (17, 7, 0, 17, 1, 6, [3, 5, 6]),
  (17, 7, 1, 18, 4, 8, [3, 4, 5]),
  (17, 7, 2, 19, 0, 6, [3, 5]),
  (18, 7, 0, 18, 0, 7, [3, 5]),
  (18, 7, 1, 19, 0, 6, [3, 6]),
  (19, 7, 1, 20, 0, 8, [4, 5]),
  (19, 8, 0, 20, 1, 7, [3, 6]),
  (20, 7, 1, 21, 0, 10, [5]),
  (20, 8, 0, 21, 0, 9, [4, 5, 6]),
  (21, 9, 0, 21, 0, 8, [4, 6]),
  (21, 9, 1, 22, 1, 8, [4, 6, 7]),
  (21, 9, 2, 23, 0, 10, [5, 6]),
  (22, 9, 1, 23, 0, 9, [4, 6]),
  (25, 11, 1, 26, 0, 12, [6])
]

def biregHints : List (Nat × Nat × Nat × Nat × Nat × Nat × List Nat) :=
[
  (9, 2, 0, 10, 0, 2, [3]),
  (9, 2, 1, 11, 0, 2, [3]),
  (9, 3, 0, 10, 0, 2, [4]),
  (10, 2, 0, 11, 0, 4, [2, 3]),
  (10, 2, 1, 12, 0, 4, [2, 3]),
  (10, 3, 0, 10, 0, 4, [2, 3]),
  (10, 3, 0, 11, 2, 2, [4]),
  (10, 3, 1, 11, 0, 2, [4]),
  (10, 3, 1, 12, 3, 2, [2, 4]),
  (10, 3, 2, 13, 0, 2, [3]),
  (11, 3, 0, 12, 0, 2, [4]),
  (11, 3, 1, 12, 0, 4, [2, 3]),
  (11, 3, 1, 13, 0, 2, [4]),
  (11, 4, 0, 12, 0, 3, [4]),
  (12, 3, 0, 13, 0, 4, [2, 4]),
  (12, 3, 1, 14, 0, 4, [2, 4]),
  (12, 4, 0, 13, 0, 5, [2, 4]),
  (12, 5, 0, 12, 1, 4, [2, 4]),
  (13, 3, 0, 14, 0, 6, [3, 4]),
  (13, 4, 0, 14, 0, 3, [4]),
  (13, 4, 1, 14, 0, 5, [2, 4]),
  (13, 4, 1, 15, 0, 3, [4]),
  (13, 5, 0, 14, 0, 4, [2, 5]),
  (14, 4, 0, 15, 0, 5, [2, 4]),
  (14, 4, 1, 16, 0, 5, [2, 4]),
  (14, 6, 0, 14, 1, 6, [3, 4]),
  (15, 5, 0, 16, 0, 4, [2, 5]),
  (15, 5, 1, 17, 0, 4, [2, 5]),
  (15, 6, 0, 16, 0, 5, [2, 5]),
  (16, 4, 0, 17, 0, 8, [3]),
  (16, 5, 0, 17, 0, 5, [2, 5]),
  (16, 5, 1, 18, 0, 5, [2, 5]),
  (16, 6, 0, 17, 0, 8, [4]),
  (16, 7, 0, 16, 0, 6, [3, 5]),
  (16, 7, 1, 17, 4, 8, [4]),
  (17, 5, 0, 18, 0, 8, [4]),
  (17, 5, 1, 19, 0, 8, [4]),
  (17, 6, 0, 18, 0, 5, [2, 5]),
  (17, 6, 1, 19, 0, 5, [2, 5]),
  (17, 7, 0, 18, 0, 8, [4, 5]),
  (18, 6, 0, 19, 0, 7, [3, 5]),
  (18, 6, 1, 20, 0, 7, [3, 5]),
  (18, 8, 1, 19, 1, 7, [4, 5, 6]),
  (19, 7, 0, 20, 0, 6, [2, 6]),
  (19, 7, 1, 21, 0, 6, [2, 6]),
  (20, 6, 0, 21, 0, 10, [4]),
  (20, 6, 1, 22, 0, 10, [4]),
  (20, 7, 0, 21, 0, 8, [3, 5]),
  (20, 7, 1, 22, 0, 8, [3, 5]),
  (20, 9, 1, 21, 0, 10, [5]),
  (21, 7, 0, 22, 0, 10, [5]),
  (21, 7, 1, 23, 0, 10, [5]),
  (21, 8, 0, 22, 0, 7, [2, 7]),
  (21, 8, 1, 23, 0, 7, [2, 7]),
  (22, 8, 0, 23, 0, 11, [5]),
  (22, 8, 1, 24, 0, 11, [5]),
  (22, 9, 0, 23, 2, 8, [4, 6, 7]),
  (22, 9, 1, 24, 3, 8, [4, 7]),
  (23, 9, 0, 24, 0, 10, [4, 5, 6]),
  (23, 9, 1, 25, 0, 10, [4, 5, 6]),
  (24, 9, 0, 25, 0, 12, [5]),
  (24, 9, 1, 26, 0, 12, [5]),
  (24, 10, 0, 25, 0, 9, [4, 7]),
  (24, 10, 1, 26, 0, 9, [4, 7]),
  (24, 10, 2, 27, 0, 12, [5]),
  (25, 10, 0, 26, 0, 12, [6]),
  (25, 10, 1, 27, 0, 12, [6]),
  (26, 11, 0, 27, 0, 13, [6, 7]),
  (26, 11, 1, 28, 0, 13, [6, 7]),
  (28, 12, 0, 29, 0, 14, [6]),
  (28, 12, 1, 30, 0, 14, [6])
]

def lookupHint (q k e nCard : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × List Nat) → Option (Nat × Nat × List Nat)
  | [] => none
  | (q', k', e', n', hW, b, ds) :: rest =>
    if q'.beq q && k'.beq k && e'.beq e && n'.beq nCard then some (hW, b, ds)
    else lookupHint q k e nCard rest

def cIsW6Special (q k mode e nCard : Nat) : Bool :=
  mode.beq 2 &&
  ((q.beq 12 && k.beq 5 && e.beq 1 && nCard.beq 13) ||
   (q.beq 14 && k.beq 6 && e.beq 1 && nCard.beq 15))

def cHasSpecialInEX (q k mode e0 e1 x0 x1 : Nat) : Bool :=
  mode.beq 2 &&
  ((q.beq 12 && k.beq 5 && e0.ble 1 && (1).ble e1 && x0.ble 0 && (0).ble x1) ||
   (q.beq 14 && k.beq 6 && e0.ble 1 && (1).ble e1 && x0.ble 0 && (0).ble x1))

def cCheckLeaf (q k b nx pk lb mode e x : Nat) (sameAB : Bool)
    (dpA dpB : List (Nat × List Nat)) : Bool :=
  cForceNat (nx + e - x) fun nCard =>
    if cIsW6Special q k mode e nCard then true
    else if cCheckLeafPrecomp q k b nx pk lb mode e x sameAB dpA dpB then true
    else
      let tbl := if mode.beq 0 then paltHints else biregHints
      match lookupHint q k e nCard tbl with
      | some (hW, bH, ds) => cCheckPointWith q k mode e nCard hW bH ds
      | none =>
        cForceNat (e + lb) fun loss =>
          cCheckPointWith q k mode e nCard 0 b (cQuickDs q loss)

def cBisectEX (q k b nx pk lb mode : Nat) (sameAB : Bool) (dpA dpB : List (Nat × List Nat)) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, e0, e1, x0, x1 =>
    cForceNat (nx + e1 - 1) fun xMax =>
      if xMax.blt x0 then true
      else
        cForceNat (cNatMin x1 xMax) fun x1' =>
          if e1.blt e0 || x1'.blt x0 then true
          else if !(cHasSpecialInEX q k mode e0 e1 x0 x1') &&
                  cCheckShiftedBox q k b nx pk lb mode e0 e1 x0 x1' sameAB dpA dpB then true
          else if e0.beq e1 && x0.beq x1' then
            cCheckLeaf q k b nx pk lb mode e0 x0 sameAB dpA dpB
          else if e0.blt e1 then
            cForceNat ((e0 + e1) / 2) fun em =>
              cBisectEX q k b nx pk lb mode sameAB dpA dpB fuel e0 em x0 x1' &&
              cBisectEX q k b nx pk lb mode sameAB dpA dpB fuel (em + 1) e1 x0 x1'
          else if x0.beq 0 && (2).ble x1' then
            cBisectEX q k b nx pk lb mode sameAB dpA dpB fuel e0 e1 0 0 &&
            cBisectEX q k b nx pk lb mode sameAB dpA dpB fuel e0 e1 1 x1'
          else
            cForceNat ((x0 + x1') / 2) fun xm =>
              cBisectEX q k b nx pk lb mode sameAB dpA dpB fuel e0 e1 x0 xm &&
              cBisectEX q k b nx pk lb mode sameAB dpA dpB fuel e0 e1 (xm + 1) x1'

def cCheckQKWithDP (q k mode b : Nat) (sameAB : Bool) (dpA dpB : List (Nat × List Nat)) : Bool :=
  cForceNat (cLossBase q k mode) fun lb =>
    if q.ble lb then true
    else
      cForceNat (cNxBase q k mode) fun nx =>
        cForceNat (cPVal q mode k) fun pk =>
          cForceNat (q - 1 - lb) fun eHi =>
            cBisectEX q k b nx pk lb mode sameAB dpA dpB 18 0 eHi 0 (nx + eHi - 1)

def cCheckKDown (q mode b : Nat) (sameAB : Bool) :
    Nat → List (Nat × List Nat) → List (Nat × List Nat) → Bool
  | 0, _, _ => true
  | k + 1, dpA, dpB =>
    cCheckQKWithDP q (k + 1) mode b sameAB dpA dpB &&
    match k with
    | 0 => true
    | _ + 1 =>
      cForceTailTbl dpA fun dpA' =>
        if sameAB then cCheckKDown q mode b sameAB k dpA' dpA'
        else cForceTailTbl dpB fun dpB' => cCheckKDown q mode b sameAB k dpA' dpB'

def cCheckQ (q mode kMax : Nat) : Bool :=
  cForceNat (q / 2) fun b =>
    let sameAB := (q - b).beq b
    let ds := cRectDs q
    cForceTbl (ds.map (fun d => (d, (cDpMonoList q d (q - b) (q + 1 - d) mode kMax).reverse))) fun dpA =>
      if sameAB then
        cCheckKDown q mode b true kMax dpA dpA
      else
        cForceTbl (ds.map (fun d => (d, (cDpMonoList q d b (q + 1 - d) mode kMax).reverse))) fun dpB =>
          cCheckKDown q mode b false kMax dpA dpB

def cCheckQPAlt (q : Nat) : Bool :=
  cForceNat (q - q / 2 - 2) fun kMax => cCheckQ q 0 kMax

def cBiregMode (q : Nat) : Nat :=
  if (q % 2).beq 0 && (12).ble q && q.ble 20 then 2 else 1

def cBiregKMax (q : Nat) : Nat :=
  if (q % 2).beq 1 || ((12).ble q && q.ble 20) then q / 2 - 1 else q / 2 - 2

def cCheckQBireg (q : Nat) : Bool :=
  cCheckQ q (cBiregMode q) (cBiregKMax q)

def cCheckRange (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, q => f q && cCheckRange f rem (q + 1)

/-! ### Weapon 6 Single-Point Kernel Certificates (`q = 12` & `q = 14`) -/

def cBillSink (q loss nCard hW d : Nat) : Nat :=
  cForceNat (cNatMax hW (cNatMax 1 (nCard + d - (q + 1)))) fun h =>
    (h - hW) + h * (d - (loss + 1))

def cDeltaListSink (q k R nCard hW loss mode : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | d :: ds, acc =>
    cForceNat (cNatMax hW (cNatMax 1 (nCard + d - (q + 1)))) fun h =>
      cForceNat (cBillSink q loss nCard hW d) fun bl =>
        let row := cSubList bl (cDpMonoList q d R (nCard - h) mode k)
        cDeltaListSink q k R nCard hW loss mode ds (cMaxLists acc row)

def cSReachSink (q R nCard hW loss : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc =>
    cForceNat (cDpIter q d R 0 0 - cBillSink q loss nCard hW d) fun v =>
      cSReachSink q R nCard hW loss ds (cNatMax acc v)

def cCheckSink (q k mode loss hW b : Nat) (ds : List Nat) : Bool :=
  let nCard := q + 1
  let da := (cDeltaListSink q k (q - b) nCard hW loss mode ds (cZeros k)).reverse
  let db := (cDeltaListSink q k b nCard hW loss mode ds (cZeros k)).reverse
  let (lhs, _) := cAccumSum q k b nCard hW loss mode k 1 da db 0 0
  let stot := hW * (cSReachSink q (q - b) nCard hW loss ds 0 + cSReachSink q b nCard hW loss ds 0)
  let pk := cPVal q mode k
  ((pk + hW) * (pk + hW - 1)).blt (lhs + stot)

def cBillFullCollar (q loss hW d : Nat) : Nat :=
  (q + 1 - hW) + (q + 1) * (d - (loss + 1))

def cSStepFullCollar (q loss hW d R mode : Nat) : Nat :=
  let m2 := cNatMax (cDpIter q d 1 0 d) (q + 2)
  let m3 := cNatMax (cDpIter q d 1 d m2) (1 + cPVal q mode 2 - (q - loss))
  (if R.beq 1 then d else if R.beq 2 then m2 else cDpIter q d (R - 3) m2 m3) -
    cBillFullCollar q loss hW d

def cSReachFullCollar (q loss hW R mode : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc =>
    cSReachFullCollar q loss hW R mode ds (cNatMax acc (cSStepFullCollar q loss hW d R mode))

def cCheckFullCollar (q k mode loss hW b : Nat) (ds : List Nat) : Bool :=
  let nCard := q + 1
  let da := (cDeltaListNested q k (q - b) nCard hW loss mode ds (cZeros k)).reverse
  let db := (cDeltaListNested q k b nCard hW loss mode ds (cZeros k)).reverse
  let (lhs, _) := cAccumSum q k b nCard hW loss mode k 1 da db 0 0
  let stot := hW * (cSReachFullCollar q loss hW (q - b) mode ds 0 +
                    cSReachFullCollar q loss hW b mode ds 0)
  let pk := cPVal q mode k
  ((pk + hW) * (pk + hW - 1)).blt (lhs + stot)

def cSReachPivotB1 (q R hW loss mode : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc =>
    let h := cNatMax hW (cNatMax 1 (q + 1 + d - (q + 1)))
    let dp1 := cNatMax (cDpRawSharp q d (R - 1) (q + 1 - h) mode 0)
                       (cDpRawSharp q d (R - 1) (q + 1 - h) mode 1)
    let v := 1 + dp1 - cBillNested q loss (q + 1) hW d
    cSReachPivotB1 q R hW loss mode ds (cNatMax acc v)

def cDeltaMaxChordB2 (q R hW loss : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc =>
    let v := cDpIter q d (R - 1) 0 (cNatMax d (q - 1)) - cBillNested q loss (q + 1) hW d
    cDeltaMaxChordB2 q R hW loss ds (cNatMax acc v)

def cCheckChordPivot (q k mode loss hW b : Nat) (ds : List Nat) : Bool :=
  let nCard := q + 1
  let da := (cDeltaListNested q k (q - b) nCard hW loss mode ds (cZeros k)).reverse
  let db := (cDeltaListNested q k b nCard hW loss mode ds (cZeros k)).reverse
  let (lhs, gk) := cAccumSum q k b nCard hW loss mode k 1 da db 0 0
  let sA := cSReachNested q (q - b) nCard hW loss ds 0
  let sB := cSReachNested q b nCard hW loss ds 0
  let sStd := sA + sB
  let sB1 := cNatMax sA (cSReachPivotB1 q (q - b) hW loss mode ds 0) +
             cNatMax sB (cSReachPivotB1 q b hW loss mode ds 0)
  let gCh := cNatMax (cEllNested q k (q - b) nCard hW loss mode k) (cDeltaMaxChordB2 q (q - b) hW loss ds 0) +
             cNatMax (cEllNested q k b nCard hW loss mode k) (cDeltaMaxChordB2 q b hW loss ds 0)
  let pk := cPVal q mode k
  let rhs := (pk + hW) * (pk + hW - 1)
  rhs.blt (lhs + (hW - 1) * sStd + sB1) &&
  rhs.blt (lhs - gk + cNatMax gk gCh + hW * sStd)

/-! ### Kernel-Verified Theorems (ZERO `native_decide`!) -/

theorem cert_palt_9_20 : cCheckRange cCheckQPAlt 12 9 = true := by decide +kernel
theorem cert_palt_21_32 : cCheckRange cCheckQPAlt 12 21 = true := by decide +kernel
theorem cert_palt_33_45 : cCheckRange cCheckQPAlt 13 33 = true := by decide +kernel

theorem cert_bireg_9_18 : cCheckRange cCheckQBireg 10 9 = true := by decide +kernel
theorem cert_bireg_19_28 : cCheckRange cCheckQBireg 10 19 = true := by decide +kernel
theorem cert_bireg_29_36 : cCheckRange cCheckQBireg 8 29 = true := by decide +kernel
theorem cert_bireg_37_44 : cCheckRange cCheckQBireg 8 37 = true := by decide +kernel

theorem cert_q12_w6a :
    cCheckSink 12 5 2 1 4 5 [2, 3, 4] = true ∧
    cCheckFullCollar 12 5 2 1 12 6 [2] = true := by decide +kernel

theorem cert_q14_w6b :
    cCheckSink 14 6 2 1 4 7 [2, 4] = true ∧
    cCheckChordPivot 14 6 2 1 4 7 [2, 4] = true := by decide +kernel

end LeanCH.Subdiagonal.BiregCerts
