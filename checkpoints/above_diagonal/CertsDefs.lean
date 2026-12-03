/-!
# Zero-Import Pure-`Nat` Strict Certificate Definitions (`checkpoints/above_diagonal/CertsDefs.lean`)

100% pure `Nat` (`Init` only — ZERO Mathlib, ZERO `Int`!) executable verifiers for blazing-fast
`decide +kernel` verification of all 722 cells in the finite box below `AnalyticTail`.

Uses strict `forceNat` / `forceList` / `forceTbl` combinators, `Nat.ble` / `Nat.blt`, a shift
`fShift(j) = fRelVZ(j) + 2 * r * k ≥ 0` eliminating every `Int` operation from the kernel, and a
three-tier certificate hierarchy (`dtz`, `fastTwoPiece`, `full`).
-/

namespace LeanCH.AboveDiagonal.Certs

/-! ### 0. Strict Kernel Forcing Combinators & Proof-Free `Nat` Comparisons -/

def forceNat {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

def forceList {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | x :: xs, f => forceNat x fun x' => forceList xs fun xs' => f (x' :: xs')

def forceTbl {α : Type} : List (Nat × List Nat) → (List (Nat × List Nat) → α) → α
  | [], f => f []
  | (d, xs) :: rest, f =>
    forceNat d fun d' => forceList xs fun xs' => forceTbl rest fun rest' => f ((d', xs') :: rest')

def natMax (a b : Nat) : Nat := match a.ble b with | true => b | false => a
def natMin (a b : Nat) : Nat := match a.ble b with | true => a | false => b

/-! ### 1. Exact Pure-`Nat` Copies of `Core`, `DPFloor`, `RelV`, `WideTopExcursion`, `AnalyticTail` -/

def cAllowance (q j : Nat) : Nat :=
  if q % 2 == 1 && j == q - q / 2 then 1 else 0

def cDepth (q r d : Nat) : Nat := natMin q (2 + d * (q - d) / r)

def cK (q r : Nat) : Nat :=
  forceNat (natMin (r - 1) ((q + 1) / 2)) fun d =>
    match (2 : Nat).ble d, d.blt r, (2 * r - 1).ble (d * d) with
    | true, true, true => natMin (q - q / 2) (cDepth q r d)
    | _, _, _ => 0

def cTwoPiecePenalty (d R t m1 : Nat) : Nat :=
  d * (m1 - 1) * (2 * t - m1) + R * (t - m1) * (t - m1 + 1)

def cCheckDTZ (q R k d t z : Nat) : Bool :=
  forceNat (q - k) fun a =>
    match (2 : Nat).ble d, d.ble ((q + 1) / 2), d.ble (k + 2), d.blt a,
          (1 : Nat).ble t, t.ble k, (1 : Nat).ble z, z.ble k with
    | true, true, true, true, true, true, true, true =>
      forceNat (d * (a - d)) fun B =>
        forceNat (d * a) fun da =>
          match (2 * R).ble B, (d + R).ble da, (2 * R).ble (da - d - R) with
          | true, true, true =>
            forceNat (d * (k + 2 - d)) fun head =>
              forceNat (match R.ble d with
                | true => natMin (k - 1) (a - 1)
                | false => natMin (k - 1) (natMin (a - 1) (head / (R - d)))) fun tcap =>
                forceNat (cTwoPiecePenalty d R t (natMin t (tcap + 1))) fun Pt =>
                  forceNat (cTwoPiecePenalty d R z (natMin z (tcap + 1))) fun Pz =>
                    (t * Pt + 2 * t * k * (R - 1) + 2 * k * k).blt (2 * t * t * B) &&
                    (Pz + 2 * k * (3 * R - 3)).blt (2 * z * (da - d - R))
          | _, _, _ => false
    | _, _, _, _, _, _, _, _ => false

def cDpStep (q d M_prev M_curr : Nat) (isT0 : Bool) : Nat :=
  match M_curr with
  | 0 => d
  | _ =>
    forceNat (q * d) fun qd =>
      forceNat (natMin d (d + 1 - (M_curr + q - 1) / q)) fun s1 =>
        forceNat (M_curr - M_prev) fun dM =>
          forceNat (match M_curr.ble qd, (0 : Nat).blt dM with
            | true, true => natMin d (natMin dM (1 + (qd - M_curr) / dM))
            | _, _ => 0) fun s2 =>
            forceNat (match isT0, M_curr.ble qd, M_prev.ble qd with
              | true, true, true => natMin d (natMin (qd - M_curr) ((qd - M_prev) / d))
              | _, _, _ => 0) fun s3 =>
              natMax s1 (natMax s2 s3)

def cDpIter (q d : Nat) : Nat → Nat → Nat → Bool → Nat
  | 0, _, Mc, _ => Mc
  | s + 1, Mp, Mc, t0 =>
    match (0 : Nat).blt q, (q * d).blt Mc with
    | true, true => Mc
    | _, _ =>
      forceNat (Mc + cDpStep q d Mp Mc t0) fun Mc' =>
        cDpIter q d s Mc Mc' false

def cDpRawT1 (q r d a jg t : Nat) : Nat :=
  match a.ble t with
  | true => a * r
  | false =>
    forceNat (match (1 : Nat).ble t with | true => (t - 1) * r | false => 0) fun Mp =>
      forceNat (t * r) fun Mc =>
        forceNat (natMax (Mc + cDpStep q d Mp Mc ((1 : Nat).ble t)) (Mc + jg)) fun Mc1 =>
          cDpIter q d (a - (t + 1)) Mc Mc1 false

/-- Strict `O(k)` bottom-up table `[dpMonotoneT1 q r d a jg 0, ..., dpMonotoneT1 q r d a jg (k - 1)]`. -/
def cDpTableGo (q r d a jg : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | rem + 1, t, curMax, acc =>
    forceNat (cDpRawT1 q r d a jg t) fun v =>
      forceNat (match t with | 0 => v | _ => natMax curMax v) fun m =>
        cDpTableGo q r d a jg rem (t + 1) m (m :: acc)

def cDpTable (q r d a jg k : Nat) : List Nat :=
  cDpTableGo q r d a jg k 0 0 []

/-- `O(k)` zero-DP two-piece minorant table dominated pointwise by `cDpTable q r d (q - k) d k`. -/
def cTwoPieceTable (q r d k : Nat) : List Nat :=
  forceNat (q - k) fun a =>
    forceNat (natMin (a - 1) ((k + 2 - d) * d / (r - d))) fun tcap =>
      forceNat (r - d) fun rd =>
        forceNat (a * d) fun ad =>
          (List.range k).map fun t => natMin t tcap * rd + ad

def cBillN (q r loss nCard d : Nat) : Nat :=
  forceNat (natMax 1 (nCard + d - r)) fun h =>
    h + h * (d - (loss + 1)) + (nCard - q)

def cEllRelV (r k b nCard loss j : Nat) : Nat :=
  forceNat (k - j) fun t =>
    match b.ble t with
    | true => r * b
    | false =>
      match t == b - 1 with
      | true => r * (t + 1) - nCard
      | false => r * (t + 1) + loss + 1 - nCard

/-! ### 2. Strict `O(k)` Table-Driven Fast Interval Checker (`cCheckFastTab`) -/

def cFastSumTabGo (r k billMax Llo : Nat) : Nat → Nat → Nat → List Nat → Nat × Nat
  | _, acc, last, [] => (acc, last)
  | t, acc, last, Fval :: rest =>
    forceNat (match (t + 2).ble k with
      | true => natMax (2 * Llo) (Fval + Llo - (billMax + r * t))
      | false => Fval - (billMax + r * t)) fun term =>
      forceNat (acc + term) fun acc' =>
        cFastSumTabGo r k billMax Llo (t + 1) acc' (match t with | 0 => term | _ => last) rest

def cCheckFastTab (r k d allow eLo eHi : Nat) (tab : List Nat) : Bool :=
  forceNat (natMax (d * d - eLo * eLo) (d + r)) fun billMax =>
    forceNat (eLo + allow + 1) fun Llo =>
      let res := cFastSumTabGo r k billMax Llo 0 0 0 tab
      forceNat res.1 fun s =>
        forceNat res.2 fun last =>
          forceNat (2 * eHi - (1 + last)) fun M =>
            (4 * r * (k * (r - 1 + 2 * eHi)) + M * M).blt (4 * r * s)

/-! ### 3. Pure-`Nat` Shifted (`+ 2 * r * k`) Ramp, Utail, and Drop-Zero Checkers -/

def cMergeDm (bn : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | a :: as, v :: vs =>
    forceNat (natMax a (v - bn)) fun m => m :: cMergeDm bn as vs

def cDmTab (q r k loss nCard : Nat) (dTabs : List (Nat × List Nat)) : List Nat :=
  dTabs.foldl (fun acc (d, tab) =>
    forceNat (cBillN q r loss nCard d) fun bn => cMergeDm bn acc tab) (List.replicate k 0)

/-- Pure-`Nat` shifted `f`: `fShift(k - t) = fRelVZ(k - t) + 2 * r * k` (ZERO `Int`, ZERO subtraction!). -/
def cFShiftGo (r k b nCard loss : Nat) : Nat → List Nat → List Nat → List Nat
  | _, [], acc => acc.reverse
  | t, dm :: rest, acc =>
    forceNat (cEllRelV r k b nCard loss (k - t)) fun ell =>
      forceNat (natMax ell dm + ell + 2 * nCard + 2 * r * (k - (t + 1))) fun fj =>
        cFShiftGo r k b nCard loss (t + 1) rest (fj :: acc)

def cFShiftOfTabs (q r k b nCard loss : Nat) (dTabs : List (Nat × List Nat)) : List Nat :=
  forceList (cDmTab q r k loss nCard dTabs) fun dmL =>
    cFShiftGo r k b nCard loss 0 dmL []

def cFShift (q r k b nCard loss : Nat) (ds : List Nat) : List Nat :=
  forceTbl (ds.map fun d => (d, cDpTable q r d (q - b) d k)) fun dTabs =>
    cFShiftOfTabs q r k b nCard loss dTabs

def cSumNatGo : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => forceNat (acc + x) fun acc' => cSumNatGo xs acc'

/-- Pure-`Nat` shifted ramp inequality equivalent to `rampCheckZ`! -/
def cCheckRampOfTabs (q r k b e nCard loss : Nat) (dTabs : List (Nat × List Nat)) : Bool :=
  forceNat (r + e - nCard) fun x =>
    forceNat (2 * r * k) fun S =>
      forceList (cFShiftOfTabs q r k b nCard loss dTabs) fun fL =>
        forceNat (cSumNatGo fL 0) fun sumF =>
          forceNat (fL.headD 0) fun fk =>
            forceNat (r * sumF + x * fk + 2 * r * x) fun lhs =>
              forceNat (r * k * (r - 1 + 2 * e + S) + x * (x - 1 + 2 * nCard + S)) fun rhs =>
                rhs.blt lhs

def cRampCheckZOfTabs (q r k b e nCard loss : Nat) (ds : List Nat) (dTabs : List (Nat × List Nat)) : Bool :=
  if (1 : Nat).ble b && b.ble k && (2 * b).ble q && nCard.ble (r + e) && nCard.ble (2 * q) &&
      ((1 : Nat).ble loss || nCard.ble q) &&
      ds.all (fun d => (2 : Nat).ble d && d.blt r && (natMax 1 (nCard + d - r)).ble nCard) then
    cCheckRampOfTabs q r k b e nCard loss dTabs
  else false

def cCheckRampRange (q r k b e loss nLo nHi : Nat) (ds : List Nat) : Bool :=
  if (1 : Nat).ble b && b.ble k && (2 * b).ble q && (1 : Nat).ble nLo && nLo.ble nHi &&
      nHi.ble (r + e) && nHi.ble (2 * q) && ((1 : Nat).ble loss || nHi.ble q) &&
      ds.all (fun d => (2 : Nat).ble d && d.blt r) then
    forceTbl (ds.map fun d => (d, cDpTable q r d (q - b) d k)) fun dTabs =>
      (List.range (nHi + 1 - nLo)).all fun i =>
        cCheckRampOfTabs q r k b e (nLo + i) loss dTabs
  else false

def cEExcessProperCheck (q r kTop e : Nat) : Bool :=
  if (10 : Nat).ble r && r.ble q && (2 : Nat).ble kTop && (2 * kTop).ble (r + 1) then
    forceNat ((r + e - 1) / 2) fun Rmax =>
      if Rmax.blt r then
        forceNat (r - Rmax) fun mp =>
          forceNat ((r + mp - 1) / mp) fun tp =>
            (List.range r).any fun m0 =>
              forceNat (m0 + 1) fun m =>
                forceNat ((r + m - 1) / m) fun tAnc =>
                  forceNat (natMax 1 (e + m - 1)) fun j =>
                    (2 + tAnc + j).ble q && (2 * (j + 1 + tp)).ble q
      else false
  else false

def cFlatKilledCheck (q r k e loss : Nat) : Bool :=
  cEExcessProperCheck q r (k + 1) e &&
    ((r + e).ble (q + loss) || ((r + e).ble (2 * q) && (1 : Nat).ble loss))

/-- Pure-`Nat` shifted utail inequality equivalent to `utailCheckZ`! -/
def cUtailCheckZ (q r k m0 e loss bNew : Nat) (ds : List Nat) : Bool :=
  forceNat (k - m0 - 1) fun kNew =>
    if (q == r) && (10 : Nat).ble r && (1 : Nat).ble m0 && (m0 + 2).ble k &&
        (2 * (m0 + 1)).ble (r + 1) && (k + 3).ble r && (1 : Nat).ble bNew &&
        bNew.ble kNew && (2 * bNew).ble q && (r + e).ble (2 * q) &&
        ((1 : Nat).ble loss || (r + e).ble q) &&
        ds.all (fun d => (2 : Nat).ble d && d.blt r && (natMax 1 (r + e + d - r)).ble (r + e)) then
      forceNat (2 * r * kNew) fun S =>
        forceList (cFShift q r kNew bNew (r + e) loss ds) fun fL =>
          forceNat (cSumNatGo fL 0) fun sumF =>
            forceNat (fL.getD (kNew - 1) 0) fun f1 =>
              forceNat (r * sumF + S + 2 * r + 2 * e) fun lhs =>
                forceNat (r * kNew * (r - 1 + 2 * e + S) + 2 + f1) fun rhs =>
                  rhs.blt lhs
    else false

/-- Helper trying `b` values lazily in order, stopping as soon as one `b` closes all needed `(A, N)` pairs,
or falling back to per-pair `b` selection if needed. -/
def cCheckNeed1 (q r m0 : Nat) (dsSub : List Nat) (need1 : List Nat) : Bool :=
  if need1.isEmpty then true
  else
    let trySingle (bm : Nat) : Bool :=
      forceTbl (dsSub.map fun d => (d, cDpTable q r d (q - bm) d m0)) fun dTabs =>
        need1.all fun Az =>
          forceNat (Az + 1) fun A =>
            cRampCheckZOfTabs q r m0 bm A (r + A) (A - 1) dsSub dTabs
    if trySingle m0 then true
    else if (2 : Nat).ble m0 && trySingle (m0 - 1) then true
    else
      need1.all fun Az =>
        forceNat (Az + 1) fun A =>
          (List.range m0).reverse.any fun bz =>
            forceTbl (dsSub.map fun d => (d, cDpTable q r d (q - (bz + 1)) d m0)) fun dTabs =>
              cRampCheckZOfTabs q r m0 (bz + 1) A (r + A) (A - 1) dsSub dTabs

def cCheckNeed2 (q r m0 gap fm1 fm : Nat) (dsSub : List Nat) (need2 : List Nat) : Bool :=
  if need2.isEmpty then true
  else
    -- Fast path: compute ONLY `bm = m0` table first! Only compute `m0 - 1` / `m0 - 2` if `m0` misses some pair.
    forceTbl (dsSub.map fun d => (d, cDpTable q r d (q - m0) d m0)) fun t0 =>
      let checkWith (tabs : List (Nat × List (Nat × List Nat))) : Bool :=
        need2.all fun Az =>
          forceNat (Az + 1) fun A =>
            forceNat (gap - fm1 * A) fun rem =>
              forceNat (natMin (r + A - 1) (rem / fm)) fun pMax =>
                (List.range pMax).all fun pz =>
                  forceNat (r + A - (pz + 1)) fun Nm =>
                    Nm.ble (2 * q) &&
                      tabs.any fun (bm, dTabs) =>
                        cRampCheckZOfTabs q r m0 bm A Nm (A - 1) dsSub dTabs
      if checkWith [(m0, t0)] then true
      else
        forceTbl (dsSub.map fun d => (d, cDpTable q r d (q - (m0 - 1)) d m0)) fun t1 =>
          if checkWith [(m0, t0), (m0 - 1, t1)] then true
          else
            forceTbl (dsSub.map fun d => (d, cDpTable q r d (q - (m0 - 2)) d m0)) fun t2 =>
              checkWith [(m0, t0), (m0 - 1, t1), (m0 - 2, t2)]

/-- Pure-`Nat` strict hoisted `dropZeroCheck`! Zero `Int`, reverse `bNew`, lazy single-`b` fast paths. -/
def cDropZeroCheck (q r k e loss b : Nat) (ds dsSub : List Nat) : Bool :=
  if cFlatKilledCheck q r k e loss then
    if k.blt 3 then true
    else if (1 : Nat).ble b && b.ble k && (2 * b).ble q && (r + e).ble (2 * q) &&
        ((1 : Nat).ble loss || (r + e).ble q) &&
        ds.all (fun d => (2 : Nat).ble d && d.blt r && (natMax 1 (r + e + d - r)).ble (r + e)) then
      forceNat (2 * r * k) fun S =>
        forceList (cFShift q r k b (r + e) loss ds) fun fL =>
          let f (j : Nat) : Nat := fL.getD (k - j) 0
          forceNat (cSumNatGo fL 0) fun sumF =>
            forceNat (r * sumF) fun lhs =>
              forceNat (r * k * (r - 1 + 2 * e + S)) fun rhs =>
                if rhs.blt lhs then true
                else
                  forceNat (rhs - lhs) fun gap =>
                    let fee (j : Nat) : Nat := 2 * r + f j - f (j + 1)
                    (List.range (k - 2)).all fun m0z =>
                      forceNat (m0z + 1) fun m0 =>
                        forceNat (fee (m0 + 1)) fun fm1 =>
                          if fm1 == 0 then false
                          else
                            forceNat (natMin (r - 1) (gap / fm1)) fun aMax =>
                              let okA1 := (List.range aMax).all fun Az =>
                                forceNat (Az + 1) fun A =>
                                  if (r * (m0 + 1) + A).ble (q * A) then true
                                  else if A == 1 then
                                    if (r + 1).ble q then cEExcessProperCheck q r (m0 + 1) 1
                                    else (List.range (k - m0 - 1)).reverse.any fun bz =>
                                      cUtailCheckZ q r k m0 e loss (bz + 1) dsSub
                                  else true
                              let need1 := (List.range aMax).filter fun Az =>
                                forceNat (Az + 1) fun A =>
                                  !(r * (m0 + 1) + A).ble (q * A) && !(A == 1) && !cFlatKilledCheck q r m0 A (A - 1)
                              let ok1 := okA1 && cCheckNeed1 q r m0 dsSub need1
                              let ok2 := if m0.blt 2 then true
                                else
                                  forceNat (fee m0) fun fm =>
                                    if fm == 0 then false
                                    else
                                      let need2 := (List.range aMax).filter fun Az =>
                                        forceNat (Az + 1) fun A =>
                                          !(r * (m0 + 1) + A).ble (q * A) &&
                                            (1 : Nat).ble (natMin (r + A - 1) ((gap - fm1 * A) / fm))
                                      cCheckNeed2 q r m0 gap fm1 fm dsSub need2
                              ok1 && ok2
    else false
  else false

/-! ### 4. Certificate Structures & Whole-Level / Whole-Cell Verifiers -/

structure HardECert where
  e : Nat
  rampRanges : List (Nat × List Nat × Nat × Nat)
  dz : Option (Nat × List Nat × List Nat)
  deriving Repr

inductive LevelMode where
  | dtz (d t z : Nat)
  | fastTwoPiece (groups : List (Nat × List (Nat × Nat)))
  | full (fastTP : List (Nat × List (Nat × Nat)))
         (fastDP : List (Nat × List (Nat × Nat)))
         (hardEs : List HardECert)
  deriving Repr

structure LevelCert where
  k : Nat
  mode : LevelMode
  deriving Repr

structure CellCert where
  q : Nat
  r : Nat
  levels : List LevelCert
  deriving Repr

def cCheckHardE (q r k allow : Nat) (hc : HardECert) : Bool :=
  let e := hc.e
  forceNat (e + allow) fun loss =>
    forceNat (if k.ble 1 then r + e else 1) fun nLo =>
      let rangesOk := hc.rampRanges.all fun (b, ds, lo, hi) =>
        cCheckRampRange q r k b e loss lo hi ds
      let dzOk := match hc.dz with
        | none => true
        | some (b, ds, dsSub) => cDropZeroCheck q r k e loss b ds dsSub
      let coverOk := (List.range (r + e + 1 - nLo)).all fun i =>
        forceNat (nLo + i) fun N =>
          hc.rampRanges.any (fun (_, _, lo, hi) => lo.ble N && N.ble hi) ||
            ((N == r + e) && hc.dz.isSome)
      rangesOk && dzOk && coverOk

def cCheckFastTPGroups (q r k allow : Nat) (groups : List (Nat × List (Nat × Nat))) : Bool :=
  groups.all fun (d, ivs) =>
    (2 : Nat).ble d && d.blt r && d.ble (k + 2) && (d + 1).ble (q - k) &&
    forceList (cTwoPieceTable q r d k) fun tab =>
      ivs.all fun (eLo, eHi) => cCheckFastTab r k d allow eLo eHi tab

def cCheckFastDPGroups (q r k allow : Nat) (groups : List (Nat × List (Nat × Nat))) : Bool :=
  groups.all fun (d, ivs) =>
    (2 : Nat).ble d && d.blt r &&
    forceList (cDpTable q r d (q - k) d k) fun tab =>
      ivs.all fun (eLo, eHi) => cCheckFastTab r k d allow eLo eHi tab

def cGroupsCoverE (groups : List (Nat × List (Nat × Nat))) (e : Nat) : Bool :=
  groups.any fun (_, ivs) => ivs.any fun (lo, hi) => lo.ble e && e.ble hi

def cCheckLevel (q r : Nat) (lc : LevelCert) : Bool :=
  let k := lc.k
  forceNat (cAllowance q (k + 2)) fun allow =>
    match lc.mode with
    | .dtz d t z => cCheckDTZ q r k d t z
    | .fastTwoPiece groups =>
      cCheckFastTPGroups q r k allow groups &&
      (List.range r).all fun e => cGroupsCoverE groups e
    | .full fastTP fastDP hardEs =>
      cCheckFastTPGroups q r k allow fastTP &&
      cCheckFastDPGroups q r k allow fastDP &&
      hardEs.all (fun hc => cCheckHardE q r k allow hc) &&
      (List.range r).all fun e =>
        cGroupsCoverE fastTP e || cGroupsCoverE fastDP e || hardEs.any fun hc => hc.e == e

def cCheckCell (cc : CellCert) : Bool :=
  let q := cc.q
  let r := cc.r
  forceNat (cK q r) fun Kval =>
    let levelsOk := cc.levels.all fun lc => cCheckLevel q r lc
    let coverOk := (List.range (q - q / 2 - 1)).all fun k =>
      (k + 2).ble Kval || cc.levels.any fun lc => lc.k == k
    levelsOk && coverOk

end LeanCH.AboveDiagonal.Certs
