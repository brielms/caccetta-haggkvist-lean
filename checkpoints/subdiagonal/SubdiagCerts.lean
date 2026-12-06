/-!
# Zero-Import Pure-`Nat` Subdiagonal Finite-Box Verifiers
(`checkpoints/subdiagonal/SubdiagCerts.lean`)

Zero-Mathlib executable kernel verifiers for all three subdiagonal finite boxes:
1. **`P₀` (`r = q + 1`, complete-fan-free + odd-top allowance):** ALL `45 ≤ q ≤ 235`
2. **`P_alt` (`r = q + 1`, unconditional collar floor):** ALL `46 ≤ q ≤ 235`
3. **`P_lin` (`r = q + 2`, unconditional linear collar floor):** ALL `38 ≤ q ≤ 231`

Uses a four-tier pure-`Nat` engine with ZERO certificate tables and ZERO `native_decide`:
- **Tier 0A (`cCheckQZeroLoop`):** Zero-`k`-loop, zero-`e`-loop, zero-`N`-loop, zero-`dpIter`-loop
  closed-form linear DP bound (closes 100% of `q ∈ [78..235]` for `P₀`, `[84..235]` for `P_alt`,
  and `[82..231]` for `P_lin` in single `O(1)` arithmetic per `t`!).
- **Tier 0B (`cCheckQFast`):** Zero-`k`-loop exact-`dpRaw` check on the short middle bands
  `[60..77]`, `[66..83]`, `[66..81]` using `d = q / 4 + 1`.
- **Tier 1 (`cCheckO1`):** Per-`k` lazy zero-`e`-loop, zero-`N`-loop `ellSubdiag`-boosted
  exact-`dpMono` quadratic check on the bottom band.
- **Tier 2 (`cCheckRectBisect`):** Adaptive 2D monotone-corner + parabola-endpoint bisector
  over `(e, N)` on the 87 remaining bottom-strip `(q, k)` pairs.
-/

set_option autoImplicit false

namespace LeanCH.Subdiagonal.Certs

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
  | (b, []) :: rest, f => cForceTailTbl rest fun rest' => f ((b, []) :: rest')
  | (b, _ :: ms) :: rest, f => cForceTailTbl rest fun rest' => f ((b, ms) :: rest')

@[inline] def cNatMax (a b : Nat) : Nat :=
  cForceNat a fun a' => cForceNat b fun b' => if a'.ble b' then b' else a'

@[inline] def cNatMin (a b : Nat) : Nat :=
  cForceNat a fun a' => cForceNat b fun b' => if a'.ble b' then a' else b'

@[inline] def cPeelCap (q m : Nat) : Nat :=
  cForceNat (m / q) fun k => (q * k * (k - 1)) / 2 + (m % q) * k

def cBillSubdiag (q r loss nCard d : Nat) : Nat :=
  cForceNat (cNatMax 1 (nCard + d - r)) fun h =>
    h + h * (d - (loss + 1)) + (cPeelCap q nCard - cPeelCap q (nCard - h))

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
    cForceNat (cDpStep q d M_prev M_curr) fun step =>
      if step.ble 0 then M_curr
      else cForceNat (M_curr + step) fun nxt => cDpIter q d steps M_curr nxt

def cP0 (q s : Nat) : Nat := (q + 1) * s
def cPAlt (q s : Nat) : Nat := (q + 1) * s - s / 2
def cPLinQ2 (q s : Nat) : Nat := if s.ble 0 then 0 else (q + 1) * s + 1

def cFloor (mode q s : Nat) : Nat :=
  match mode with
  | 0 => cP0 q s
  | 1 => cPAlt q s
  | _ => cPLinQ2 q s

def cDpRaw (mode q r d a t : Nat) : Nat :=
  if a.ble t then cFloor mode q a
  else
    cForceNat (if (1).ble t then cFloor mode q (t - 1) else 0) fun Mp =>
      cForceNat (cFloor mode q t) fun Mc =>
        cForceNat (cNatMax (Mc + cDpStep q d Mp Mc) (cNatMax Mc (cFloor mode q (t + 1) + d - r)))
          fun Mc1 => cDpIter q d (a - (t + 1)) Mc Mc1

/-- Zero-loop `O(1)` closed-form lower bound on `cDpRaw` (via `dpIter_ge_min_cap`). -/
def cDpLinBound (mode q r d a t : Nat) : Nat :=
  if a.ble t then cFloor mode q a
  else
    cForceNat (cFloor mode q t) fun Pt =>
      cForceNat (cNatMin d (cFloor mode q (t + 1) + d - r - Pt)) fun delta =>
        if delta.ble 0 then Pt
        else cNatMin (q * d - (d - 1) * d) (Pt + (a - t) * delta)

def cDpMonoListAux (mode q r d a : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | rem + 1, t, curMax, acc =>
    cForceNat (cNatMax curMax (cDpRaw mode q r d a t)) fun m =>
      cDpMonoListAux mode q r d a rem (t + 1) m (m :: acc)

def cDpMonoList (mode q r d a k : Nat) : List Nat :=
  cDpMonoListAux mode q r d a k 0 0 []

def cEllSubdiag (mode q r k b nCard loss j : Nat) : Nat :=
  cForceNat (k - j) fun t =>
    if b.ble t then cFloor mode q b
    else if t == b - 1 then cFloor mode q (t + 1) - nCard
    else cFloor mode q (t + 2) + loss + 1 - r - nCard

/-- Check low-depth budget uniformly for `(mode, q, k)` using `dL = q / 2`. -/
def cCheckLowDepth (mode q k : Nat) : Bool :=
  cForceNat (q / 2) fun dL =>
    cForceNat (cFloor mode q k) fun pk =>
      match mode with
      | 0 => (pk + dL * dL + 1).ble (q * dL) && (dL + 2 * q + 2).ble (dL * dL + 1)
      | 1 => (pk + dL * dL).ble (q * dL) && (dL + 2 * (q + 1)).ble (dL * dL)
      | _ =>
        let rp := q + 1
        (pk + dL * dL + 1).ble (q * dL) && (pk + dL + 2 * rp + (q + 2)).ble (q * dL)

/-- Smallest `k ≥ 1` where `cCheckLowDepth` ceases to hold. -/
def cLowDepthEndAux (mode q kMax : Nat) : Nat → Nat → Nat
  | 0, k => k
  | rem + 1, k =>
    if kMax.blt k then k
    else if cCheckLowDepth mode q k then cLowDepthEndAux mode q kMax rem (k + 1)
    else k

def cLowDepthEnd (mode q : Nat) : Nat :=
  cForceNat (q - q / 2 - 2) fun kMax =>
    cLowDepthEndAux mode q kMax kMax 1

/-! ### Tier 0 & Tier 1: Lazy `O(1)`-in-`(e, N)` Super Checkers -/

def cO1LazyP0 (useLin : Bool) (q k d a : Nat) : Nat → Nat → Nat → Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _, _, ok1, ok2 => ok1 && ok2
  | rem + 1, t0, curMax, sumM, sumP, ok1, ok2 =>
    let raw := if useLin then cDpLinBound 0 q (q + 1) d a (t0 - 1)
      else cDpRaw 0 q (q + 1) d a (t0 - 1)
    cForceNat (cNatMax curMax raw) fun m =>
      cForceNat (sumM + m) fun sM =>
        cForceNat (sumP + cP0 q (t0 - 1)) fun sP =>
          cForceBool (ok1 ||
            (4 * t0 * k * (q - 2) + (t0 + 2) * (t0 + 2) +
              4 * t0 * (t0 * (d * d + 1) + sP + t0 + 2)).blt (4 * t0 * sM)) fun ok1' =>
            cForceBool (ok2 ||
              (k * (q - 2) + (t0 + 2) * q + t0 * (d + q + 2) + sP + t0 + 2).blt sM) fun ok2' =>
              if ok1' && ok2' then true
              else cO1LazyP0 useLin q k d a rem (t0 + 1) m sM sP ok1' ok2'

def cO1LazyPAlt (useLin : Bool) (q k d a : Nat) : Nat → Nat → Nat → Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _, _, ok1, ok2 => ok1 && ok2
  | rem + 1, t0, curMax, sumMq, sumP, ok1, ok2 =>
    let raw := if useLin then cDpLinBound 1 q (q + 1) d a (t0 - 1)
      else cDpRaw 1 q (q + 1) d a (t0 - 1)
    cForceNat (cNatMax curMax raw) fun m =>
      cForceNat (sumMq + m + q) fun sM =>
        cForceNat (sumP + cPAlt q t0) fun sP =>
          cForceNat (2 * k + q * (t0 + 2)) fun gap =>
            cForceBool (ok1 ||
              (4 * q * t0 * (q + 1) * k * q + gap * gap +
                4 * q * q * t0 * (t0 * d * d + sP)).blt (4 * q * q * t0 * sM)) fun ok1' =>
              cForceBool (ok2 ||
                ((q + 1) * k * q + gap * q + q * (t0 * (d + q + 1) + sP)).blt (q * sM)) fun ok2' =>
                if ok1' && ok2' then true
                else cO1LazyPAlt useLin q k d a rem (t0 + 1) m sM sP ok1' ok2'

def cO1LazyPLin (useLin : Bool) (q k d a : Nat) : Nat → Nat → Nat → Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _, _, ok1, ok2 => ok1 && ok2
  | rem + 1, t0, curMax, sumMr, sumP, ok1, ok2 =>
    let rp := q + 1
    let peelHi := q + 2
    let raw := if useLin then cDpLinBound 2 q (q + 2) d a (t0 - 1)
      else cDpRaw 2 q (q + 2) d a (t0 - 1)
    cForceNat (cNatMax curMax raw) fun m =>
      cForceNat (sumMr + m + rp) fun sM =>
        cForceNat (sumP + cPLinQ2 q t0) fun sP =>
          cForceBool (ok1 ||
            (4 * t0 * (k * (rp - 5) + 4) + (t0 + 2) * (t0 + 2) +
              4 * t0 * (t0 * (d * d + 1) + sP + t0 + 2)).blt (4 * t0 * sM)) fun ok1' =>
            cForceBool (ok2 ||
              (k * (rp - 5) + 4 + (t0 + 2) * q + t0 * (d + rp + peelHi) + sP + t0 + 2).blt sM)
              fun ok2' =>
              if ok1' && ok2' then true
              else cO1LazyPLin useLin q k d a rem (t0 + 1) m sM sP ok1' ok2'

def cO1Ds (q : Nat) : List Nat :=
  [q / 4 + 1, q / 3]

def cCheckO1Lim (useLin : Bool) (mode q k lim d : Nat) : Bool :=
  cForceNat d fun d' =>
    if !(2).ble d' then false
    else
      let maxD := if mode == 2 then q - 1 else q
      if !d'.ble maxD then false
      else
        cForceNat (q - k) fun a =>
          match mode with
          | 0 => cO1LazyP0 useLin q k d' a lim 1 0 0 0 false false
          | 1 => cO1LazyPAlt useLin q k d' a lim 1 0 0 0 false false
          | _ => cO1LazyPLin useLin q k d' a lim 1 0 0 0 false false

def cCheckO1 (mode q k : Nat) : Bool :=
  (2).ble k && (cO1Ds q).any (fun d => cCheckO1Lim false mode q k (cNatMin (k - 1) 12) d)

/-- **Tier 0A / 0B (Zero-`k`-loop Single-`kMax` Dominance):**
`useLin = true` uses zero-loop `cDpLinBound`; `useLin = false` uses exact `cDpRaw`. -/
def cCheckQFast (useLin : Bool) (mode q : Nat) : Bool :=
  cForceNat (q - q / 2 - 2) fun kMax =>
    cForceNat (cLowDepthEnd mode q) fun kLo =>
      (2).ble kLo && cCheckO1Lim useLin mode q kMax (kLo - 1) (q / 4 + 1)

def cCheckRangeFast (useLin : Bool) (mode lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all (fun i => cCheckQFast useLin mode (lo + i))

/-! ### Tier 2: Adaptive 2D Monotone-Rectangle + Parabola-Endpoint Bisector -/

def cRectDs (q : Nat) : List Nat :=
  [q / 4 + 2, (5 * q) / 12]

def cEvalCornerFwd (mode q r k b nHi lossLo : Nat) :
    Nat → Nat → List (Nat × List Nat) → Nat → Nat × Nat
  | 0, _, _, acc => (acc, 0)
  | rem + 1, j, tbl, acc =>
    cForceNat (cEllSubdiag mode q r k b nHi lossLo j) fun el =>
      let dm := tbl.foldl (fun best pair =>
        match pair.2 with
        | [] => best
        | m :: _ => cNatMax best (m - pair.1)) 0
      cForceNat (cNatMax el dm + el) fun gj =>
        let dPj := cFloor mode q j - cFloor mode q (j - 1)
        cForceNat (acc + dPj * gj) fun acc' =>
          match rem with
          | 0 => (acc', gj)
          | _ + 1 =>
            cForceTailTbl tbl fun tbl' =>
              cForceNat (j + 1) fun j' =>
                cEvalCornerFwd mode q r k b nHi lossLo rem j' tbl' acc'

def cCheckRectCorner (mode q r k b dP1 Pk lossLo eLo eHi nLo nHi : Nat)
    (dpRevTbl : List (Nat × List Nat)) : Bool :=
  cForceNat (q / 2) fun dL =>
    cForceNat (dP1 + eLo - nHi) fun xLo =>
      cForceNat (dP1 + eHi - nLo) fun xHi =>
        if (Pk + xHi + cBillSubdiag q r lossLo nHi dL).ble (q * dL) then true
        else
          cForcePairSpine
            (dpRevTbl.map (fun pair => (cBillSubdiag q r lossLo nHi pair.1, pair.2)))
            fun tbl =>
              match cEvalCornerFwd mode q r k b nHi lossLo k 1 tbl 0 with
              | (sumBase, gk) =>
                cForceNat (Pk + xLo) fun uLo =>
                  cForceNat (Pk + xHi) fun uHi =>
                    (uLo * (uLo - 1)).blt (sumBase + xLo * gk) &&
                      (uHi * (uHi - 1)).blt (sumBase + xHi * gk)

def cCheckRectBisect (mode q r k b dP1 Pk loff : Nat) (dpRevTbl : List (Nat × List Nat)) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | fuel, eLo, eHi, nLo, nHi =>
    if (dP1 + eHi).blt nLo then true
    else
      cForceNat (cNatMin nHi (dP1 + eHi)) fun nHi' =>
        cForceNat (eLo + loff) fun lossLo =>
          if cCheckRectCorner mode q r k b dP1 Pk lossLo eLo eHi nLo nHi' dpRevTbl then true
        else
          match fuel with
          | 0 => false
          | fuel' + 1 =>
            if eLo == eHi && nLo == nHi' then false
            else if (nHi' - nLo).ble (eHi - eLo) then
              cForceNat ((eLo + eHi) / 2) fun mid =>
                cCheckRectBisect mode q r k b dP1 Pk loff dpRevTbl fuel' eLo mid nLo nHi' &&
                  cCheckRectBisect mode q r k b dP1 Pk loff dpRevTbl fuel' (mid + 1) eHi nLo nHi'
            else
              cForceNat ((nLo + nHi') / 2) fun mid =>
                cCheckRectBisect mode q r k b dP1 Pk loff dpRevTbl fuel' eLo eHi nLo mid &&
                  cCheckRectBisect mode q r k b dP1 Pk loff dpRevTbl fuel' eLo eHi (mid + 1) nHi'

def cCheckTier2WithB (mode q r k b dP2 loff : Nat) : Bool :=
  if !(1).ble b || !b.ble k || !(2 * b).ble q then false
  else
    let ds := (cRectDs q).filter (fun d => (2).ble d && d.ble q)
    cForceTbl (ds.map (fun d => (d, (cDpMonoList mode q r d (q - b) k).reverse))) fun dpRevTbl =>
      cForceNat (cFloor mode q (k + 1) - cFloor mode q k) fun dP1 =>
        cForceNat (cFloor mode q k) fun Pk =>
          cCheckRectBisect mode q r k b dP1 Pk loff dpRevTbl 18 0 (dP2 - 1) 1 (dP1 + dP2 - 1)

def cCheckStep (mode q k : Nat) : Bool :=
  if cCheckLowDepth mode q k then true
  else if cCheckO1 mode q k then true
  else
    let r := if mode == 2 then q + 2 else q + 1
    let dP2 :=
      match mode with
      | 0 => if q % 2 == 1 && k + 2 == q - q / 2 then q else q + 1
      | 1 => cPAlt q (k + 2) - cPAlt q (k + 1)
      | _ => q + 1
    let loff := r - dP2
    [k - 1, k].any (fun b => cCheckTier2WithB mode q r k b dP2 loff)

def cCheckQ (mode q : Nat) : Bool :=
  let kMax := q - q / 2 - 2
  (List.range kMax).all (fun i => cCheckStep mode q (i + 1))

def cCheckRange (mode lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all (fun i => cCheckQ mode (lo + i))

/-! ### Kernel-Verified Finite Box Theorems (`decide +kernel`, ZERO `native_decide`) -/

-- 1. P₀ (Theorem 3 + Bi-Regular CHdegAt q (q+1)): ALL 45 ≤ q ≤ 235
theorem p0_box_45_59 : cCheckRange 0 45 60 = true := by decide +kernel
theorem p0_box_60_77 : cCheckRangeFast false 0 60 78 = true := by decide +kernel
theorem p0_box_78_235 : cCheckRangeFast true 0 78 236 = true := by decide +kernel

-- 2. P_alt (Theorem 1: Sharp r = q+1 Collar Floor): ALL 46 ≤ q ≤ 235
theorem pAlt_box_46_65 : cCheckRange 1 46 66 = true := by decide +kernel
theorem pAlt_box_66_83 : cCheckRangeFast false 1 66 84 = true := by decide +kernel
theorem pAlt_box_84_235 : cCheckRangeFast true 1 84 236 = true := by decide +kernel

-- 3. P_lin (Theorem 2A: Sharp r = q+2 Linear Collar Floor): ALL 38 ≤ q ≤ 231
theorem pLin_box_38_65 : cCheckRange 2 38 66 = true := by decide +kernel
theorem pLin_box_66_81 : cCheckRangeFast false 2 66 82 = true := by decide +kernel
theorem pLin_box_82_231 : cCheckRangeFast true 2 82 232 = true := by decide +kernel

end LeanCH.Subdiagonal.Certs

/-- info: 'LeanCH.Subdiagonal.Certs.p0_box_45_59' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.Certs.p0_box_45_59
/-- info: 'LeanCH.Subdiagonal.Certs.p0_box_60_77' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.Certs.p0_box_60_77
/-- info: 'LeanCH.Subdiagonal.Certs.p0_box_78_235' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.Certs.p0_box_78_235
/-- info: 'LeanCH.Subdiagonal.Certs.pAlt_box_46_65' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.Certs.pAlt_box_46_65
/-- info: 'LeanCH.Subdiagonal.Certs.pAlt_box_66_83' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.Certs.pAlt_box_66_83
/-- info: 'LeanCH.Subdiagonal.Certs.pAlt_box_84_235' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.Certs.pAlt_box_84_235
/-- info: 'LeanCH.Subdiagonal.Certs.pLin_box_38_65' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.Certs.pLin_box_38_65
/-- info: 'LeanCH.Subdiagonal.Certs.pLin_box_66_81' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.Certs.pLin_box_66_81
/-- info: 'LeanCH.Subdiagonal.Certs.pLin_box_82_231' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.Certs.pLin_box_82_231
