/-!
# Zero-Import Pure-`Nat` Certificates for `kn_PairBoostV2` (`kn_PairBoostV2Certs.lean`)

Standalone, zero-Mathlib-import executable checker and `decide +kernel` certificates for the
510 `(q, r)` cells closed by `kn_PairBoostV2.lean` (`494` direct cells + `16` zero-DP `b = 0`
drop cells), leaving only the 37 open cells in `isOpen37`.

Keeping these pure-`Nat` certificates in a zero-import module keeps peak RAM during
`decide +kernel` under ~250 MB and lets `kn_PairBoostV2.lean` verify all soundness proofs
without holding Mathlib's environment in RAM during kernel reduction.
-/

namespace LeanCH.Kernel.PairBoostV2Certs

/-- Pure-`Nat` max avoiding Mathlib `LinearOrder` typeclass reduction in `decide +kernel`. -/
def natMax (a b : Nat) : Nat := if a ≤ b then b else a

/-- Pure-`Nat` min avoiding Mathlib `LinearOrder` typeclass reduction in `decide +kernel`. -/
def natMin (a b : Nat) : Nat := if a ≤ b then a else b

/-- Pure-`Nat` copy of `LeanCH.BR.ExtFloorDepth.depth` (bridged by 1-line lemma in `kn_PairBoostV2`). -/
def depthN (q r d : Nat) : Nat := natMin q (2 + d * (q - d) / r)

/-- Pure-`Nat` copy of `LeanCH.BR.ExtDeepFloor.K` (bridged by 1-line lemma in `kn_PairBoostV2`). -/
def kN (q r : Nat) : Nat :=
  let d := natMin r ((q + 1) / 2)
  if r ≤ 3 || q ≤ 6 || 2 * r - 2 ≤ q then q - q / 2
  else if 2 ≤ d && d ≤ r && 2 * d - 5 ≤ q && 2 * r - 1 ≤ d * d then natMin (q - q / 2) (depthN q r d) else 0

/-- Pure-`Nat` copy of `LeanCH.BR.ExtOddAllowance.allowance` (bridged by 1-line lemma in `kn_PairBoostV2`). -/
def allowanceN (q j : Nat) : Nat := if q % 2 == 1 && j == q - q / 2 then 1 else 0

/-- Pure-`Nat` `dpStep`. -/
def dpStepN (q d M_prev M_curr : Nat) (isT0 : Bool) : Nat :=
  if M_curr == 0 then d
  else
    let qd := q * d
    let s1 := natMin d (d + 1 - (M_curr + q - 1) / q)
    let dM := M_curr - M_prev
    let s2 := if M_curr ≤ qd && 0 < dM then natMin d (natMin dM (1 + (qd - M_curr) / dM)) else 0
    let s3 := if isT0 && M_curr ≤ qd && M_prev ≤ qd then
      natMin d (natMin (qd - M_curr) ((qd - M_prev) / d)) else 0
    natMax s1 (natMax s2 s3)

/-- Pure-`Nat` `dpIter` with early exit once `0 < q ∧ q * d < M_curr` (where `dpStep = 0`). -/
def dpIterN (q d : Nat) : Nat → Nat → Nat → Bool → Nat
  | 0, _, Mc, _ => Mc
  | s + 1, Mp, Mc, t0 =>
    if 0 < q && q * d < Mc then Mc
    else dpIterN q d s Mc (Mc + dpStepN q d Mp Mc t0) false

/-- Pure-`Nat` `dpRaw`. -/
def dpRawN (q r d a t : Nat) : Nat :=
  let t0 := natMin t a
  let Mp := if 1 ≤ t0 then (t0 - 1) * r else 0
  let Mc := t0 * r
  dpIterN q d (a - t0) Mp Mc (decide (1 ≤ t0))

/-- Pure-`Nat` precomputed `[F(m-1), ..., F(0)]` list for `dpMonotone q r d a`. -/
def dpArrN (q r d a : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 =>
    let prev := dpArrN q r d a m
    natMax (prev.headD 0) (dpRawN q r d a m) :: prev

/-- Pure-`Nat` `billV2`. -/
def billN (q r loss N d : Nat) : Nat :=
  let h := natMax 1 (N + d - r)
  h + h * (d - (loss + 1)) + (N - q)

/-- Fast 4-element candidate degree list for `O(k)` interval screening. -/
def candDsFast (q r : Nat) : List Nat :=
  let dmax := natMin r ((q + 5) / 2)
  let dm := (q + 1) / 2
  let dc := (q + 2) / 4
  ([dm, dm - 1, dm + 1, dc]).filter (fun d => decide (2 ≤ d && d ≤ dmax && 2 * d - 5 ≤ q))

/-- Full 14-element candidate degree list for fallback `N`-by-`N` checks. -/
def candDsFull (q r : Nat) : List Nat :=
  let dmax := natMin r ((q + 5) / 2)
  let dm := (q + 1) / 2
  let dc := (q + 2) / 4
  ([dm, dc, dm - 1, dm + 1, dc + 1, dc - 1, dm - 2, dm + 2, dc + 2, dc - 2, dm - 3, dm + 3, 2, 3]).filter
    (fun d => decide (2 ≤ d && d ≤ dmax && 2 * d - 5 ≤ q))

/-- Pure-`Nat` `O(k)` fold over `arr = dpArrN q r d (q - b) k`. -/
def fastESumN (r billMax k : Nat) (arr : List Nat) : Nat × Nat :=
  let rec go (t : Nat) (l : List Nat) (acc last : Nat) : Nat × Nat :=
    match l with
    | [] => (acc, last)
    | Fval :: rest =>
      let v := Fval - (billMax + r * t)
      go (t - 1) rest (acc + v) v
  go (k - 1) arr 0 0

/-- Pure-`Nat` `O(k)` interval check at `b = k` covering all `e ∈ [eLo, eHi]` and all `1 ≤ N ≤ r + e`. -/
def checkFastEBk (r k d eLo eHi : Nat) (arr : List Nat) : Bool :=
  let billMax := natMax (d * d - eLo * eLo) (d + r)
  let res := fastESumN r billMax k arr
  let M := 2 * eHi - (1 + res.2)
  decide (4 * r * (k * (r - 1 + 2 * eHi)) + M * M < 4 * r * res.1)

/-- Pure-`Nat` `O(k)` check for `b = 0` drops (`loss = A - 1`). -/
def checkFastEDrop (r k d A : Nat) (arr : List Nat) : Bool :=
  let billMax := natMax (d * d + d + A - A * A) (d + r)
  let res := fastESumN r billMax k arr
  let M := 2 * A - (1 + res.2)
  decide (4 * r * (k * (r - 1 + 2 * A)) + M * M < 4 * r * res.1)

/-- Pure-`Nat` `O(k)` split-`N` interval check (`N < r` at `b = k` + `N ≥ r` at `b = k - 1`, `k ≥ 3`). -/
def checkFastESplit (r k d eLo eHi : Nat) (arr0 arr1 : List Nat) : Bool :=
  if k < 3 then false
  else
    let billLo := natMax ((d - 1) * (d - eLo) + 1) (d + r - 1)
    let resA := fastESumN r billLo k arr0
    let xTermA := if 2 ≤ eHi then (eHi + 1) * (eHi - (2 + resA.2)) else 0
    if !(decide (r * (k * (r - 1 + 2 * eHi)) + xTermA < r * resA.1)) then false
    else
      let billHi := natMax (d * d - eLo * eLo) (d + eHi)
      let resB := fastESumN r billHi k arr1
      let MB := 2 * eHi - (1 + resB.2)
      decide (4 * r * (k * (r - 1 + 2 * eHi)) + MB * MB < 4 * r * resB.1)

/-- Pure-`Nat` shifted `rampV2` checker (`fShift = rampV2 + 4 * r`), valid for `1 ≤ b ≤ k ≤ b + 2`, `0 < N ≤ r + e`, `e < r`. -/
def checkRampFastN (q r k b e N loss : Nat) (tblB : List (Nat × List Nat)) : Bool :=
  let tbl' := tblB.filter (fun p => decide (natMax 1 (N + p.1 - r) ≤ N))
  if tbl'.isEmpty then false
  else if !(decide (1 ≤ b ∧ b ≤ k ∧ k ≤ b + 2)) then false
  else
    let x := r + e - N
    let bills := tbl'.map (fun p => (billN q r loss N p.1, p.2))
    let rec go (t step : Nat) (cur : List (Nat × List Nat)) (prevF sumF : Nat) (ok : Bool) : Bool :=
      match step with
      | 0 =>
        ok && decide (r * k * (5 * r - 1 + 2 * e) + x * (2 * e + 4 * r) <
          r * sumF + x * prevF + x * (x + 1))
      | step' + 1 =>
        let fv :=
          if b ≤ t then
            let eb := r * b
            let mval := cur.foldl (fun acc pr => natMax acc (pr.2.headD 0 - (pr.1 + eb))) 0
            mval + (2 * (r * b + N + r) - 2 * (r * t))
          else if N ≤ r * t + r then
            let eb := r * t + r - N
            let mval := cur.foldl (fun acc pr => natMax acc (pr.2.headD 0 - (pr.1 + eb))) 0
            mval + 4 * r
          else
            let mval := cur.foldl (fun acc pr => natMax acc (pr.2.headD 0 - pr.1)) 0
            mval + 2 * (N - r) + 4 * r
        let ok' := ok && (t == k - 1 || decide (fv ≤ prevF + 2 * r))
        let nextCur := cur.map (fun pr => (pr.1, pr.2.tail))
        go (t - 1) step' nextCur fv (sumF + fv) ok'
    go (k - 1) k bills 0 0 true

/-- On-demand lazy direct checker: tests single `(c, d)` pairs first before full `max_d`. -/
def checkPairLazyN (q r k e N loss : Nat) : Bool :=
  let dmax := natMin r ((q + 5) / 2)
  let dm := (q + 1) / 2
  let dc := (q + 2) / 4
  let quickDs := ([dm, dc, dm - 1, dm + 1, dc + 1, dc - 1]).filter
    (fun d => decide (2 ≤ d && d ≤ dmax && 2 * d - 5 ≤ q && natMax 1 (N + d - r) ≤ N))
  let cs := ([1, 2, 0]).filter (fun c => decide (c < k))
  (cs.any fun c => quickDs.any fun d =>
    checkRampFastN q r k (k - c) e N loss [(d, dpArrN q r d (q - (k - c)) k)]) ||
  (let ds := candDsFull q r
   cs.any fun c =>
     checkRampFastN q r k (k - c) e N loss (ds.map (fun d => (d, dpArrN q r d (q - (k - c)) k))))

/-- Single-degree `dm` interval check (covers most `(q, r, k)` with 1–2 `dpArrN` calls). -/
def checkIntervalOne (q r k eLo eHi : Nat) : Bool :=
  let dm := (q + 1) / 2
  let dmax := natMin r ((q + 5) / 2)
  if 2 ≤ dm && dm ≤ dmax && 2 * dm - 5 ≤ q then
    let arr0 := dpArrN q r dm (q - k) k
    if checkFastEBk r k dm eLo eHi arr0 then true
    else if 3 ≤ k && checkFastESplit r k dm eLo eHi arr0 (dpArrN q r dm (q - (k - 1)) k) then true
    else false
  else false

/-- Multi-degree `candDsFast` interval check. -/
def checkIntervalFast (q r k eLo eHi : Nat) : Bool :=
  if checkIntervalOne q r k eLo eHi then true
  else
    let ds := candDsFast q r
    (ds.any fun d => checkFastEBk r k d eLo eHi (dpArrN q r d (q - k) k)) ||
    (3 ≤ k && ds.any fun d => checkFastESplit r k d eLo eHi (dpArrN q r d (q - k) k) (dpArrN q r d (q - (k - 1)) k))

/-- Binary interval-splitting collector returning only the `e ∈ [eLo, eHi]` not closed by `checkIntervalFast`. -/
def collectHardEsN (q r k : Nat) : Nat → Nat → Nat → List Nat
  | 0, eLo, eHi =>
    if eHi < eLo then []
    else if checkIntervalFast q r k eLo eHi then []
    else (List.range (eHi + 1 - eLo)).map (fun j => eLo + j)
  | fuel' + 1, eLo, eHi =>
    if eHi < eLo then []
    else if checkIntervalFast q r k eLo eHi then []
    else if eLo == eHi then [eLo]
    else
      let mid := (eLo + eHi) / 2
      collectHardEsN q r k fuel' eLo mid ++ collectHardEsN q r k fuel' (mid + 1) eHi

/-- Pure-`Nat` direct cell checker. -/
def checkDirectCellN (q r : Nat) : Bool :=
  let kLo := if kN q r ≤ 1 then 0 else kN q r - 1
  let kHi := q - q / 2 - 2
  if kHi < kLo then true
  else
    (List.range (kHi + 1 - kLo)).all fun i =>
      let k := kLo + i
      let allow := allowanceN q (k + 2)
      if r ≤ allow then true
      else
        let eMax := r - 1 - allow
        let hardEs :=
          if k == 0 then List.range (eMax + 1)
          else collectHardEsN q r k 3 0 eMax
        hardEs.all fun e =>
          let loss := e + allow
          let nLo := if k ≤ 1 then r + e else 1
          (List.range (r + e + 1 - nLo)).all fun j =>
            checkPairLazyN q r k e (nLo + j) loss

/-- Pure-`Nat` list `[fShift(1), ..., fShift(k)]` where `fShift(i) = rampV2(i) + 4 * r`. -/
def rampShiftListN (q r k b N loss : Nat) (tblB : List (Nat × List Nat)) : List Nat :=
  let bills := tblB.map (fun p => (billN q r loss N p.1, p.2))
  let rec go (t step : Nat) (cur : List (Nat × List Nat)) (acc : List Nat) : List Nat :=
    match step with
    | 0 => acc.reverse
    | step' + 1 =>
      let fv :=
        if b ≤ t then
          let eb := r * b
          let mval := cur.foldl (fun a pr => natMax a (pr.2.headD 0 - (pr.1 + eb))) 0
          mval + (2 * (r * b + N + r) - 2 * (r * t))
        else if N ≤ r * t + r then
          let eb := r * t + r - N
          let mval := cur.foldl (fun a pr => natMax a (pr.2.headD 0 - (pr.1 + eb))) 0
          mval + 4 * r
        else
          let mval := cur.foldl (fun a pr => natMax a (pr.2.headD 0 - pr.1)) 0
          mval + 2 * (N - r) + 4 * r
      go (t - 1) step' (cur.map (fun pr => (pr.1, pr.2.tail))) (fv :: acc)
  go (k - 1) k bills []

/-- Pure-`Nat` zero-DP `b = 0` drop checker for `x = 0` excursion tuples (closes all 29 tuples across all 16 cells). -/
def checkDropZeroN (q r k e N loss : Nat) : Bool :=
  let xNat := r + e - N
  if xNat != 0 then false
  else
    let branchOk :=
      decide ((e ≤ 1) ∨ (r + 2 ≤ q ∧ N ≤ q) ∨ (14 ≤ q ∧ k + 1 ≤ (r + 1) / 2 ∧ e = 2 ∧ 2 ≤ loss))
    if !branchOk || k < 3 then false
    else
      let b := k - 1
      let ds := (candDsFull q r).filter (fun d => decide (natMax 1 (N + d - r) ≤ N))
      if ds.isEmpty then false
      else
        let tblB := ds.map (fun d => (d, dpArrN q r d (q - b) k))
        let fList := rampShiftListN q r k b N loss tblB
        let feesOk := (List.range (k - 1)).all fun j =>
          fList.getD (j + 1) 0 ≤ fList.getD j 0 + 2 * r
        if !feesOk then false
        else
          let sumF := fList.foldl (· + ·) 0
          let lhsShift := r * k * (5 * r - 1 + 2 * e)
          let rhsShift := r * sumF
          if lhsShift < rhsShift then true
          else
            let gap := lhsShift - rhsShift
            let fee (i : Nat) : Nat := if i == 0 then 0 else 2 * r + fList.getD (i - 1) 0 - fList.getD i 0
            let feeArr := (List.range k).map fee
            let dsFast := candDsFast q r
            (List.range (k - 2)).all fun idx =>
              let m' := idx + 1
              let fm1 := feeArr.getD (m' + 1) 0
              if fm1 == 0 then false
              else
                let aMax := gap / fm1
                if aMax == 0 then true
                else
                  let fm := feeArr.getD m' 0
                  let minBefore := (List.range m').foldl (fun acc j =>
                    if 2 ≤ j then natMin acc (feeArr.getD j 0) else acc) 1000000000
                  let survAs := ((List.range aMax).map (· + 1)).filter fun A =>
                    let dOrd := natMin (r - 1) A
                    !((dOrd == 1 || (2 ≤ dOrd && 2 * dOrd - 5 ≤ q)) && r * (m' + 1) + A ≤ q * dOrd)
                  if survAs.isEmpty then true
                  else
                    let hardAs := survAs.filter fun A =>
                      !(dsFast.any fun d => checkFastEDrop r m' d A (dpArrN q r d (q - m') m'))
                    hardAs.all fun A =>
                      let ps :=
                        if m' == 1 then [0]
                        else if fm == 0 then []
                        else List.range (gap / fm + 1)
                      if m' != 1 && fm == 0 then false
                      else
                        ps.all fun p =>
                          let baseCost := (if 2 ≤ m' then fm * p else 0) + fm1 * A
                          let cost :=
                            if A ≤ 1 && p ≤ 1 then
                              if m' ≤ 2 then gap + 1 else baseCost + 2 * minBefore
                            else baseCost
                          if gap < cost then true
                          else
                            let Nm := r + A - p
                            if Nm == 0 || 2 * q < Nm || (A == 1 && q < Nm) then false
                            else checkPairLazyN q r m' A Nm (A - 1)

/-- Pure-`Nat` excursion cell checker. -/
def checkExcursionCellN (q r : Nat) : Bool :=
  let kLo := if kN q r ≤ 1 then 0 else kN q r - 1
  let kHi := q - q / 2 - 2
  if kHi < kLo then true
  else
    (List.range (kHi + 1 - kLo)).all fun i =>
      let k := kLo + i
      let allow := allowanceN q (k + 2)
      if r ≤ allow then true
      else
        let eMax := r - 1 - allow
        let hardEs :=
          if k == 0 then List.range (eMax + 1)
          else collectHardEsN q r k 3 0 eMax
        hardEs.all fun e =>
          let loss := e + allow
          let nLo := if k ≤ 1 then r + e else 1
          (List.range (r + e + 1 - nLo)).all fun j =>
            let N := nLo + j
            checkPairLazyN q r k e N loss || checkDropZeroN q r k e N loss

/-- Exact 37 open `(q, r)` cells remaining above the diagonal (`r ≥ 1, q ≥ r`):
- 28 on the diagonal `q = r`: `r ∈ {12..36, 38, 40, 42}`
- 9 on the first super-diagonal `q = r + 1`: `r ∈ {19, 21, 23, 25, 27, 29, 31, 33, 35}` -/
def isOpen37 (q r : Nat) : Bool :=
  (q == r && ((12 ≤ r && r ≤ 36) || r == 38 || r == 40 || r == 42)) ||
  (q == r + 1 && (r == 19 || r == 21 || r == 23 || r == 25 || r == 27 || r == 29 || r == 31 || r == 33 || r == 35))

/-- The 16 cells closed by `checkExcursionCellN` (all 7 remaining `j = 2` cells + 9 `j = 1` cells). -/
def excursion16Cells : List (Nat × Nat) :=
  [(14, 13), (16, 15), (18, 17), (19, 18), (20, 18), (21, 20), (22, 20), (23, 22),
   (24, 22), (25, 24), (26, 24), (27, 26), (28, 26), (30, 28), (32, 30), (38, 37)]

/-- Direct cells in `strip_frontier_80` for a given `r`-range `[rLo, rHi)`. -/
def checkDirectRangeN (rLo rHi : Nat) : Bool :=
  (List.range (rHi - rLo)).all fun i =>
    let r := rLo + i
    (List.range 10).all fun j =>
      let q := r + j
      if q + 6 ≤ 2 * r && q ^ 3 ≤ 80 * r ^ 2 then
        if isOpen37 q r || excursion16Cells.contains (q, r) then true
        else checkDirectCellN q r
      else true

theorem cert_excursion_16 :
    excursion16Cells.all (fun p => checkExcursionCellN p.1 p.2) = true := by
  decide +kernel

theorem cert_direct_7_35 : checkDirectRangeN 7 35 = true := by decide +kernel
theorem cert_direct_35_50 : checkDirectRangeN 35 50 = true := by decide +kernel
theorem cert_direct_50_65 : checkDirectRangeN 50 65 = true := by decide +kernel
theorem cert_direct_65_80 : checkDirectRangeN 65 80 = true := by decide +kernel

end LeanCH.Kernel.PairBoostV2Certs
