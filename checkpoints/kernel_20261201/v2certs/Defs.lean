/-!
# Zero-Import Pure-`Nat` Certificate Engine for `kn_PairBoostV2` (`v2certs/Defs.lean`)

Standalone, zero-Mathlib-import executable checker for the 510 `(q, r)` cells closed by
`kn_PairBoostV2.lean` (`494` direct cells + `16` zero-DP `b = 0` drop cells), leaving only
the 37 open cells in `isOpen37`.

Uses strict `forceNat` / `forceList` / `forceTbl` evaluation to prevent call-by-name expression
duplication in Lean 4's kernel during `decide +kernel`.
-/

namespace LeanCH.Kernel.PairBoostV2Certs

/-- Strict `Nat` forcing combinator preventing call-by-name AST blowup in `decide +kernel`. -/
def forceNat {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- Strict `List Nat` forcing combinator. -/
def forceList {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | x :: xs, f => forceNat x fun x' => forceList xs fun xs' => f (x' :: xs')

/-- Strict `List (Nat × List Nat)` forcing combinator. -/
def forceTbl {α : Type} : List (Nat × List Nat) → (List (Nat × List Nat) → α) → α
  | [], f => f []
  | (d, xs) :: rest, f =>
    forceNat d fun d' => forceList xs fun xs' => forceTbl rest fun rest' => f ((d', xs') :: rest')

/-- Pure-`Nat` max using `Nat.ble` directly (no `Decidable`/`ite` proof terms in kernel). -/
def natMax (a b : Nat) : Nat := match a.ble b with | true => b | false => a

/-- Pure-`Nat` min using `Nat.ble` directly (no `Decidable`/`ite` proof terms in kernel). -/
def natMin (a b : Nat) : Nat := match a.ble b with | true => a | false => b

/-- Pure-`Nat` copy of `LeanCH.BR.ExtFloorDepth.depth`. -/
def depthN (q r d : Nat) : Nat := natMin q (2 + d * (q - d) / r)

/-- Pure-`Nat` copy of `LeanCH.BR.ExtDeepFloor.K`. -/
def kN (q r : Nat) : Nat :=
  let d := natMin r ((q + 1) / 2)
  if r ≤ 3 || q ≤ 6 || 2 * r - 2 ≤ q then q - q / 2
  else if 2 ≤ d && d ≤ r && 2 * d - 5 ≤ q && 2 * r - 1 ≤ d * d then natMin (q - q / 2) (depthN q r d) else 0

/-- Pure-`Nat` copy of `LeanCH.BR.ExtOddAllowance.allowance`. -/
def allowanceN (q j : Nat) : Nat := if q % 2 == 1 && j == q - q / 2 then 1 else 0

/-- Pure-`Nat` `dpStep`. -/
def dpStepN (q d M_prev M_curr : Nat) (isT0 : Bool) : Nat :=
  match M_curr with
  | 0 => d
  | _ =>
    let qd := q * d
    let s1 := natMin d (d + 1 - (M_curr + q - 1) / q)
    let dM := M_curr - M_prev
    let s2 := match M_curr.ble qd, (0 : Nat).blt dM with
      | true, true => natMin d (natMin dM (1 + (qd - M_curr) / dM))
      | _, _ => 0
    let s3 := match isT0, M_curr.ble qd, M_prev.ble qd with
      | true, true, true => natMin d (natMin (qd - M_curr) ((qd - M_prev) / d))
      | _, _, _ => 0
    natMax s1 (natMax s2 s3)

/-- Pure-`Nat` `dpIter` with early exit once `0 < q ∧ q * d < M_curr` and strict `forceNat`. -/
def dpIterN (q d : Nat) : Nat → Nat → Nat → Bool → Nat
  | 0, _, Mc, _ => Mc
  | s + 1, Mp, Mc, t0 =>
    match (0 : Nat).blt q, (q * d).blt Mc with
    | true, true => Mc
    | _, _ => forceNat (Mc + dpStepN q d Mp Mc t0) fun Mc' => dpIterN q d s Mc Mc' false

/-- Pure-`Nat` `dpRaw`. -/
def dpRawN (q r d a t : Nat) : Nat :=
  forceNat (natMin t a) fun t0 =>
    forceNat (match (1 : Nat).ble t0 with | true => (t0 - 1) * r | false => 0) fun Mp =>
      forceNat (t0 * r) fun Mc =>
        dpIterN q d (a - t0) Mp Mc ((1 : Nat).ble t0)

/-- Pure-`Nat` precomputed `[F(m-1), ..., F(0)]` list for `dpMonotone q r d a`. -/
def dpArrN (q r d a : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 =>
    match dpArrN q r d a m with
    | [] => forceNat (dpRawN q r d a m) fun v => [v]
    | h :: t => forceNat (natMax h (dpRawN q r d a m)) fun v => v :: h :: t

/-- Pure-`Nat` `billV2`. -/
def billN (q r loss N d : Nat) : Nat :=
  let h := natMax 1 (N + d - r)
  h + h * (d - (loss + 1)) + (N - q)

/-- Fast 4-element candidate degree list (`dc` first for low `e`, then `dm`). -/
def candDsFast (q r : Nat) : List Nat :=
  let dmax := natMin r ((q + 5) / 2)
  let dm := (q + 1) / 2
  let dc := (q + 2) / 4
  ([dc, dm, dm - 1, dm + 1]).filter (fun d => decide (2 ≤ d && d ≤ dmax && 2 * d - 5 ≤ q))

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
      forceNat (Fval - (billMax + r * t)) fun v =>
        forceNat (acc + v) fun acc' =>
          go (t - 1) rest acc' v
  go (k - 1) arr 0 0

/-- Pure-`Nat` `O(k)` interval check at `b = k` covering all `e ∈ [eLo, eHi]` and all `1 ≤ N ≤ r + e`. -/
def checkFastEBk (r k d eLo eHi : Nat) (arr : List Nat) : Bool :=
  let billMax := natMax (d * d - eLo * eLo) (d + r)
  let res := fastESumN r billMax k arr
  let M := 2 * eHi - (1 + res.2)
  (4 * r * (k * (r - 1 + 2 * eHi)) + M * M).blt (4 * r * res.1)

/-- Pure-`Nat` `O(k)` check for `b = 0` drops (`loss = A - 1`). -/
def checkFastEDrop (r k d A : Nat) (arr : List Nat) : Bool :=
  let billMax := natMax (d * d + d + A - A * A) (d + r)
  let res := fastESumN r billMax k arr
  let M := 2 * A - (1 + res.2)
  (4 * r * (k * (r - 1 + 2 * A)) + M * M).blt (4 * r * res.1)

/-- Pure-`Nat` `O(k)` split-`N` interval check (`N < r` at `b = k` + `N ≥ r` at `b = k - 1`, `k ≥ 3`). -/
def checkFastESplit (r k d eLo eHi : Nat) (arr0 arr1 : List Nat) : Bool :=
  if k < 3 then false
  else
    let billLo := natMax ((d - 1) * (d - eLo) + 1) (d + r - 1)
    let resA := fastESumN r billLo k arr0
    let xTermA := if 2 ≤ eHi then (eHi + 1) * (eHi - (2 + resA.2)) else 0
    if !((r * (k * (r - 1 + 2 * eHi)) + xTermA).blt (r * resA.1)) then false
    else
      let billHi := natMax (d * d - eLo * eLo) (d + eHi)
      let resB := fastESumN r billHi k arr1
      let MB := 2 * eHi - (1 + resB.2)
      (4 * r * (k * (r - 1 + 2 * eHi)) + MB * MB).blt (4 * r * resB.1)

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
        forceNat fv fun fv' =>
          let ok' := ok && (t == k - 1 || decide (fv' ≤ prevF + 2 * r))
          let nextCur := cur.map (fun pr => (pr.1, pr.2.tail))
          forceNat (sumF + fv') fun sumF' =>
            go (t - 1) step' nextCur fv' sumF' ok'
    go (k - 1) k bills 0 0 true

/-- Fast 2-degree (`dc`, `dm`) binary interval collector using precomputed `b = k` tables. -/
def collectHardEs2 (r k d1 d2 : Nat) (a10 a20 : List Nat) (ok1 ok2 : Bool) : Nat → Nat → Nat → List Nat
  | 0, eLo, eHi =>
    if eHi < eLo then []
    else if (ok1 && checkFastEBk r k d1 eLo eHi a10) || (ok2 && checkFastEBk r k d2 eLo eHi a20) then []
    else (List.range (eHi + 1 - eLo)).map (fun j => eLo + j)
  | fuel' + 1, eLo, eHi =>
    if eHi < eLo then []
    else if (ok1 && checkFastEBk r k d1 eLo eHi a10) || (ok2 && checkFastEBk r k d2 eLo eHi a20) then []
    else if eLo == eHi then [eLo]
    else
      let mid := (eLo + eHi) / 2
      collectHardEs2 r k d1 d2 a10 a20 ok1 ok2 fuel' eLo mid ++
        collectHardEs2 r k d1 d2 a10 a20 ok1 ok2 fuel' (mid + 1) eHi

/-- Precomputed-table binary interval collector (`b = k` and `b = k - 1` split). -/
def collectHardEsPre (r k : Nat) (tbl0 tbl1 : List (Nat × List Nat)) : Nat → Nat → Nat → List Nat
  | 0, eLo, eHi =>
    if eHi < eLo then []
    else if (tbl0.any fun p => checkFastEBk r k p.1 eLo eHi p.2) ||
            (3 ≤ k && (tbl0.zip tbl1).any fun pq => checkFastESplit r k pq.1.1 eLo eHi pq.1.2 pq.2.2) then []
    else (List.range (eHi + 1 - eLo)).map (fun j => eLo + j)
  | fuel' + 1, eLo, eHi =>
    if eHi < eLo then []
    else if (tbl0.any fun p => checkFastEBk r k p.1 eLo eHi p.2) ||
            (3 ≤ k && (tbl0.zip tbl1).any fun pq => checkFastESplit r k pq.1.1 eLo eHi pq.1.2 pq.2.2) then []
    else if eLo == eHi then [eLo]
    else
      let mid := (eLo + eHi) / 2
      collectHardEsPre r k tbl0 tbl1 fuel' eLo mid ++ collectHardEsPre r k tbl0 tbl1 fuel' (mid + 1) eHi

/-- Lazy check on a precomputed `b`-table: tries the top 4 single degrees before full `max_d`. -/
def checkTableLazy (q r k b e N loss : Nat) (fullB : List (Nat × List Nat)) : Bool :=
  (fullB.take 4).any (fun p => checkRampFastN q r k b e N loss [p]) ||
  checkRampFastN q r k b e N loss fullB

/-- On-demand lazy direct checker (used inside `checkDropZeroN` for rare `m'` drops). -/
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

/-- Direct `(q, r, k)` checker with precomputed forced tables and single-`e` screening. -/
def checkDirectK (q r k eMax allow : Nat) : Bool :=
  if k == 0 then
    (List.range (eMax + 1)).all fun e =>
      let loss := e + allow
      let ds := candDsFull q r
      checkRampFastN q r 0 0 e (r + e) loss (ds.map fun d => (d, []))
  else
    let dc := (q + 2) / 4
    let dm := (q + 1) / 2
    let dmax := natMin r ((q + 5) / 2)
    let okc := decide (2 ≤ dc && dc ≤ dmax && 2 * dc - 5 ≤ q)
    let okm := decide (2 ≤ dm && dm ≤ dmax && 2 * dm - 5 ≤ q)
    forceList (if okc then dpArrN q r dc (q - k) k else []) fun ac0 =>
      forceList (if okm then dpArrN q r dm (q - k) k else []) fun am0 =>
        if (collectHardEs2 r k dc dm ac0 am0 okc okm 3 0 eMax).isEmpty then true
        else
          let dsF := candDsFast q r
          forceTbl (dsF.map fun d => (d, dpArrN q r d (q - k) k)) fun tbl0 =>
            forceTbl (dsF.map fun d => (d, dpArrN q r d (q - (k - 1)) k)) fun tbl1 =>
              let hardEs := collectHardEsPre r k tbl0 tbl1 3 0 eMax
              if hardEs.isEmpty then true
              else
                let ds := candDsFull q r
                forceTbl (ds.map fun d => (d, dpArrN q r d (q - k) k)) fun full0 =>
                  forceTbl (if 1 < k then ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k) else []) fun full1 =>
                    let hardEs2 := hardEs.filter fun e =>
                      !((full0.any fun p => checkFastEBk r k p.1 e e p.2) ||
                        (3 ≤ k && (full0.zip full1).any fun pq => checkFastESplit r k pq.1.1 e e pq.1.2 pq.2.2))
                    if hardEs2.isEmpty then true
                    else
                      forceTbl (if 2 < k then ds.map fun d => (d, dpArrN q r d (q - (k - 2)) k) else []) fun full2 =>
                        hardEs2.all fun e =>
                          let loss := e + allow
                          let nLo := if k ≤ 1 then r + e else 1
                          (List.range (r + e + 1 - nLo)).all fun j =>
                            let N := nLo + j
                            (1 < k && checkTableLazy q r k (k - 1) e N loss full1) ||
                            (2 < k && checkTableLazy q r k (k - 2) e N loss full2) ||
                            checkTableLazy q r k k e N loss full0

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
      else checkDirectK q r k (r - 1 - allow) allow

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

/-- Pure-`Nat` zero-DP `b = 0` drop checker for `x = 0` excursion tuples. -/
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
        forceTbl (ds.map (fun d => (d, dpArrN q r d (q - b) k))) fun tblB =>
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
                      forceTbl (dsFast.map fun d => (d, dpArrN q r d (q - m') m')) fun tblDrop =>
                        let hardAs := survAs.filter fun A =>
                          !(tblDrop.any fun p => checkFastEDrop r m' p.1 A p.2)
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

/-- Excursion `(q, r, k)` checker (same precomputed fast path + `checkDropZeroN` fallback). -/
def checkExcursionK (q r k eMax allow : Nat) : Bool :=
  if k == 0 then
    (List.range (eMax + 1)).all fun e =>
      let loss := e + allow
      let ds := candDsFull q r
      checkRampFastN q r 0 0 e (r + e) loss (ds.map fun d => (d, [])) ||
      checkDropZeroN q r 0 e (r + e) loss
  else
    let dc := (q + 2) / 4
    let dm := (q + 1) / 2
    let dmax := natMin r ((q + 5) / 2)
    let okc := decide (2 ≤ dc && dc ≤ dmax && 2 * dc - 5 ≤ q)
    let okm := decide (2 ≤ dm && dm ≤ dmax && 2 * dm - 5 ≤ q)
    forceList (if okc then dpArrN q r dc (q - k) k else []) fun ac0 =>
      forceList (if okm then dpArrN q r dm (q - k) k else []) fun am0 =>
        if (collectHardEs2 r k dc dm ac0 am0 okc okm 3 0 eMax).isEmpty then true
        else
          let dsF := candDsFast q r
          forceTbl (dsF.map fun d => (d, dpArrN q r d (q - k) k)) fun tbl0 =>
            forceTbl (dsF.map fun d => (d, dpArrN q r d (q - (k - 1)) k)) fun tbl1 =>
              let hardEs := collectHardEsPre r k tbl0 tbl1 3 0 eMax
              if hardEs.isEmpty then true
              else
                let ds := candDsFull q r
                forceTbl (ds.map fun d => (d, dpArrN q r d (q - k) k)) fun full0 =>
                  forceTbl (if 1 < k then ds.map fun d => (d, dpArrN q r d (q - (k - 1)) k) else []) fun full1 =>
                    let hardEs2 := hardEs.filter fun e =>
                      !((full0.any fun p => checkFastEBk r k p.1 e e p.2) ||
                        (3 ≤ k && (full0.zip full1).any fun pq => checkFastESplit r k pq.1.1 e e pq.1.2 pq.2.2))
                    if hardEs2.isEmpty then true
                    else
                      forceTbl (if 2 < k then ds.map fun d => (d, dpArrN q r d (q - (k - 2)) k) else []) fun full2 =>
                        hardEs2.all fun e =>
                          let loss := e + allow
                          let nLo := if k ≤ 1 then r + e else 1
                          (List.range (r + e + 1 - nLo)).all fun j =>
                            let N := nLo + j
                            (1 < k && checkTableLazy q r k (k - 1) e N loss full1) ||
                            (2 < k && checkTableLazy q r k (k - 2) e N loss full2) ||
                            checkTableLazy q r k k e N loss full0 ||
                            checkDropZeroN q r k e N loss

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
      else checkExcursionK q r k (r - 1 - allow) allow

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

end LeanCH.Kernel.PairBoostV2Certs
