import checkpoints.shen_extension.CoverageRules
import checkpoints.shen_extension.ShapeClimbMono
import checkpoints.shen_extension.CollarRule
import checkpoints.shen_extension.FlatRule
import checkpoints.shen_extension.TightRule2
import checkpoints.shen_extension.ThinRule
import checkpoints.shen_extension.IntegratedGraphRules
import checkpoints.above_diagonal.AboveDiagonalAll
import checkpoints.kernel_20261201.v2certs.Defs

namespace LeanCH.BR.CoverageMapPreview
open CoverageRules ProjectedQuotaTransfer

/-- Both degree-nine results in the README appear in the generated map. -/
example : rule 34 9 (CH.ceilDiv 34 9) ≠ 0 ∧ rule 35 9 (CH.ceilDiv 35 9) ≠ 0 := by decide

/-- The three climb bounds of rules 28, 29 and 32 of one cutoff, computed once per row by the fast evaluation
`ShapeClimbFast` and `ShapeClimbMono` (proved equal to `ShapeClimbMono.guardedBoundM` and
`ShapeClimbAt.guardedBoundAt`). The reach bound is computed once and serves rules 28 and 32.
Where an earlier rule (degree at most eight, cutoff below two, or the top strip and above)
already decides every cell of the row, or neither reach rule applies, it is not computed. -/
def rowBounds (r q : ℕ) : ℕ × ℕ × ℕ :=
  if r ≤ 8 ∨ q < 2 ∨ 2*r-6 ≤ q then (0, 0, 0)
  else
    let b3 := if r ≤ projectionFloor + 1 ∨ q + 8 ≤ 2*r then
      ShapeClimbMono.guardedBoundMF q r projectionFloor 7 else 0
    (if r ≤ projectionFloor + 1 then b3 else 0,
      ShapeClimbFast.guardedBoundAtF q r projectionFloor 2, if q + 8 ≤ 2*r then b3 else 0)

/-- The collar bound of one cutoff, computed once per row; only the row `r = q + 1` uses it. -/
def rowCollar (r q : ℕ) : ℕ := if r = q + 1 then CollarRule.collarBoundF q else 0

/-- The flat bound of one cutoff, computed once per row; only the row `r = q` uses it. -/
def rowFlat (r q : ℕ) : ℕ := if r = q then FlatRule.flatBoundF q else 0

/-- The tight bound of one cutoff, computed once per row; only the row `r = q + 2` uses it, and
only up to the cutoff 9 (`CoverageRules.tightCell`, an evaluation-cost cap). -/
def rowTight (r q : ℕ) : ℕ := if r = q + 2 ∧ q ≤ 9 then TightRule2.tightBound2F q else 0

/-- The thin bound of one cutoff, computed once per row. Outside `9 ≤ r`, `q < 2r - 6` rules
1–32 already decide every printed cell (`base_ne_zero`), and above `q = 12` the thin cell is off
(`CoverageRules.thinCell`, an evaluation-cost cap), so it is not computed there. -/
def rowThin (r q : ℕ) : ℕ :=
  if 9 ≤ r ∧ q + 6 < 2*r ∧ q ≤ 12 then ThinRule.thinBoundF q r else 0

/-- Rules 1–32 of a printed cell are those of the rule (the map has `q = ⌈n/r⌉`, so
`n ≤ q·r`). -/
theorem base_eq (n r q : ℕ) (hn : n ≤ q*r) :
    ruleWith (rowBounds r q).1 (rowBounds r q).2.1 (rowBounds r q).2.2 n r q = ruleBase n r q := by
  unfold rowBounds ruleBase
  split
  next h =>
    by_cases r8 : r ≤ 8
    · simp [ruleWith, r8]
    by_cases q2 : q < 2
    · simp [ruleWith, ShapeClimbAt3.WindowGWith, ShapeClimbAt.WindowGWith, show ¬2 ≤ q by omega]
    have pos : 0 < q*r := Nat.mul_pos (by omega) (by omega)
    have top : (2*r-6 < q ∨ (q = 2*r-6 ∧ (11 < r ∨ n < q*r))) ∨
        (9 ≤ r ∧ q = 2*r-6 ∧ 0 < n ∧ n ≤ q*r) := by
      generalize q*r = m at *
      omega
    rcases top with t | t
    · simp [ruleWith, t]
    · simp only [ruleWith, ite_eq_left t]
  next =>
    have e1 : (if r ≤ projectionFloor + 1 then
        (if r ≤ projectionFloor + 1 ∨ q + 8 ≤ 2*r then
          ShapeClimbMono.guardedBoundMF q r projectionFloor 7 else 0) else 0) =
        ShapeClimbMono.guardedBoundM q r projectionFloor 1 := by
      simp only [ShapeClimbMono.guardedBoundMF_eq, ShapeClimbMono.guardedBoundM]
      split_ifs <;> first | rfl | omega
    have e2 : (if q + 8 ≤ 2*r then
        (if r ≤ projectionFloor + 1 ∨ q + 8 ≤ 2*r then
          ShapeClimbMono.guardedBoundMF q r projectionFloor 7 else 0) else 0) =
        reachBound32 q r := by
      simp only [reachBound32, ShapeClimbMono.guardedBoundMF_eq]
      split_ifs <;> first | rfl | omega
    simp only [e1, e2, ShapeClimbFast.guardedBoundAtF_eq]

private theorem ite_ne {c : Prop} [Decidable c] {k a : ℕ} (hk : k ≠ 0) (h : a ≠ 0) :
    (if c then k else a) ≠ 0 := by
  split
  · exact hk
  · exact h

/-- Outside `9 ≤ r`, `q < 2r - 6`, rules 1–32 decide every printed cell. -/
theorem base_ne_zero (n r q : ℕ) (hn : n ≤ q*r) (h : ¬(9 ≤ r ∧ q + 6 < 2*r)) :
    ruleBase n r q ≠ 0 := by
  unfold ruleBase ruleWith
  by_cases r8 : r ≤ 8
  · rw [ite_eq_left r8]
    decide
  have pos : 0 < q*r := Nat.mul_pos (by omega) (by omega)
  have top : (2*r-6 < q ∨ (q = 2*r-6 ∧ (11 < r ∨ n < q*r))) ∨
      (9 ≤ r ∧ q = 2*r-6 ∧ 0 < n ∧ n ≤ q*r) := by
    generalize q*r = m at *
    omega
  refine ite_ne (by decide) (ite_ne (by decide) (ite_ne (by decide) ?_))
  rcases top with t | t
  · rw [ite_eq_left t]
    decide
  · refine ite_ne (by decide) (ite_ne (by decide) ?_)
    rw [ite_eq_left t]
    decide

/-- Each printed cell is the rule itself. -/
theorem cell_eq (n r q : ℕ) (hn : n ≤ q*r) :
    cellWith (rowBounds r q).1 (rowBounds r q).2.1 (rowBounds r q).2.2 (rowCollar r q)
      (rowFlat r q) (rowTight r q) (rowThin r q) n r q = rule n r q := by
  unfold cellWith cellsWith rule
  rw [base_eq n r q hn]
  have collar : collarCell (rowCollar r q) n r q = collarCell (CollarRule.collarBound q) n r q := by
    unfold rowCollar collarCell
    by_cases row : r = q + 1
    · simp only [row, ↓reduceIte, CollarRule.collarBoundF_eq]
    · simp only [row, false_and, ↓reduceIte]
  have flat : flatCell (rowFlat r q) n r q = flatCell (FlatRule.flatBound q) n r q := by
    unfold rowFlat flatCell
    by_cases row : r = q
    · simp only [row, ↓reduceIte, FlatRule.flatBoundF_eq]
    · simp only [row, false_and, ↓reduceIte]
  have tight : tightCell (rowTight r q) n r q = tightCell (TightRule2.tightBound2 q) n r q := by
    unfold rowTight tightCell
    rw [TightRule2.tightBound2F_eq]
    split_ifs <;> first | rfl | omega
  rw [collar, flat, tight]
  by_cases w : 9 ≤ r ∧ q + 6 < 2*r
  · have thin : thinCell (rowThin r q) n r q = thinCell (ThinRule.thinBound q r) n r q := by
      unfold rowThin thinCell
      rw [ThinRule.thinBoundF_eq]
      split_ifs <;> first | rfl | omega
    rw [thin]
  · exact firstNZ_cons_of_ne (base_ne_zero n r q hn w) _ _

/-- Rule 43 credits PairBoost V2. Rule 44 covers its former exceptions via the full diagonal theorem. -/
def aboveDiagonalCell (n r q : ℕ) : Nat :=
  if r ≤ q ∧ 0 < n ∧ n ≤ q * r then
    if LeanCH.Kernel.PairBoostV2Certs.isOpen37 q r then 44 else 43
  else 0

/-- The finite density certificates apply at their certified cutoff and every larger cutoff. -/
def finiteDensityCell (n r q : ℕ) : ℕ :=
  if 0 < n then
    if 3 ≤ q ∧ 0 < r ∧ 17*(n-1) ≤ 50*r then 45
    else if 4 ≤ q ∧ 21*n ≤ 80*r then 46
    else if 5 ≤ q ∧ 43*n ≤ 200*r then 47
    else if 6 ≤ q ∧ 9*n ≤ 50*r then 48
    else if 7 ≤ q ∧ 161*n ≤ 1000*r then 49
    else if 8 ≤ q ∧ 29*n ≤ 200*r then 50
    else 0
  else 0

theorem finiteDensityCell_zero_on_bad (p : CHRuleCatalog.Input) (bad : CHRuleCatalog.Bad p) :
    finiteDensityCell p.n p.s (CHRuleCatalog.cutoff p) = 0 := by
  have three : ¬(3 ≤ CHRuleCatalog.cutoff p ∧ 0 < p.s ∧ 17*(p.n-1) ≤ 50*p.s) :=
    fun h => (IntegratedGraphRules.bad_triangle_predecessor bad).not_ge h.2.2
  have four : ¬(4 ≤ CHRuleCatalog.cutoff p ∧ 21*p.n ≤ 80*p.s) :=
    fun h => (CatalogSync.bad_density_four bad h.1).not_ge h.2
  have five : ¬(5 ≤ CHRuleCatalog.cutoff p ∧ 43*p.n ≤ 200*p.s) :=
    fun h => (CatalogSync.bad_density_five bad h.1).not_ge h.2
  have six : ¬(6 ≤ CHRuleCatalog.cutoff p ∧ 9*p.n ≤ 50*p.s) :=
    fun h => (CatalogSync.bad_density_six bad h.1).not_ge h.2
  have seven : ¬(7 ≤ CHRuleCatalog.cutoff p ∧ 161*p.n ≤ 1000*p.s) :=
    fun h => (IntegratedGraphRules.bad_density_seven bad h.1).not_ge h.2
  have eight : ¬(8 ≤ CHRuleCatalog.cutoff p ∧ 29*p.n ≤ 200*p.s) :=
    fun h => (IntegratedGraphRules.bad_density_eight bad h.1).not_ge h.2
  simp only [finiteDensityCell, ite_eq_left bad.order, ite_eq_right three, ite_eq_right four,
    ite_eq_right five, ite_eq_right six, ite_eq_right seven, ite_eq_right eight]

/-- Keep the earlier coverage and above-diagonal attributions before testing finite density. -/
def finishCell (previous n r q : ℕ) : ℕ :=
  if previous ≠ 0 then previous
  else
    let diagonal := aboveDiagonalCell n r q
    if diagonal ≠ 0 then diagonal else finiteDensityCell n r q

def mapRule (n r q : ℕ) : ℕ := finishCell (rule n r q) n r q

theorem mapRule_zero_on_bad (p : CHRuleCatalog.Input) (bad : CHRuleCatalog.Bad p) :
    mapRule p.n p.s (CHRuleCatalog.cutoff p) = 0 := by
  have below : ¬ p.s ≤ CHRuleCatalog.cutoff p := fun diag =>
    bad.missing (LeanCH.Results.ch_of_deg_le_ceilDiv p.D bad.order bad.degree_pos diag bad.loopless bad.degree)
  simp [mapRule, finishCell, zero_on_bad p bad, aboveDiagonalCell, below, finiteDensityCell_zero_on_bad p bad]

#print axioms zero_on_bad
/-- info: 'LeanCH.BR.CoverageMapPreview.mapRule_zero_on_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mapRule_zero_on_bad
#print axioms cell_eq
#eval do
  for r in [1:13] do
    let bounds := (List.range (CH.ceilDiv 275 r + 1)).map (fun q =>
      (rowBounds r q, rowCollar r q, rowFlat r q, rowTight r q, rowThin r q))
    let cells := (List.range 275).map fun i =>
      let q := CH.ceilDiv (i+1) r
      let ((b3, b, b3'), bc, bf, bt, bh) := bounds.getD q ((0, 0, 0), 0, 0, 0, 0)
      let id0 := cellWith b3 b b3' bc bf bt bh (i+1) r q
      let id := finishCell id0 (i+1) r q
      Char.ofNat (if id < 10 then 48 + id else if id < 36 then 55 + id else 61 + id)
    IO.println s!"ROW {r} {String.ofList cells}"
end LeanCH.BR.CoverageMapPreview
