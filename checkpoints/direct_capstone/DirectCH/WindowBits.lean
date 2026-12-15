import checkpoints.direct_capstone.DirectCH.DonorExit

/-! # An integer price rule on ten consecutive bits -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Window

/-- One signed coefficient. Three consecutive coefficients give a
nonnegative vertex price. The table is independent of the graph order. -/
def tick (a b c d e f g h i j : Bool) : ℤ :=
  if f then
    if g then
      if h then
        if i then
          if j then
            0
          else
            if e then
              if d then
                0
              else
                if c then 1215 else if b then if a then 2430 else 3240 else 4860
            else
              if d then -1215 else if c then if b then 0 else -162 else -310
        else
          if d then
            if e then if j then 58320 else 62640 else 2430
          else
            if j then
              2430
            else
              if c then
                2430
              else
                if b then if a then 2430 else if e then 2916 else 3360 else 3360
      else
        if c then
          if e then
            if d then
              if j then if i then -15795 else -16605 else if i then -15066 else -15876
            else
              -1215
          else
            -1215
        else
          if j then -1215 else -486
    else
      if e then
        if b then
          if d then
            if c then
              if i then
                if h then -23085 else if j then -24300 else -25155
              else
                if h then -23814 else -25029
            else
              -1215
          else
            -1215
        else
          if i then -1215 else -1944
      else
        if i then
          if j then
            -1215
          else
            if h then if d then -1215 else if c then -1215 else -486 else -1215
        else
          if h then
            -1215
          else
            if d then
              if c then -1944 else -1215
            else
              if c then if b then -1500 else -1534 else if b then -1215 else -1458
  else
    if e then
      if g then
        if i then
          if d then
            if a then
              if c then if b then if h then 68040 else 70227 else 2430 else 2430
            else
              if h then 2430 else 4617
          else
            2430
        else
          if h then
            if d then
              if c then if b then if a then 71685 else 6075 else 6075 else 6075
            else
              if c then 2430 else if b then 2430 else 3888
          else
            if d then
              if j then
                if a then if c then if b then 70227 else 2430 else 2430 else 4617
              else
                if a then if c then if b then 70956 else 3159 else 3159 else 5346
            else
              2430
      else
        if d then
          if a then
            if c then if b then 71685 else 2430 else 2430
          else
            if h then 2430 else if c then if b then 2430 else 4617 else 4617
        else
          if h then
            if j then if i then 2025 else 2430 else 2430
          else
            if c then
              if b then 2430 else 1215
            else
              if b then if a then 1690 else 1792 else if a then 1215 else 1944
    else
      if d then
        if g then
          if i then
            if h then
              if j then if c then 1215 else 1620 else if c then -1215 else -810
            else
              2430
          else
            2430
        else
          if a then
            if b then 972 else if c then -1215 else 380
          else
            if c then -1215 else 0
      else
        if c then
          2430
        else
          if b then if a then 2430 else 4860 else if a then 9720 else 24300

def check (f g h : Bool) (A B C D E F : ℤ) : Bool :=
  decide (0 ≤ B + C + D ∧
    (h = false → 0 < (A + B + C) + (B + C + D) + (C + D + E)) ∧
    3 * (if f then A + B + C else 0) ≤
      2 * B + 2 * C - D + 3 * (if g && h then D + E + F else 0))

set_option maxHeartbeats 12000000 in
/-- The six overlapping windows see just fifteen bits between them.
This checks every pattern, even ones not arising in a particular graph. -/
theorem table : ∀ a b c d e f g h i j k l m n o : Bool,
    check f g h (tick a b c d e f g h i j) (tick b c d e f g h i j k)
      (tick c d e f g h i j k l) (tick d e f g h i j k l m)
      (tick e f g h i j k l m n) (tick f g h i j k l m n o) = true := by
  decide +kernel

end Window

end
end LeanCH.DirectCapstone.SquareLift
