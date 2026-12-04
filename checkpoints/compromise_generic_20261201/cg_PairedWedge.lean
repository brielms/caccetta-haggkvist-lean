import checkpoints.compromise_generic_20261201.cg_PairedScore
import Mathlib.Tactic

namespace CH.CompromiseGeneric.Paired
open Tagged (Frame Triple)

-- At the first indegree ceiling, the permitted overlaps are 7 ≤ t ≤ d-7.
-- Moving in the first coordinate grows d alone. Moving in the second grows d and t.
def wedgeFrame (u v : ℕ) : Frame := ⟨14+u+v,15+u+v,12+u+v⟩
def wedgeOverlap (v : ℕ) := 7+v
def blend (u v : ℕ) (a b c : ℤ) := a+(u:ℤ)*(b-a)+(v:ℤ)*(c-a)

theorem wedge_parameters {d t : ℕ} (start : 7≤t) (stop : t+7≤d) :
    ∃ u v, wedgeFrame u v=⟨d,d+1,d-2⟩ ∧ wedgeOverlap v=t := by
  refine ⟨d-t-7,t-7,?_,?_⟩
  · unfold wedgeFrame; congr 1 <;> omega
  · unfold wedgeOverlap; omega

private theorem size_formula (u v i : ℕ) :
    sizes (wedgeFrame u v) (wedgeOverlap v) i =
      match i with | 0 => 7+v | 1 => 6+u | 2 => 7+u | 3 => 5+v | 4 => 8+v | _ => 7+u := by
  rcases i with _|_|_|_|_|i <;> simp [sizes,wedgeFrame,wedgeOverlap] <;> omega

private theorem wedge_bias (u v : ℕ) (t : Triple) (w : Row) :
    bias (wedgeFrame u v) (wedgeOverlap v) t w=blend u v
      (bias (wedgeFrame 0 0) (wedgeOverlap 0) t w)
      (bias (wedgeFrame 1 0) (wedgeOverlap 0) t w)
      (bias (wedgeFrame 0 1) (wedgeOverlap 1) t w) := by
  simp only [bias,sizeBias,size_formula]
  simp [offset,wedgeFrame,blend]
  ring

theorem wedge_term {V : Type*} (u v : ℕ) (w : Nat → Row) (c : V → Nat) (m : V → V → Nat) (a b e f : V) :
    term (wedgeFrame u v) (wedgeOverlap v) w c m a b e f=blend u v
      (term (wedgeFrame 0 0) (wedgeOverlap 0) w c m a b e f)
      (term (wedgeFrame 1 0) (wedgeOverlap 0) w c m a b e f)
      (term (wedgeFrame 0 1) (wedgeOverlap 1) w c m a b e f) := by
  have pop (i j : ℕ) : (wedgeFrame i j).pop-4=37+3*i+3*j := by
    simp [wedgeFrame,Tagged.Frame.pop]; omega
  simp only [term,pop]
  rw [wedge_bias u v]
  unfold blend; push_cast; ring

theorem wedge_score (u v : ℕ) (w : Nat → Row) (a b c d ab ac ad bc bd cd : ℕ) :
    score (wedgeFrame u v) (wedgeOverlap v) w a b c d ab ac ad bc bd cd=blend u v
      (score (wedgeFrame 0 0) (wedgeOverlap 0) w a b c d ab ac ad bc bd cd)
      (score (wedgeFrame 1 0) (wedgeOverlap 0) w a b c d ab ac ad bc bd cd)
      (score (wedgeFrame 0 1) (wedgeOverlap 1) w a b c d ab ac ad bc bd cd) := by
  simp only [score,Tagged.sum4,wedge_term u v,blend]
  ring

end CH.CompromiseGeneric.Paired

/-- info: 'CH.CompromiseGeneric.Paired.wedge_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Paired.wedge_score
