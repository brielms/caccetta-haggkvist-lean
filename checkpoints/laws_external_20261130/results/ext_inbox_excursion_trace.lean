import checkpoints.laws_external_20261130.results.ext_inbox_window_level

namespace LeanCH.BR.ExtInboxExcursionTrace
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction
open ExtInboxPairCredit ExtInboxWindowLevel

/-- Local constraints when a signed excess A drops to b. The previous excess
p fixes the width supplying the drop. A rise needs no local certificate. -/
def May (q r m p A b : ℕ) : Prop := A ≤ b ∨
  (q*min (r-1) (A-b) < r*(m+1)+A ∧
    let N := r+A-p
    N = 0 ∨ 2*q < N ∨ (A = b+1 ∧ q < N) ∨
      ∀ d : Fin (r+1), 2 ≤ d.val → d.val ≤ m+2 → 2*d.val-5 ≤ q →
        demand q r m (A-b-1) N d.val p ≤ budget r m A p N)

/-- A real earlier drop has to pass both the smaller-degree order bound
and every allowed pair inequality, independently of the final endpoint. -/
theorem may_step {D : CH.Digraph} {V : Finset ℕ} {u q r m p A b : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (m1 : 1 ≤ m) (half : 2 * m ≤ q) (time : m + 2 ≤ q)
    (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d)
    (low : ∀ v ∈ V, ∀ i, i < m + 2 → r * i ≤ (puncture D V v i).card)
    (prev : (puncture D V u m).card = r * m + p)
    (curr : (puncture D V u (m + 1)).card = r * (m + 1) + A)
    (endSize : (puncture D V u (m + 2)).card = r * (m + 2) + b) :
    May q r m p A b := by
  classical
  by_cases rise : A ≤ b
  · exact Or.inl rise
  right
  have eq1 := @ExtFloorDepth.next_card D V u m
  have eq2 := @ExtFloorDepth.next_card D V u (m+1)
  rw [prev,curr,Nat.mul_succ] at eq1
  change (puncture D V u (m+2)).card = (puncture D V u (m+1)).card+(bfs D V u (m+2)).card at eq2
  rw [curr,endSize,show r*(m+2) = r*(m+1)+r by ring] at eq2
  let N := r+A-p
  have width : (bfs D V u (m+1)).card = N := by dsimp [N]; omega
  have shy : (bfs D V u (m+2)).card+(A-b-1) < r := by omega
  constructor
  · by_contra! cheap
    let deg' := min (r-1) (A-b)
    exact order_at free hu deg time (ind deg' (by dsimp [deg']; omega) (by dsimp [deg']; omega))
      curr r3 cheap (by dsimp [deg']; omega)
  change N = 0 ∨ 2*q < N ∨ (A = b+1 ∧ q < N) ∨ _
  by_cases zero : N = 0
  · exact Or.inl zero
  by_cases large : 2*q < N
  · exact Or.inr (Or.inl large)
  by_cases badSize : A = b+1 ∧ q < N
  · exact Or.inr (Or.inr (Or.inl badSize))
  refine Or.inr (Or.inr (Or.inr ?_))
  intro d d2 dk win
  have dr : d.val ≤ r := by have := d.isLt; omega
  have h := peak_cost free hu deg half time width (by omega) (by omega) (by omega)
    d2 dr (dr.trans rq) win dk shy low prev curr 0 (by omega)
  simpa [puncture] using h

/-- The potential depends on the last two excesses. Its value is a lower
bound for the total previously spent excess whenever the path has exceeded T.
The price table can be computed independently and checked transition by transition. -/
structure PriceTable (q r T cap : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : Prop where
  first : ∀ b ≤ cap, T < b → F 1 0 b = 0
  step : ∀ m, 1 ≤ m → ∀ p ≤ cap, ∀ A ≤ cap, ∀ b ≤ cap,
    May q r m p A b → (m = 1 → p = 0) →
    F (m+1) A b ≤ p+(if T < A ∨ T < b then 0 else F m p A)

theorem table_sound {q r T cap : ℕ} {F : ℕ → ℕ → ℕ → ℕ} (table : PriceTable q r T cap F)
    {X : ℕ → ℕ} (one : X 1 = 0) (j : ℕ) (j1 : 1 ≤ j)
    (small : ∀ i, i ≤ j + 1 → X i ≤ cap)
    (local_ok : ∀ m, 1 ≤ m → m < j → May q r m (X m) (X (m + 1)) (X (m + 2)))
    (peak : ∃ i, 1 ≤ i ∧ i ≤ j + 1 ∧ T < X i) :
    F j (X j) (X (j+1)) ≤ ∑ i ∈ range j, X i := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases base : m = 0
    · subst m
      obtain ⟨i,lo,hi,high⟩ := peak
      have dec : i = 2 := by
        by_contra h
        have eq : i = 1 := by omega
        rw [eq,one] at high
        omega
      subst i
      rw [one,table.first _ (small 2 (by omega)) high]
      omega
    have positive : 1 ≤ m := by omega
    have bill := table.step m positive (X m) (small _ (by omega))
      (X (m+1)) (small _ (by omega)) (X (m+2)) (small _ (by omega))
      (local_ok m positive (by omega)) (fun eq => eq ▸ one)
    rw [sum_range_succ]
    change F (m+1) (X (m+1)) (X (m+2)) ≤ (∑ i ∈ range m,X i)+X m
    split at bill
    · omega
    next h =>
      obtain ⟨i,lo,hi,high⟩ := peak
      have bound : i ≤ m+1 := by
        by_contra! late
        have eq : i = m+2 := by omega
        exact h (Or.inr (eq ▸ high))
      have prior := ih positive (fun i im => small i (by omega))
        (fun t tm tj => local_ok t tm (by omega)) ⟨i,lo,bound,high⟩
      omega

#print axioms may_step
#print axioms table_sound
end LeanCH.BR.ExtInboxExcursionTrace
