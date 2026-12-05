import checkpoints.laws_external_20261130.results.ext_inbox_excursion_price

namespace LeanCH.BR.ExtInboxGeometricTrace
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction
open ExtInboxExcursionTrace ExtInboxWindowLevel

/-- An actual drop also satisfies the order bound on the preceding transition.
The two width conditions express nonnegativity of the intervening BFS layers. -/
def Step (q r m p A b : ℕ) : Prop :=
  p ≤ r+A ∧ A ≤ r+b ∧
  (p ≤ A ∨ q*min (r-1) (p-A) < r*m+p) ∧ May q r m p A b

instance (q r m p A b : ℕ) : Decidable (Step q r m p A b) := by
  unfold Step
  infer_instance

theorem graph_step {D : CH.Digraph} {V : Finset ℕ} {u q r m p A b : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (m1 : 1 ≤ m) (half : 2 * m ≤ q) (time : m + 2 ≤ q)
    (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d)
    (low : ∀ v ∈ V, ∀ i, i < m + 2 → r * i ≤ (puncture D V v i).card)
    (prev : (puncture D V u m).card = r * m + p)
    (curr : (puncture D V u (m + 1)).card = r * (m + 1) + A)
    (nextCard : (puncture D V u (m + 2)).card = r * (m + 2) + b) :
    Step q r m p A b := by
  have allowed := may_step free hu deg r3 rq m1 half time ind low prev curr nextCard
  have e1 := @ExtFloorDepth.next_card D V u m
  have e2 := @ExtFloorDepth.next_card D V u (m+1)
  change (puncture D V u (m+2)).card =
    (puncture D V u (m+1)).card+(bfs D V u (m+2)).card at e2
  rw [prev,curr,Nat.mul_succ] at e1
  rw [curr,nextCard,show r*(m+2)=r*(m+1)+r by ring] at e2
  refine ⟨by omega,by omega,?_,allowed⟩
  by_cases rise : p ≤ A
  · exact Or.inl rise
  right
  by_contra! cheap
  let d := min (r-1) (p-A)
  have ix : m-1+1=m := by omega
  apply order_at (k := m-1) (m := d) free hu deg (by omega)
    (ind d (by dsimp [d]; omega) (by dsimp [d]; omega)) (by simpa only [ix] using prev)
    r3 (by simpa only [ix] using cheap)
  rw [show m-1+2=m+1 by omega]
  dsimp [d]
  omega

/-- There exists a signed history costing at most the supplied fuel that can
have exceeded T. At each backward step the preceding excess spends its own
value. All sums and choices are finite without an analyst-selected cap. -/
def Reach (q r T : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, _ => False
  | 1, A, b, _ => A=0 ∧ T < b
  | m+2, A, b, fuel =>
    (T < b ∧ A ≤ b) ∨ ∃ p : Fin (fuel+1), (m+1=1 → p.val=0) ∧
      Step q r (m+1) p.val A b ∧
      (T < A ∨ T < b ∨ Reach q r T (m+1) p.val A (fuel-p.val))

instance decidableReach (q r T j A b fuel : ℕ) : Decidable (Reach q r T j A b fuel) := by
  induction j generalizing A b fuel with
  | zero => unfold Reach; infer_instance
  | succ m ih =>
    cases m with
    | zero => unfold Reach; infer_instance
    | succ n =>
      letI (p z f : ℕ) : Decidable (Reach q r T (n+1) p z f) := ih p z f
      unfold Reach
      infer_instance

/-- A real peak supplies a feasible finite history for every fuel greater
than or equal to the sum of earlier excesses. -/
theorem reachable {q r T : ℕ} {X : ℕ → ℕ} (one : X 1 = 0) (j : ℕ) (j1 : 1 ≤ j)
    (loc : ∀ m, 1 ≤ m → m < j → Step q r m (X m) (X (m + 1)) (X (m + 2)))
    (peak : ∃ i, 1 ≤ i ∧ i ≤ j + 1 ∧ T < X i) (fuel : ℕ)
    (paid : ∑ i ∈ range j, X i ≤ fuel) : Reach q r T j (X j) (X (j+1)) fuel := by
  induction j generalizing fuel with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨i,lo,hi,high⟩ := peak
      have eq : i=2 := by
        by_contra! no
        have same : i=1 := by omega
        rw [same,one] at high
        omega
      subst i
      exact ⟨one,high⟩
    | succ n =>
      rw [sum_range_succ] at paid
      change Reach q r T (n+2) (X (n+2)) (X (n+3)) fuel
      right
      refine ⟨⟨X (n+1),by omega⟩,(fun eq => eq ▸ one),loc (n+1) (by omega) (by omega),?_⟩
      by_cases atA : T < X (n+2)
      · exact Or.inl atA
      by_cases atB : T < X (n+3)
      · exact Or.inr (Or.inl atB)
      right; right
      apply ih (by omega) (fun m hm hj => loc m hm (by omega)) _ (fuel-X (n+1)) (by omega)
      obtain ⟨i,lo,hi,high⟩ := peak
      refine ⟨i,lo,?_,high⟩
      by_contra! big
      have eq : i=n+3 := by omega
      exact atB (eq ▸ high)

#print axioms graph_step
#print axioms reachable
end LeanCH.BR.ExtInboxGeometricTrace
