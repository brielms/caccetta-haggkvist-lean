import checkpoints.laws_external_20261130.results.ext_inbox_degree_assembly

namespace LeanCH.BR.ExtInboxPairedInduction
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction ExtDeepFloor
open ExtOddAllowance (allowance)

/-- S at successor depth n. Its endpoint equality records a nonnegative
    signed excess, even at the last odd radius. -/
def BoundedAt (D : CH.Digraph) (V : Finset ℕ) (q r c n : ℕ) : Prop :=
  ∀ i, n=i+1 → ∀ u ∈ V, ∀ e ≤ c, (puncture D V u i).card=r*i+e →
    min r (q-e) ≤ (bfs D V u n).card

def PriorFloor (D : CH.Digraph) (V : Finset ℕ) (r n : ℕ) : Prop :=
  ∀ v ∈ V, ∀ j, j<n → r*j ≤ (puncture D V v j).card

def PriorBounded (D : CH.Digraph) (V : Finset ℕ) (q r c n : ℕ) : Prop :=
  ∀ j, j<n → BoundedAt D V q r c j

/-- The two successor tests use different loss parameters. At bounded excess
    the sharper target itself pays the ordinary cumulative floor. -/
def BoundedCheck (q r c k : ℕ) : Prop :=
  ∀ {D : CH.Digraph} {V : Finset ℕ} {u e : ℕ}, QFree D V q → u ∈ V →
    (∀ v ∈ V, (outN D V v).card=r) → PriorFloor D V r (k+2) →
    PriorBounded D V q r c (k+2) → (puncture D V u (k+1)).card=r*(k+1)+e →
    e ≤ c → r ≤ (bfs D V u (k+2)).card+(e-(q-r))

def LargeCheck (q r c k : ℕ) : Prop :=
  ∀ {D : CH.Digraph} {V : Finset ℕ} {u e : ℕ}, QFree D V q → u ∈ V →
    (∀ v ∈ V, (outN D V v).card=r) → PriorFloor D V r (k+2) →
    PriorBounded D V q r c (k+2) → (puncture D V u (k+1)).card=r*(k+1)+e →
    c<e → r ≤ (bfs D V u (k+2)).card+(e+allowance q (k+2))

theorem bounded_iff {q r e w : ℕ} (rq : r ≤ q) :
    min r (q-e) ≤ w ↔ r ≤ w+(e-(q-r)) := by omega

/-- Every earlier depth supplies both facts for every root. Shallow depths
    still need S. Only the F obligation there follows from floor_through_K. -/
theorem paired_floors {q r c : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q)
    (bounded : ∀ k, k + 2 ≤ q - q/2 → BoundedCheck q r c k)
    (large : ∀ k, K q r < k + 2 → k + 2 ≤ q - q/2 → LargeCheck q r c k)
    {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = r) :
    ∀ n, n ≤ q-q/2 → (∀ u ∈ V, r*n ≤ (puncture D V u n).card+allowance q n) ∧
      BoundedAt D V q r c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro half
    by_cases base : n ≤ 1
    · constructor
      · intro u hu
        have f := first_floor (by omega) free reg hu base
        rw [← puncture_card] at f
        omega
      · intro i ni u hu e _ _
        have one : n=1 := by omega
        have w : (bfs D V u 1).card=r := by
          rw [bfs_pos one_ne_zero]
          exact ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
        rw [one,w]
        exact min_le_left _ _
    let k := n-2
    have nk : n=k+2 := by dsimp [k]; omega
    have low : PriorFloor D V r (k+2) := by
      intro v hv j lt
      have f := (ih j (by omega) (by omega)).1 v hv
      have al : allowance q j=0 := ite_eq_right (by omega)
      simpa only [al,Nat.add_zero] using f
    have past : PriorBounded D V q r c (k+2) := fun j lt => (ih j (by omega) (by omega)).2
    constructor
    · intro u hu
      by_cases shallow : n ≤ K q r
      · have f := floor_through_K (by omega) (by omega) rq free reg hu shallow
        rw [← puncture_card] at f
        omega
      obtain ⟨e,prev⟩ := Nat.exists_eq_add_of_le (low u hu (k+1) (by omega))
      have width : r ≤ (bfs D V u (k+2)).card+(e+allowance q (k+2)) := by
        by_cases ec : e ≤ c
        · have tighter := bounded k (by omega) free hu reg low past prev ec
          omega
        exact large k (by omega) (by omega) free hu reg low past prev (by omega)
      have next := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k+1)
      change (puncture D V u (k+2)).card=(puncture D V u (k+1)).card+(bfs D V u (k+2)).card at next
      rw [nk,Nat.mul_succ,next,prev]
      omega
    · intro i ni u hu e ec prev
      have ie : i=k+1 := by omega
      rw [ie] at prev
      rw [nk,bounded_iff rq]
      exact bounded k (by omega) free hu reg low past prev ec

theorem ch_of_paired {q r c : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q)
    (bounded : ∀ k, k + 2 ≤ q - q/2 → BoundedCheck q r c k)
    (large : ∀ k, K q r < k + 2 → k + 2 ≤ q - q/2 → LargeCheck q r c k) :
    CHdegAt q r := by
  apply ExtInboxDegreeAssembly.ch_of_ball_floors
  intro D V free reg n half
  exact (paired_floors r2 rq bounded large free reg n half).1

/-- The bounded check forces the graph's earlier width constraints in a
    finite excess history, with the regularization restricted to the host. -/
theorem prior_width {D : CH.Digraph} {V : Finset ℕ} {q r c n u i x y : ℕ}
    (rq : r ≤ q) (old : PriorBounded D V q r c n) (time : i + 1 < n)
    (hu : u ∈ V) (xc : x ≤ c) (atI : (puncture D V u i).card = r * i+x)
    (atNext : (puncture D V u (i + 1)).card = r * (i + 1) + y) :
    x ≤ y+(x-(q-r)) := by
  have b := (bounded_iff rq).1 (old (i+1) time i rfl u hu x xc atI)
  have rel := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := i)
  rw [atNext,atI,Nat.mul_succ] at rel
  omega

#print axioms paired_floors
#print axioms ch_of_paired
#print axioms prior_width
end LeanCH.BR.ExtInboxPairedInduction
