import checkpoints.laws_external_20261130.results.ext_p1_bounded_mass
import checkpoints.laws_external_20261130.results.ext_marked_puncture

namespace LeanCH.BR.ExtP1Peak
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtP1BoundedMass

/-- At the first possible dip all preceding widths reached degree. Their
positive rises therefore sum to the signed excess at the preceding radius. -/
theorem no_dip_of_running_excess {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (peak : ∀ j, j < K → (puncture D V u j).card ≤ r * j + X)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) (clock : K - 2 + C+2*X ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro i1 ik
    let S := Icc 1 (i-1)
    let w := fun j => (bfs D V u j).card
    have paid (j : ℕ) (jm : j ∈ S) : (w j-r)+r = w j := by
      obtain ⟨j1,ji⟩ := mem_Icc.mp jm
      exact Nat.sub_add_cancel (ih j (by omega) j1 (by omega))
    have total : (∑ j ∈ S, (w j-r)) + r*(i-1) = (puncture D V u (i-1)).card := by
      have hsum := sum_congr rfl paid
      rw [sum_add_distrib] at hsum
      simpa [puncture_card,S,w,Nat.mul_comm] using hsum
    have prev := peak (i-1) (by omega)
    have mass : (∑ j ∈ Icc 1 (i-1), ((bfs D V u j).card-r)) ≤ X := by
      change (∑ j ∈ S, (w j-r)) ≤ X
      omega
    exact no_dip_of_source_mass free hu degree r3 root (by omega) mass tri fit slack long
      (by omega) i i1 le_rfl

/-- A deficient punctured ball certifies an earlier surplus strictly
larger than the budget. -/
theorem peak_at_failure {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) (clock : K - 2 + C+2*X ≤ q)
    (miss : (puncture D V u K).card < r * K) :
    ∃ j, j < K ∧ r*j+X < (puncture D V u j).card := by
  classical
  by_contra! small
  have floors := no_dip_of_running_excess free hu degree r3 root time small tri fit slack long clock
  have bound := sum_le_sum (s := Icc 1 K) (f := fun _ => r)
    (g := fun i => (bfs D V u i).card) (fun i im => floors i (mem_Icc.mp im).1 (mem_Icc.mp im).2)
  rw [←puncture_card] at bound
  simp [Nat.mul_comm] at bound
  omega

private theorem half_parameters {r q X K : ℕ} (hr : 32 ≤ r) (x2 : 2 ≤ X)
    (size : 4 * X ≤ r) (long : r + 2 * X ≤ q + 1) (half : K ≤ q - q / 2) :
    ∃ C, 2*r ≤ C*(C+1) ∧ C+X ≤ r ∧ r+X+1 ≤ q ∧ K-2+C+2*X ≤ q ∧ K+1 ≤ q := by
  let n := r/4
  have n8 : 8 ≤ n := by dsimp [n]; omega
  have cover : r ≤ 4*n+3 := by dsimp [n]; omega
  have lower := Nat.mul_le_mul_left (n+1) (show 8 ≤ n+2 by omega)
  refine ⟨n+1,?_,?_,?_,?_,?_⟩
  · have eq : n+1+1=n+2 := by omega
    rw [eq]
    omega
  all_goals dsimp [n] at *; omega

/-- A closed-form full half-depth region for every budget up to a quarter of
the degree. Individual widths and the positions of their rises are free. -/
theorem no_dip_half_quarter_budget {D : CH.Digraph} {V : Finset ℕ} {u q r K X : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hr : 32 ≤ r) (x2 : 2 ≤ X) (size : 4 * X ≤ r) (long : r + 2 * X ≤ q + 1)
    (half : K ≤ q - q / 2) (root : (bfs D V u 1).card = r)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card := by
  obtain ⟨C,tri,fit,slack,clock,time⟩ := half_parameters hr x2 size long half
  exact no_dip_of_source_mass free hu degree (by omega) root time mass tri fit slack long clock

theorem peak_at_failure_half {D : CH.Digraph} {V : Finset ℕ} {u q r K X : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hr : 32 ≤ r) (x2 : 2 ≤ X) (size : 4 * X ≤ r) (long : r + 2 * X ≤ q + 1)
    (half : K ≤ q - q / 2) (root : (bfs D V u 1).card = r)
    (miss : (puncture D V u K).card < r * K) :
    ∃ j, j < K ∧ r*j+X < (puncture D V u j).card := by
  obtain ⟨C,tri,fit,slack,clock,time⟩ := half_parameters hr x2 size long half
  exact peak_at_failure free hu degree (by omega) root time tri fit slack long clock miss

#print axioms no_dip_of_running_excess
#print axioms peak_at_failure
#print axioms no_dip_half_quarter_budget
#print axioms peak_at_failure_half
end LeanCH.BR.ExtP1Peak
