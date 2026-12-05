import checkpoints.laws_external_20261130.results.ext_floor_depth

namespace LeanCH.BR.ExtSpineFloor
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- The cumulative floor after a wide shell on a high-excess prefix.
This includes a first shell of width r followed entirely by shells wider
than q. The individual widths within the earlier prefix are unrestricted. -/
theorem wide_high_prefix_floor {D : CH.Digraph} {V : Finset ℕ} {u r q k p j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (k1 : 1 ≤ k) (deep : k + 2 ≤ q - q / 2)
    (core : (puncture D V u k).card = k * r+p) (paid : k ≤ p + 1)
    (top : (bfs D V u (k + 1)).card = r + j) (j1 : 1 ≤ j) :
    r ≤ (bfs D V u (k+2)).card+(p+j) := by
  by_contra! short
  have scaled := Nat.mul_le_mul_left k rq
  have test : ∀ c : ℕ, 1 ≤ c → c ≤ 3 → k+c ≤ p+j+1 →
      p+j+(k+c)+(r+j-q) ≤ c*q → False := by
    intro c c1 c3 size bill
    let d := k+c
    have d2 : 2 ≤ d := by dsimp [d]; omega
    have dr : d ≤ r := by dsimp [d]; omega
    have ch := ExtCapstoneDegree.capstone_degree (q := q) d2 (by omega : d ≤ q)
      (by dsimp [d]; omega)
    have lb := ExtWideSegment.failure_cost (k := k) (h := d+j) (d := d) (e := d-1)
      free hu deg (by omega) (by rw [top]; omega) (by omega)
      (by rw [top]; omega) (by rw [top]; omega) (by omega) (by omega)
      (by dsimp [d]; omega) ch
    rw [core,top,show d-(d-1+1)=0 by omega,Nat.mul_zero] at lb
    rw [show q*d=k*q+c*q by dsimp [d]; ring] at lb
    dsimp [d] at lb
    omega
  by_cases first : p+j=k
  · apply test 1 (by decide) (by decide) (by omega)
    omega
  by_cases second : p+j=k+1
  · apply test 2 (by decide) (by decide) (by omega)
    omega
  · apply test 3 (by decide) (by decide) (by omega)
    omega

#print axioms wide_high_prefix_floor
end LeanCH.BR.ExtSpineFloor
