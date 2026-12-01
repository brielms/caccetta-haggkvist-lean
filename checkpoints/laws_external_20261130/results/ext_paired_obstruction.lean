import checkpoints.laws_external_20261130.results.ext_paired_cumulative
import checkpoints.shen_extension.MinimumOrderProfile
import LeanCH.BR.BRTwoBalls

namespace LeanCH.BR.ExtPairedObstruction
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- Total amount by which individual shell widths exceed the degree.
Narrow shells do not offset wide shells in this count. -/
noncomputable def positiveVolume (D : CH.Digraph) (V : Finset ℕ) (u r t : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 t, ((bfs D V u i).card-r)

/-- Extra volume that a deficient ball forces before its last layer. -/
def requiredVolume (r k : ℕ) : ℕ :=
  (r/4+1)/2 - 2*(k-r/4) + 1

theorem volume_of_deficient_ball {D : CH.Digraph} {V : Finset ℕ} {u q r k j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (large : 8 ≤ r) (rq : r ≤ q) (depth : k ≤ r/4 + ((r/4+1)/2)/2)
    (near : j ≤ k+2) (deficient : (ball D V u j).card ≤ j*r) :
    requiredVolume r k ≤ positiveVolume D V u r (k+1) := by
  let n := r/4
  let x := (n+1)/2-2*(k-n)
  by_contra! low
  have bound : (∑ i ∈ Icc 1 (k+1), ((bfs D V u i).card-r)) ≤ x := by
    change positiveVolume D V u r (k+1) ≤ x
    dsimp [requiredVolume,x,n] at *
    omega
  have room : k ≤ n+((n+1)/2-x)/2 := by dsimp [n,x]; omega
  have floor := ExtPairedCumulative.cumulative_floor free hu degree (by dsimp [n]; omega)
    (rfl : n=r/4) rq room bound j near
  rw [ball_card_bfs hu,← puncture_card] at deficient
  omega

/-- On the capstone's actual minimum source, either a floor-attaining
root has the required excess or a root attaining the complementary floor
witnesses the corresponding bound on the total order. -/
theorem on_source {q r : ℕ} (X : ShenMinimumOrder.Source q r) (large : 8 ≤ r) (rq : r ≤ q)
    (k : ℕ) (depth : k ≤ r/4 + ((r/4+1)/2)/2) :
    (∃ u ∈ X.V, (ball X.D X.V u (k+2)).card = X.floor (k+2) ∧
      (ball X.D X.V u (k+2)).card ≤ (k+2)*r ∧ requiredVolume r k ≤ positiveVolume X.D X.V u r (k+1)) ∨
    ((k+2)*r+1 ≤ X.floor (k+2) ∧ ∃ v ∈ X.V, (ball X.D X.V v (q-(k+2))).card=X.floor (q-(k+2)) ∧
      (k+2)*r+(ball X.D X.V v (q-(k+2))).card ≤ X.V.card) := by
  classical
  by_cases cut : X.floor (k+2) ≤ (k+2)*r
  · obtain ⟨u,hu,eq⟩ := X.attains (k+2)
    have short := eq.le.trans cut
    exact Or.inl ⟨u,hu,eq,short,volume_of_deficient_ball X.free hu X.degree large rq depth le_rfl short⟩
  · have high : (k+2)*r+1 ≤ X.floor (k+2) := by omega
    have split := card_ge_of_two_balls X.free (by omega : k+2+(q-(k+2))≤q)
      (fun v hv => high.trans (X.floor_le (k+2) hv))
      (fun _ hv => X.floor_le (q-(k+2)) hv) X.nonempty
    obtain ⟨v,hv,eq⟩ := X.attains (q-(k+2))
    exact Or.inr ⟨high,v,hv,eq,by omega⟩

#print axioms volume_of_deficient_ball
#print axioms on_source
end LeanCH.BR.ExtPairedObstruction
