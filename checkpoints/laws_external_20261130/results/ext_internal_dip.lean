import checkpoints.laws_external_20261130.results.ext_floor_depth

namespace LeanCH.BR.ExtInternalDip
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- Test every adjacent pair, including dips already covered by preceding
excess. The shortage e+1 under test is independent of the cumulative excess. -/
theorem internal_width_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (wq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (h1 : 1 ≤ h) (hw : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (e1 : 1 ≤ e) (ed : e < d) (dq : d ≤ q) (win : 2 * d - 5 ≤ q)
    (bill : (puncture D V u k).card + h + h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  by_contra! short
  have lb := ExtWideSegment.failure_cost free hu deg kq wq h1 hw fit e1 ed short
    (ExtCapstoneDegree.capstone_degree (by omega) dq win)
  omega

/-- Both listed radius-six survivor families with a two-unit fourth-layer
dip are impossible already at that fourth layer, including when earlier
excess exactly pays for that dip. -/
theorem fourth_paid_dip {D : CH.Digraph} {V : Finset ℕ} {u q r i j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (small : i + j ≤ 2)
    (one : (bfs D V u 1).card = r) (two : (bfs D V u 2).card = r + i)
    (three : (bfs D V u 3).card = r + j) : r ≤ (bfs D V u 4).card+1 := by
  have pc : (puncture D V u 2).card=r+(r+i) := by
    rw [ExtFloorDepth.next_card,two]
    have h : puncture D V u 1 = bfs D V u 1 := by simp [puncture]
    rw [h,one]
  apply internal_width_floor (k := 2) (d := 4) (h := 4+j) free hu deg
    (by omega) (by change (bfs D V u 3).card ≤ 2*q; omega)
    (by omega) (by change 4+j ≤ (bfs D V u 3).card; omega)
    (by change (bfs D V u 3).card+4 ≤ r+(4+j); omega)
    (by decide) (by decide) (by omega) (by omega)
  change (puncture D V u 2).card+(4+j)+(4+j)*2+((bfs D V u 3).card-q) ≤ q*4
  rw [pc,three]
  omega

#print axioms internal_width_floor
#print axioms fourth_paid_dip
end LeanCH.BR.ExtInternalDip
