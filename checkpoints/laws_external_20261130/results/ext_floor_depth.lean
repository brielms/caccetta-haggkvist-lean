import checkpoints.laws_external_20261130.results.ext_wide_segment

import checkpoints.laws_external_20261130.results.ext_capstone_degree

namespace LeanCH.BR.ExtFloorDepth
open Finset BRq2 BRq3 ExtMarkedPuncture ExtRetainedSegment ExtDepthRegion ExtWideSegment
open ExtTightDipAndWindow (bfs)

theorem next_card {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} :
    (puncture D V u (k+1)).card = (puncture D V u k).card + (bfs D V u (k+1)).card := by
  rw [puncture_card,puncture_card,sum_Icc_succ_top (by omega)]

/-- At a first failure, the two earlier excesses are nonnegative. A wide top
costs at most its excess over q, which the square of its current excess absorbs. -/
theorem floor_step {D : CH.Digraph} {V : Finset ℕ} {u q r k d p e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (k1 : 1 ≤ k) (kq : k + 2 ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q)
    (window : 2 * d - 5 ≤ q) (sq : 2 * r - 1 ≤ d * d) (reach : k * r + d*d ≤ q * d)
    (core : (puncture D V u k).card = k * r+p) (width : (bfs D V u (k + 1)).card + p = r+e) :
    r ≤ (bfs D V u (k+2)).card+e := by
  by_contra! short
  have er : e<r := by omega
  have ch := ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) window
  have big := Nat.mul_pos (by omega : 0<k) (by omega : 0<r)
  have next := next_card (D := D) (V := V) (u := u) (k := k)
  have nextSize : (puncture D V u (k+1)).card=(k+1)*r+e := by
    rw [Nat.add_mul,one_mul]; omega
  by_cases high : d ≤ e+1
  · have ne : (puncture D V u (k+1)).Nonempty := card_pos.mp (by omega)
    have low := prefix_order (k := k+1) free hu deg (by omega)
      (show (bfs D V u (k+2)).card+d ≤ r by omega) ne ch
    rw [nextSize,Nat.add_mul,one_mul] at low
    omega
  by_cases nq : (bfs D V u (k+1)).card ≤ q
  · have cut : if p<d+e then k*r+d*d ≤ q*d+e*e+p*(d-(e+1)) else k*r+p ≤ q*d := by
      split <;> omega
    obtain ⟨_,_,_,hw⟩ := surplus_payment_of_order free hu deg k1 kq d2 dr (by omega) ch nq core width cut
    omega
  let h := d+e-p
  have hp : p<e := by omega
  have hh : h+p=d+e := Nat.sub_add_cancel (by omega)
  have hcost := failure_cost (d := d) (e := e) (h := h) free hu deg kq (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) short ch
  let a := d-(e+1)
  have ha : d=a+(e+1) := (Nat.sub_add_cancel (by omega)).symm
  have ident : p+h+h*a+e*e+p*a=d*d := by
    calc
      _ = (h+p)*(a+1)+e*e := by ring
      _ = (d+e)*(a+1)+e*e := by rw [hh]
      _ = d*d := by
        conv_lhs => rw [ha]
        conv_rhs => rw [ha]
        ring
  have es : e ≤ e*e := by nlinarith [Nat.mul_le_mul_left e (show 1 ≤ e by omega)]
  change q*d < (puncture D V u k).card+h+h*a+((bfs D V u (k+1)).card-q) at hcost
  omega

theorem floor_reg {D : CH.Digraph} {V : Finset ℕ} {u q r d : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (window : 2 * d - 5 ≤ q) (sq : 2 * r - 1 ≤ d * d) :
    ∀ j, j ≤ q → (j-2)*r+d*d ≤ q*d → j*r ≤ (puncture D V u j).card := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro jq reach
    have w1 : (bfs D V u 1).card=r := by
      rw [ExtTightDipAndWindow.bfs_pos one_ne_zero]
      exact ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
    by_cases small : j ≤ 2
    · rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl | rfl | rfl
      · simp
      · rw [puncture_card]; simpa using w1.ge
      · have w2 := ExtTightDipAndWindow.bfs_layer2_ge free (by omega) (by omega : 1 ≤ r) rq reg hu
        rw [puncture_card,show Icc 1 2 = {1,2} by decide,sum_pair (by decide : (1:ℕ) ≠ 2)]
        omega
    obtain ⟨k,rfl⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
    have k1 : 1 ≤ k := by omega
    have reach' : k*r+d*d ≤ q*d := by simpa using reach
    have prev (a : ℕ) (ha : a ≤ k+1) : a*r ≤ (puncture D V u a).card := by
      apply ih a (by omega) (by omega)
      have := Nat.mul_le_mul_right r (show a-2 ≤ k by omega)
      omega
    let p := (puncture D V u k).card-k*r
    let e := (puncture D V u (k+1)).card-(k+1)*r
    have pc : (puncture D V u k).card=k*r+p := by
      have := prev k (by omega); dsimp [p]; omega
    have ec : (puncture D V u (k+1)).card=(k+1)*r+e := by
      have := prev (k+1) le_rfl; dsimp [e]; omega
    have n1 := next_card (D := D) (V := V) (u := u) (k := k)
    have n2 := next_card (D := D) (V := V) (u := u) (k := k+1)
    change (puncture D V u (k+2)).card = (puncture D V u (k+1)).card + (bfs D V u (k+2)).card at n2
    rw [Nat.add_mul,one_mul] at ec
    have width : (bfs D V u (k+1)).card+p=r+e := by omega
    have := floor_step free hu (fun v hv => (reg v hv).ge) k1 jq d2 dr rq window sq reach' pc width
    rw [Nat.add_mul,two_mul]
    omega

def depth (q r d : ℕ) := min q (2 + d*(q-d)/r)

/-- All earlier cumulative floors hold simultaneously on the original
minimum-outdegree graph. Thinning preserves inclusion of balls. -/
theorem floor_to_depth {D : CH.Digraph} {V : Finset ℕ} {u q r d : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (window : 2 * d - 5 ≤ q) (sq : 2 * r - 1 ≤ d * d)
    {j : ℕ} (hj : j ≤ depth q r d) :
    r*j ≤ ∑ i ∈ Icc 1 j, (bfs D V u i).card := by
  obtain ⟨E,sub,fe,reg⟩ := ExtTightDipAndWindow.exists_out_regular free deg
  change j ≤ min q (2+d*(q-d)/r) at hj
  obtain ⟨jq,jh⟩ := le_min_iff.mp hj
  have hr : 0<r := by omega
  have nle : j-2 ≤ d*(q-d)/r := Nat.sub_le_of_le_add (by rwa [Nat.add_comm])
  have rem := (Nat.le_div_iff_mul_le hr).mp nle
  have prod : d*(q-d)+d*d=q*d := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_comm]
  have f := floor_reg fe hu reg d2 dr rq window sq j jq (by omega)
  have inc : ball E V u j ⊆ ball D V u j := by
    intro x hx
    obtain ⟨xm,i,ij,wx⟩ := mem_ball.mp hx
    exact mem_ball.mpr ⟨xm,i,ij,ExtTightDipAndWindow.walk_of_sub sub wx⟩
  have cb := card_le_card inc
  rw [ExtTightDipAndWindow.ball_card_bfs hu,ExtTightDipAndWindow.ball_card_bfs hu] at cb
  rw [puncture_card] at f
  rw [Nat.mul_comm]; omega

#print axioms floor_step
#print axioms floor_to_depth
end LeanCH.BR.ExtFloorDepth
