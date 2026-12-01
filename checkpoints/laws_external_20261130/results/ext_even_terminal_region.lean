import checkpoints.laws_external_20261130.results.ext_flat_terminal_donors
import checkpoints.laws_external_20261130.results.ext_boundary_donor_bank

namespace LeanCH.BR.ExtEvenTerminal
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- After a full even-degree shell and a two-unit dip, the total order of
the prefix alone suffices to bound the next width. -/
theorem next_width_of_order {D : CH.Digraph} {V : Finset ℕ} {u q n k : ℕ}
    (free : QFree D V q) (hu : u∈V) (deg : ∀ v∈V, 2*n≤(outN D V v).card)
    (n7 : 7≤n) (rq : 2*n≤q) (k1 : 1≤k) (kq : k+2≤q)
    (full : (bfs D V u k).card=2*n) (dip : (bfs D V u (k+1)).card=2*n-2)
    (order : (puncture D V u k).card≤n*n+3*n+(n+1)/2) :
    2*n-1≤(bfs D V u (k+2)).card := by
  obtain ⟨m,rfl⟩ : ∃ m, k=m+1 := ⟨k-1,by omega⟩
  let p := (n+1)/2
  have pp : p+p≤n+1 := by dsimp [p]; omega
  have p3 : 3≤p := by dsimp [p]; omega
  have card := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := m)
  rw [full] at card
  change (puncture D V u (m+1)).card≤n*n+3*n+p at order
  have qn := Nat.mul_le_mul_right n rq
  have donor_price : (puncture D V u m).card+n+n*(n-(2+1))+p≤q*n+1 := by
    have fact := congrArg (fun x : ℕ => n*x) (show n-(2+1)+3=n by omega)
    simp only [Nat.mul_add] at fact
    nlinarith only [order,card,pp,qn,fact]
  obtain ⟨G,gw,count,fan⟩ := ExtFlatTerminalDonors.donors (b := n) (f := n) (delta := 2)
    (a := p) free hu deg (by omega) (full.le.trans rq) (by rw [show (bfs D V u (m+2)).card=2*n-2 from dip]; omega) (by decide) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (ExtCapstoneDegree.capstone_degree (by omega) (by omega) (by omega)) donor_price
  have finish_price : (puncture D V u (m+1)).card-p+(n-1)+(n-1)*((n+1)-(1+1))≤q*(n+1) := by
    have sub : (puncture D V u (m+1)).card-p+p=(puncture D V u (m+1)).card := by omega
    rw [show (n+1)-(1+1)=n-1 by omega]
    have back := congrArg (fun x : ℕ => (n-1)*x) (show (n-1)+1=n by omega)
    have back' := congrArg (fun x : ℕ => x*n) (show (n-1)+1=n by omega)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at back back'
    nlinarith only [sub,order,back,back',Nat.mul_le_mul_right (n+1) rq]
  have result := ExtBoundaryBank.donor_floor (k := m+1) (d := n+1) (h := n-1) (p := p) (e := 1)
    free hu deg (by omega) kq (full.le.trans rq) gw count fan (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (ExtCapstoneDegree.capstone_degree (by omega) (by omega) (by omega)) finish_price
  omega

/-- A budget of three total excess units gives an explicit degree/depth
region; no restriction is placed on the individual earlier shell widths. -/
theorem next_width_of_depth {D : CH.Digraph} {V : Finset ℕ} {u q n k : ℕ}
    (free : QFree D V q) (hu : u∈V) (deg : ∀ v∈V, 2*n≤(outN D V v).card)
    (n7 : 7≤n) (rq : 2*n≤q) (k1 : 1≤k) (kq : k+2≤q)
    (full : (bfs D V u k).card=2*n) (dip : (bfs D V u (k+1)).card=2*n-2)
    (budget : (puncture D V u k).card≤2*n*k+3)
    (depth : 2*n*k+3≤n*n+3*n+(n+1)/2) : 2*n-1≤(bfs D V u (k+2)).card :=
  next_width_of_order free hu deg n7 rq k1 kq full dip (budget.trans depth)

#print axioms next_width_of_order
#print axioms next_width_of_depth
end LeanCH.BR.ExtEvenTerminal
