import checkpoints.compromise_generic_20261201.cg_ParallelRays

namespace CH.CompromiseGeneric.PairMoment
open BudgetTable

/-- The two directions (3k+1,4k+1) and (3,4) span every lattice point
between them. Their determinant is one, for every natural k. -/
theorem sector_coordinates {x y k : ℕ} (upper : 3*y ≤ 4*x)
    (lower : (4*k+1)*x ≤ (3*k+1)*y) :
    ∃ s t : ℕ, x=s*(3*k+1)+3*t ∧ y=s*(4*k+1)+4*t := by
  let s := 4*x-3*y
  have rel : s+3*y=4*x := by dsimp [s]; omega
  have scaled := congrArg (fun v : ℕ => k*v) rel
  have pos : x+k*s ≤ y := by nlinarith only [scaled,lower]
  let t := y-(x+k*s)
  have ht : t+(x+k*s)=y := Nat.sub_add_cancel pos
  exact ⟨s,t,by nlinarith only [rel,ht],by nlinarith only [rel,ht]⟩

/-- With total colour growth 3x, the neutral population grows by 2x−y.
The same two finite direction checks cover the entire closed interval of slopes. -/
theorem checked_sector {d z h k x y : ℕ} (rows : 4≤d) (neutral : 4≤z) (parents : 4≤h)
    (more : z<d) (upper : 3*y≤4*x) (lower : (4*k+1)*x≤(3*k+1)*y)
    (w : ℕ → Row) (g : Gram)
    (base : ∀ p : Fin 256, FullFour.checkPalette (netScore ⟨d,h,z,z,false⟩ w g)
      (admit ⟨d,h,z,z,false⟩) p.val = true)
    (left : ∀ p : Fin 256, FullFour.checkPalette (netSlope (3*k+1) (2*k+1) (4*k+1) w g)
      (admit ⟨4,4,4,4,false⟩) p.val = true)
    (right : ∀ p : Fin 256, FullFour.checkPalette (netSlope 3 2 4 w g)
      (admit ⟨4,4,4,4,false⟩) p.val = true) (p : Fin 256) :
    FullFour.checkPalette (netScore ⟨d+x,h+y,z+(2*x-y),z+(2*x-y),false⟩ w g)
      (admit ⟨d+x,h+y,z+(2*x-y),z+(2*x-y),false⟩) p.val=true := by
  obtain ⟨s,t,hx,hy⟩ := sector_coordinates upper lower
  have hyx : y≤2*x := by omega
  have hz : 2*x-y=s*(2*k+1)+t*2 := by
    have := Nat.sub_add_cancel hyx
    nlinarith only [this,hx,hy]
  have frame : (⟨d+x,h+y,z+(2*x-y),z+(2*x-y),false⟩ : Shape) =
      ray (d+s*(3*k+1)) (z+s*(2*k+1)) (h+s*(4*k+1)) 3 2 4 t := by
    unfold ray
    rw [hx,hy] at *
    congr 1 <;> omega
  rw [frame]
  exact two_directions rows neutral parents more (by omega) (by decide) w g base left right s t p

end CH.CompromiseGeneric.PairMoment

/-- info: 'CH.CompromiseGeneric.PairMoment.checked_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.PairMoment.checked_sector
