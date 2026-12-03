import checkpoints.compromise_generic_20261201.cg_ParallelRays

namespace CH.CompromiseGeneric.PairMoment
open BudgetTable Four

/-- Positivity at the endpoints of an affine interval covers every intermediate integer. -/
theorem line_between {a b : ℤ} {t m : ℕ} (le : t≤m) (lo : 0<a) (hi : 0<line m a b) :
    0<line t a b := by
  unfold line at hi ⊢
  by_cases sign : 0≤b-a
  · exact add_pos_of_pos_of_nonneg lo (mul_nonneg (by positivity) sign)
  · have h := mul_le_mul_of_nonpos_right (show (t : ℤ)≤m by exact_mod_cast le) (le_of_not_ge sign)
    omega

theorem checked_between (f g : FullFour.Score) (adm : Admission) {t m : ℕ} (le : t≤m)
    (p : Fin 256) (lo : FullFour.checkPalette f adm p.val=true)
    (hi : FullFour.checkPalette (fun a b c d ab ac ad bc bd cd =>
      line m (f a b c d ab ac ad bc bd cd) (g a b c d ab ac ad bc bd cd)) adm p.val=true) :
    FullFour.checkPalette (fun a b c d ab ac ad bc bd cd =>
      line t (f a b c d ab ac ad bc bd cd) (g a b c d ab ac ad bc bd cd)) adm p.val=true := by
  simp only [FullFour.checkPalette,Bool.or_eq_true,Bool.not_eq_true'] at lo hi ⊢
  rcases lo with skip | lo; · exact Or.inl skip
  rcases hi with skip | hi; · exact Or.inl skip
  apply Or.inr
  apply List.all_eq_true.mpr
  intro i mem
  have l:=List.all_eq_true.mp lo i mem
  have h:=List.all_eq_true.mp hi i mem
  simp only [FullFour.checkOrientation,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at l h ⊢
  rcases l with skip | l; · exact Or.inl skip
  rcases h with skip | h; · exact Or.inl skip
  exact Or.inr (line_between le l h)

/-- If a positive multiple of the requested step lies in the integer span
with nonnegative coefficients, the original step already has a valid certificate. -/
theorem rational_sector {d z h dx zx hx dy zy hy dd dz dh m s t : ℕ}
    (rows : 4≤d) (neutrals : 4≤z) (parents : 4≤h) (more : z<d)
    (first : zx≤dx) (second : zy≤dy) (growth : dz≤dd) (denom : 0<m)
    (rd : m*dd=s*dx+t*dy) (rz : m*dz=s*zx+t*zy) (rh : m*dh=s*hx+t*hy)
    (w : ℕ → Row) (g : Gram)
    (base : ∀ p : Fin 256, FullFour.checkPalette (netScore ⟨d,h,z,z,false⟩ w g) (admit ⟨d,h,z,z,false⟩) p.val=true)
    (sx : ∀ p : Fin 256, FullFour.checkPalette (netSlope dx zx hx w g) (admit ⟨4,4,4,4,false⟩) p.val=true)
    (sy : ∀ p : Fin 256, FullFour.checkPalette (netSlope dy zy hy w g) (admit ⟨4,4,4,4,false⟩) p.val=true)
    (p : Fin 256) :
    FullFour.checkPalette (netScore ⟨d+dd,h+dh,z+dz,z+dz,false⟩ w g)
      (admit ⟨d+dd,h+dh,z+dz,z+dz,false⟩) p.val=true := by
  let S := ray d z h dd dz dh
  have along (j : ℕ) : netScore (S j) w g = fun a b c e ab ac ae bc be ce =>
      line j (netScore (S 0) w g a b c e ab ac ae bc be ce)
        (netScore (S 1) w g a b c e ab ac ae bc be ce) := by
    funext _ _ _ _ _ _ _ _ _ _; exact net_ray (by omega) more growth ..
  have adm (j : ℕ) : admit (S j)=admit (S 0) := by
    funext _ _ _ _; exact admit_ray rows neutrals parents ..
  have endShape : ray (d+s*dx) (z+s*zx) (h+s*hx) dy zy hy t = S m := by
    simp [S,ray,rd,rz,rh,Nat.add_assoc]
  have hi := two_directions rows neutrals parents more first second w g base sx sy s t p
  rw [endShape,adm,along] at hi
  have lo : FullFour.checkPalette (netScore (S 0) w g) (admit (S 0)) p.val=true := by
    simpa [S,ray] using base p
  have mid := checked_between _ _ _ (show 1≤m by omega) p lo hi
  rw [←along 1,←adm 1] at mid
  simpa [S,ray] using mid

end CH.CompromiseGeneric.PairMoment

/-- info: 'CH.CompromiseGeneric.PairMoment.rational_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.PairMoment.rational_sector
