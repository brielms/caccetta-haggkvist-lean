import checkpoints.compromise_generic_20261201.cg_MomentReplay

namespace CH.CompromiseGeneric.PairMoment
open BudgetTable Four

/-- An integer affine function on the natural parameter, specified at zero and one. -/
def line (t : ℕ) (a b : ℤ) := a+(t : ℤ)*(b-a)

theorem line_add (t : ℕ) (a b c d : ℤ) : line t a b+line t c d=line t (a+c) (b+d) := by
  unfold line; ring

theorem line_sub (t : ℕ) (a b c d : ℤ) : line t a b-line t c d=line t (a-c) (b-d) := by
  unfold line; ring

/-- Pooled root shapes whose colour sizes vary on integral rays. -/
def ray (d z h dd dz dh t : ℕ) : Shape :=
  ⟨d+t*dd,h+t*dh,z+t*dz,z+t*dz,false⟩

theorem ext_ray {d z h : ℕ} (space : 3 ≤ d+z+h) (dd dz dh t : ℕ) :
    (extensions (ray d z h dd dz dh t) : ℤ) =
      line t (extensions (ray d z h dd dz dh 0)) (extensions (ray d z h dd dz dh 1)) := by
  have big (i : ℕ) : 3 ≤ d+i*dd+(z+i*dz)+(h+i*dh) := by omega
  simp only [ray,extensions,line,Nat.cast_sub (big _),Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]
  ring

theorem active_ray {d z dd dz : ℕ} (more : z < d) (growth : dz ≤ dd) (h dh t a : ℕ) :
    active (ray d z h dd dz dh t) a = (a == 0) := by
  have cap := Nat.mul_le_mul_left t growth
  simp [active,ray,show z+t*dz < d+t*dd by omega]

theorem rate_ray {d z dd dz : ℕ} (more : z < d) (growth : dz ≤ dd)
    (h dh t a b m : ℕ) (w : Row) :
    rate (ray d z h dd dz dh t) a b m w = rate (ray d z h dd dz dh 0) a b m w := by
  simp only [rate,active_ray more growth]

theorem bias_ray {d z dd dz : ℕ} (more : z < d) (growth : dz ≤ dd)
    (h dh t a : ℕ) (w : Row) :
    bias (ray d z h dd dz dh t) a w =
      line t (bias (ray d z h dd dz dh 0) a w) (bias (ray d z h dd dz dh 1) a w) := by
  unfold bias
  simp only [active_ray more growth]
  simp only [ray,Nat.sub_self,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,line]
  split_ifs <;> ring

theorem term_ray {d z h dd dz dh : ℕ} (space : 3 ≤ d+z+h) (more : z < d) (growth : dz ≤ dd)
    (t : ℕ) (w : ℕ → Row) (a b c v ab ac bc av : ℕ) :
    term (ray d z h dd dz dh t) w a b c v ab ac bc av =
    line t (term (ray d z h dd dz dh 0) w a b c v ab ac bc av)
      (term (ray d z h dd dz dh 1) w a b c v ab ac bc av) := by
  simp only [term]
  rw [bias_ray more growth h dh t,ext_ray space dd dz dh t]
  simp only [rate_ray more growth h dh t,rate_ray more growth h dh 1,line]
  ring

theorem four_affine (t : ℕ) (f g : Term) (a b c d ab ac ad bc bd cd : ℕ) :
    fourScore (fun i j k l ij ik jk il => line t (f i j k l ij ik jk il) (g i j k l ij ik jk il))
      a b c d ab ac ad bc bd cd =
    line t (fourScore f a b c d ab ac ad bc bd cd) (fourScore g a b c d ab ac ad bc bd cd) := by
  simp only [fourScore,line_add]

theorem squares_affine {m m₀ m₁ t : ℕ} (interp : (m : ℤ) = line t m₀ m₁)
    (g : Gram) (a b c d ab ac ad bc bd cd : ℕ) :
    squareScore m g a b c d ab ac ad bc bd cd =
    line t (squareScore m₀ g a b c d ab ac ad bc bd cd) (squareScore m₁ g a b c d ab ac ad bc bd cd) := by
  have pair (p x y : ℕ) : pairScore m g p x y = line t (pairScore m₀ g p x y) (pairScore m₁ g p x y) := by
    unfold pairScore
    rw [interp]
    unfold line; ring
  simp only [squareScore,pair,line_add]

theorem net_ray {d z h dd dz dh : ℕ} (space : 3 ≤ d+z+h) (more : z < d) (growth : dz ≤ dd)
    (w : ℕ → Row) (g : Gram) (t a b c v ab ac av bc bv cv : ℕ) :
    netScore (ray d z h dd dz dh t) w g a b c v ab ac av bc bv cv =
    line t (netScore (ray d z h dd dz dh 0) w g a b c v ab ac av bc bv cv)
      (netScore (ray d z h dd dz dh 1) w g a b c v ab ac av bc bv cv) := by
  have f : term (ray d z h dd dz dh t) w =
      fun a b c v ab ac bc av => line t (term (ray d z h dd dz dh 0) w a b c v ab ac bc av)
        (term (ray d z h dd dz dh 1) w a b c v ab ac bc av) := by
    funext _ _ _ _ _ _ _ _
    exact term_ray space more growth ..
  simp only [netScore,f,four_affine,squares_affine (ext_ray space dd dz dh t),line_sub]

theorem admit_ray {d z h : ℕ} (rows : 4 ≤ d) (neutral : 4 ≤ z) (parents : 4 ≤ h)
    (dd dz dh t a b c v : ℕ) :
    admit (ray d z h dd dz dh t) a b c v = admit (ray d z h dd dz dh 0) a b c v := by
  have copies_le (i : ℕ) : copies i a b c v ≤ 4 := by unfold copies; split_ifs <;> decide
  have heads : copies 0 a b c v ≤ d+t*dd := by have := copies_le 0; omega
  have returns : copies 1 a b c v ≤ z+t*dz := by have := copies_le 1; omega
  have inc : copies 3 a b c v ≤ h+t*dh := by have := copies_le 3; omega
  simp [admit,ray,size,heads,returns,inc,(copies_le 0).trans rows,
    (copies_le 1).trans neutral,(copies_le 3).trans parents]

/-- A strictly positive forward difference suffices for every point on the ray. -/
theorem check_line (f g : FullFour.Score) (admit' : Admission) (t : ℕ)
    (base : ∀ p : Fin 256, FullFour.checkPalette f admit' p.val = true)
    (step : ∀ p : Fin 256, FullFour.checkPalette
      (fun a b c d ab ac ad bc bd cd => g a b c d ab ac ad bc bd cd-f a b c d ab ac ad bc bd cd)
      admit' p.val = true) (p : Fin 256) :
    FullFour.checkPalette (fun a b c d ab ac ad bc bd cd =>
      line t (f a b c d ab ac ad bc bd cd) (g a b c d ab ac ad bc bd cd)) admit' p.val = true := by
  have b := base p
  have s := step p
  simp only [FullFour.checkPalette,Bool.or_eq_true,Bool.not_eq_true'] at b s ⊢
  rcases b with skip | b
  · exact Or.inl skip
  rcases s with skip | s
  · exact Or.inl skip
  apply Or.inr
  apply List.all_eq_true.mpr
  intro i hi
  have bi := List.all_eq_true.mp b i hi
  have si := List.all_eq_true.mp s i hi
  simp only [FullFour.checkOrientation,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at bi si ⊢
  rcases bi with skip | bi
  · exact Or.inl skip
  rcases si with skip | si
  · exact Or.inl skip
  exact Or.inr (add_pos_of_pos_of_nonneg bi (mul_nonneg (by positivity) si.le))

theorem all_checks {d z h dd dz dh : ℕ} (rows : 4 ≤ d) (neutral : 4 ≤ z) (parents : 4 ≤ h)
    (more : z < d) (growth : dz ≤ dd) (w : ℕ → Row) (g : Gram)
    (base : ∀ p : Fin 256, FullFour.checkPalette (netScore (ray d z h dd dz dh 0) w g)
      (admit (ray d z h dd dz dh 0)) p.val = true)
    (step : ∀ p : Fin 256, FullFour.checkPalette (fun a b c v ab ac av bc bv cv =>
      netScore (ray d z h dd dz dh 1) w g a b c v ab ac av bc bv cv -
      netScore (ray d z h dd dz dh 0) w g a b c v ab ac av bc bv cv)
      (admit (ray d z h dd dz dh 0)) p.val = true) (t : ℕ) (p : Fin 256) :
    FullFour.checkPalette (netScore (ray d z h dd dz dh t) w g)
      (admit (ray d z h dd dz dh t)) p.val = true := by
  have capacity : admit (ray d z h dd dz dh t) = admit (ray d z h dd dz dh 0) := by
    funext _ _ _ _; exact admit_ray rows neutral parents ..
  have formula : netScore (ray d z h dd dz dh t) w g = fun a b c v ab ac av bc bv cv =>
      line t (netScore (ray d z h dd dz dh 0) w g a b c v ab ac av bc bv cv)
        (netScore (ray d z h dd dz dh 1) w g a b c v ab ac av bc bv cv) := by
    funext _ _ _ _ _ _ _ _ _ _
    exact net_ray (by omega) more growth ..
  rw [formula,capacity]
  exact check_line _ _ _ t base step p

end CH.CompromiseGeneric.PairMoment

/-- info: 'CH.CompromiseGeneric.PairMoment.all_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.PairMoment.all_checks
