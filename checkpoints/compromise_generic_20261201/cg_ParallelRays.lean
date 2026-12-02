import checkpoints.compromise_generic_20261201.cg_ScoreInterpolation
import checkpoints.compromise_generic_20261201.cg_SlopeScore

namespace CH.CompromiseGeneric.PairMoment
open BudgetTable Four

/-- Changing the initial colour sizes preserves all rates in a pooled frame
while more rows than neutrals guarantees that every row hits a row. -/
theorem rate_same {d z h d' z' h' : ℕ} (more : z<d) (more' : z'<d')
    (a b m : ℕ) (w : Row) :
    rate ⟨d,h,z,z,false⟩ a b m w = rate ⟨d',h',z',z',false⟩ a b m w := by
  simp [rate,active,more,more']

theorem bias_difference {d z dd dz : ℕ} (more : z < d) (growth : dz ≤ dd)
    (h dh a : ℕ) (w : Row) :
    bias (ray d z h dd dz dh 1) a w - bias (ray d z h dd dz dh 0) a w = biasSlope dd dz dh a w := by
  unfold bias
  simp only [active_ray more growth]
  simp only [ray,biasSlope,zero_mul,one_mul,add_zero,Nat.sub_self,Nat.cast_zero,Nat.cast_add]
  split_ifs <;> ring

theorem extensions_difference {d z h : ℕ} (space : 3 ≤ d+z+h) (dd dz dh : ℕ) :
    (extensions (ray d z h dd dz dh 1) : ℤ) - (extensions (ray d z h dd dz dh 0) : ℤ) =
    ((dd+dz+dh : ℕ) : ℤ) := by
  simp only [extensions,ray,zero_mul,one_mul,add_zero,Nat.cast_sub space,
    Nat.cast_sub (show 3 ≤ d+dd+(z+dz)+(h+dh) by omega),Nat.cast_add]
  ring

theorem term_difference {d z h dd dz dh : ℕ} (space : 3 ≤ d+z+h) (more : z<d) (growth : dz≤dd)
    (w : ℕ → Row) (a b c v ab ac bc av : ℕ) :
    term (ray d z h dd dz dh 1) w a b c v ab ac bc av -
      term (ray d z h dd dz dh 0) w a b c v ab ac bc av = termSlope dd dz dh w a b c v ab ac bc av := by
  have rates (t i j k : ℕ) (r : Row) :
      rate (ray d z h dd dz dh t) i j k r = rate ⟨1,0,0,0,false⟩ i j k r := by
    apply rate_same _ (by decide)
    have := Nat.mul_le_mul_left t growth
    omega
  simp only [term,termSlope,rates]
  rw [← bias_difference more growth h dh,← extensions_difference space dd dz dh]
  ring

theorem four_difference (f g : Term) (a b c d ab ac ad bc bd cd : ℕ) :
    fourScore f a b c d ab ac ad bc bd cd-fourScore g a b c d ab ac ad bc bd cd =
    fourScore (fun i j k l ij ik jk il => f i j k l ij ik jk il-g i j k l ij ik jk il)
      a b c d ab ac ad bc bd cd := by
  simp only [fourScore]; abel

/-- The forward difference of the square component depends only on the increase
in the number of available extension labels. -/
theorem squares_difference {m n u v : ℕ} (inc : (m : ℤ)-n=(u : ℤ)-v) (g : Gram)
    (a b c d ab ac ad bc bd cd : ℕ) :
    squareScore m g a b c d ab ac ad bc bd cd - squareScore n g a b c d ab ac ad bc bd cd =
    squareScore u g a b c d ab ac ad bc bd cd - squareScore v g a b c d ab ac ad bc bd cd := by
  have pair (p x y : ℕ) : pairScore m g p x y-pairScore n g p x y =
      pairScore u g p x y-pairScore v g p x y := by unfold pairScore; linear_combination (g p x y+g p y x)*inc
  simp only [squareScore]
  simp only [add_sub_add_comm,pair]

theorem parallel_difference {d z h dd dz dh d' z' h' : ℕ}
    (space : 3 ≤ d+z+h) (space' : 3 ≤ d'+z'+h') (more : z<d) (more' : z'<d') (growth : dz≤dd)
    (w : ℕ → Row) (g : Gram) (a b c v ab ac av bc bv cv : ℕ) :
    netScore (ray d z h dd dz dh 1) w g a b c v ab ac av bc bv cv -
    netScore (ray d z h dd dz dh 0) w g a b c v ab ac av bc bv cv =
    netScore (ray d' z' h' dd dz dh 1) w g a b c v ab ac av bc bv cv -
    netScore (ray d' z' h' dd dz dh 0) w g a b c v ab ac av bc bv cv := by
  simp only [netScore,sub_sub_sub_comm,four_difference,term_difference space more growth,
    term_difference space' more' growth]
  rw [squares_difference ((extensions_difference space dd dz dh).trans
    (extensions_difference space' dd dz dh).symm)]

theorem net_difference {d z h dd dz dh : ℕ} (space : 3 ≤ d+z+h) (more : z<d) (growth : dz≤dd)
    (w : ℕ → Row) (g : Gram) (a b c v ab ac av bc bv cv : ℕ) :
    netScore (ray d z h dd dz dh 1) w g a b c v ab ac av bc bv cv -
    netScore (ray d z h dd dz dh 0) w g a b c v ab ac av bc bv cv =
    netSlope dd dz dh w g a b c v ab ac av bc bv cv := by
  let m := extensions (ray d z h dd dz dh 1)
  let k := extensions (ray d z h dd dz dh 0)
  have delta : (m : ℤ)-k=((dd+dz+dh : ℕ) : ℤ) := extensions_difference space dd dz dh
  have pair (p x y : ℕ) : pairScore m g p x y-pairScore k g p x y =
      ((dd+dz+dh : ℕ) : ℤ)*(g p x y+g p y x) := by
    unfold pairScore
    linear_combination (g p x y+g p y x)*delta
  unfold netScore netSlope
  rw [sub_sub_sub_comm,four_difference]
  simp only [term_difference space more growth]
  congr 1
  change squareScore m g _ _ _ _ _ _ _ _ _ _ - squareScore k g _ _ _ _ _ _ _ _ _ _ = _
  simp only [squareScore,crossScore,add_sub_add_comm,pair]

def readScore (f : FullFour.Score) (p j : ℕ) : ℤ :=
  f (p/64%4) (p/16%4) (p/4%4) (p%4) (j%3) (j/3%3) (j/9%3) (j/27%3) (j/81%3) (j/243%3)

/-- A strictly positive checked slope eventually dominates every base score.
Only finitely many admissible four-label patterns are involved. -/
theorem eventually_checked (f slope : FullFour.Score) (adm : Admission)
    (positive : ∀ p : Fin 256, FullFour.checkPalette slope adm p.val = true) :
    ∃ K : ℕ, ∀ t ≥ K, ∀ p : Fin 256, FullFour.checkPalette
      (fun a b c d ab ac ad bc bd cd => f a b c d ab ac ad bc bd cd +
        (t : ℤ)*slope a b c d ab ac ad bc bd cd) adm p.val = true := by
  classical
  let cost := fun (p : Fin 256) (j : Fin 729) => (readScore f p.val j.val).natAbs
  let K := ∑ p : Fin 256, ∑ j : Fin 729, cost p j
  refine ⟨K+1,?_⟩
  intro t ht p
  have b := positive p
  simp only [FullFour.checkPalette,Bool.or_eq_true,Bool.not_eq_true'] at b ⊢
  rcases b with skip | b
  · exact Or.inl skip
  apply Or.inr
  apply List.all_eq_true.mpr
  intro i hi
  have step := List.all_eq_true.mp b i hi
  simp only [FullFour.checkOrientation,Nat.zero_add,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at step ⊢
  rcases step with skip | step
  · exact Or.inl skip
  apply Or.inr
  let j : Fin 729 := ⟨i,List.mem_range.mp hi⟩
  have inner : cost p j ≤ ∑ k : Fin 729, cost p k :=
    Finset.single_le_sum (f := cost p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have outer : (∑ k : Fin 729, cost p k) ≤ K :=
    Finset.single_le_sum (f := fun u : Fin 256 => ∑ k : Fin 729, cost u k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have lim : (readScore f p.val i).natAbs ≤ K := inner.trans outer
  change 0 < readScore slope p.val i at step
  change 0 < readScore f p.val i + (t : ℤ)*readScore slope p.val i
  have grew : (t : ℤ) ≤ (t : ℤ)*readScore slope p.val i := by
    simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ readScore slope p.val i by omega)
      (show (0 : ℤ) ≤ t by positivity)
  omega

theorem same_admission {d z h d' z' h' : ℕ} (a : 4≤d) (b : 4≤z) (c : 4≤h)
    (a' : 4≤d') (b' : 4≤z') (c' : 4≤h') :
    admit ⟨d,h,z,z,false⟩ = admit ⟨d',h',z',z',false⟩ := by
  funext i j k l
  have bound (v : ℕ) : copies v i j k l ≤ 4 := by unfold copies; split_ifs <;> decide
  simp [admit,size,(bound 0).trans a,(bound 0).trans a',(bound 1).trans b,(bound 1).trans b',
    (bound 3).trans c,(bound 3).trans c']

/-- The same check of a direction can be spent after any prior steps whose
colour sizes keep the pooled frame active. -/
theorem checks_of_slope {d z h dd dz dh : ℕ} (rows : 4≤d) (neutral : 4≤z) (parents : 4≤h)
    (more : z<d) (growth : dz≤dd) (w : ℕ → Row) (g : Gram)
    (base : ∀ p : Fin 256, FullFour.checkPalette (netScore ⟨d,h,z,z,false⟩ w g)
      (admit ⟨d,h,z,z,false⟩) p.val = true)
    (slope : ∀ p : Fin 256, FullFour.checkPalette (netSlope dd dz dh w g) (admit ⟨4,4,4,4,false⟩) p.val = true)
    (t : ℕ) (p : Fin 256) :
    FullFour.checkPalette (netScore (ray d z h dd dz dh t) w g)
      (admit (ray d z h dd dz dh t)) p.val = true := by
  apply all_checks rows neutral parents more growth w g _ _ t p
  · simpa only [ray,zero_mul,add_zero] using base
  · have eq : (fun a b c v ab ac av bc bv cv => netScore (ray d z h dd dz dh 1) w g a b c v ab ac av bc bv cv -
        netScore (ray d z h dd dz dh 0) w g a b c v ab ac av bc bv cv) = netSlope dd dz dh w g := by
      funext _ _ _ _ _ _ _ _ _ _
      exact net_difference (by omega) more growth ..
    rw [eq]
    simp only [ray,zero_mul,add_zero]
    rw [same_admission rows neutral parents (by decide : 4≤4) (by decide : 4≤4) (by decide : 4≤4)]
    exact slope

/-- Positive local scores throughout the integer cone generated by two
independently checked directions. All initial sizes and both steps are free. -/
theorem two_directions {d z h dx zx hx dy zy hy : ℕ} (rows : 4≤d) (neutral : 4≤z) (parents : 4≤h)
    (more : z<d) (first : zx≤dx) (next : zy≤dy) (w : ℕ → Row) (g : Gram)
    (base : ∀ p : Fin 256, FullFour.checkPalette (netScore ⟨d,h,z,z,false⟩ w g)
      (admit ⟨d,h,z,z,false⟩) p.val = true)
    (sx : ∀ p : Fin 256, FullFour.checkPalette (netSlope dx zx hx w g) (admit ⟨4,4,4,4,false⟩) p.val = true)
    (sy : ∀ p : Fin 256, FullFour.checkPalette (netSlope dy zy hy w g) (admit ⟨4,4,4,4,false⟩) p.val = true)
    (s t : ℕ) (p : Fin 256) :
    FullFour.checkPalette (netScore (ray (d+s*dx) (z+s*zx) (h+s*hx) dy zy hy t) w g)
      (admit (ray (d+s*dx) (z+s*zx) (h+s*hx) dy zy hy t)) p.val = true := by
  have inc := Nat.mul_le_mul_left s first
  exact checks_of_slope (by omega) (by omega) (by omega) (by omega) next w g
    (checks_of_slope rows neutral parents more first w g base sx s) sy t p

theorem parallel_eventually {d z h d' z' h' dd dz dh : ℕ}
    (a : 4≤d) (b : 4≤z) (c : 4≤h) (a' : 4≤d') (b' : 4≤z') (c' : 4≤h')
    (more : z<d) (more' : z'<d') (growth : dz≤dd) (w : ℕ → Row) (g : Gram)
    (step : ∀ p : Fin 256, FullFour.checkPalette (fun a b c v ab ac av bc bv cv =>
      netScore (ray d z h dd dz dh 1) w g a b c v ab ac av bc bv cv -
      netScore (ray d z h dd dz dh 0) w g a b c v ab ac av bc bv cv)
      (admit (ray d z h dd dz dh 0)) p.val = true) :
    ∃ K : ℕ, ∀ t ≥ K, ∀ p : Fin 256, FullFour.checkPalette
      (netScore (ray d' z' h' dd dz dh t) w g) (admit (ray d' z' h' dd dz dh t)) p.val = true := by
  let old := fun t => ray d z h dd dz dh t
  let newShape := fun t => ray d' z' h' dd dz dh t
  let slope : FullFour.Score := fun a b c v ab ac av bc bv cv =>
    netScore (old 1) w g a b c v ab ac av bc bv cv-netScore (old 0) w g a b c v ab ac av bc bv cv
  obtain ⟨K,all⟩ := eventually_checked (netScore (newShape 0) w g) slope (admit (old 0)) step
  refine ⟨K,?_⟩
  intro t ht
  have eq : admit (newShape t) = admit (old 0) := by
    simp only [newShape,old,ray,zero_mul,add_zero]
    apply same_admission (by omega) (by omega) (by omega) a b c
  have score : netScore (newShape t) w g = fun a b c v ab ac av bc bv cv =>
      netScore (newShape 0) w g a b c v ab ac av bc bv cv + (t : ℤ)*slope a b c v ab ac av bc bv cv := by
    funext i j k l ij ik il jk jl kl
    dsimp only [newShape,old,slope]
    rw [net_ray (by omega) more' growth]
    unfold line
    rw [parallel_difference (d' := d) (z' := z) (h' := h) (by omega) (by omega) more' more growth]
  change ∀ p : Fin 256, FullFour.checkPalette (netScore (newShape t) w g) (admit (newShape t)) p.val = true
  rw [eq,score]
  exact all t ht

end CH.CompromiseGeneric.PairMoment

/-- info: 'CH.CompromiseGeneric.PairMoment.parallel_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.PairMoment.parallel_eventually
