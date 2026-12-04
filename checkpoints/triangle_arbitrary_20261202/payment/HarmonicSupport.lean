import checkpoints.compromise_generic_20261201.cg_SeymourThree

namespace CH.TrianglePayment.Harmonic
open Finset CH.CompromiseSeven CH.CompromiseWeighted CH.CompromiseGeneric
open CH.CompromiseGeneric.MaxRoot CH.CompromiseGeneric.WeightedSeymour

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Exact column balance between entering marks and neutral marks gives the
weighted degree equation at every target, including unmarked targets. -/
theorem flat_of_columns (di : ∀ x y, A x y → ¬A y x) (p : V → ℝ)
    (balance : ∀ x, incomingMass (outN A) p x=incomingMass (neutral A) p x) (x : V) :
    p x+2*inWeight A p x+outWeight A p x=∑ y,p y := by
  classical
  let n := fun y => if y∈neutral A x then p y else 0
  have neu (y : V) : x∈neutral A y ↔ y∈neutral A x := by
    simp only [RowReplacement.neutral_iff]; grind
  have equal : inWeight A p x=∑ y,n y := by
    simpa only [incomingMass,sum_filter,mem_outN,inWeight,mass,inN,n,neu] using balance x
  have part (y : V) : (if y=x then p y else 0)+(if A y x then p y else 0)+
      (if A x y then p y else 0)+n y=p y := by
    by_cases same : y=x
    · subst y
      have loop : ¬A x x := fun h => di x x h h
      simp [n,RowReplacement.neutral_iff,loop]
    by_cases f : A y x
    · simp [n,same,RowReplacement.neutral_iff,f,di _ _ f]
    by_cases b : A x y <;> simp [n,same,RowReplacement.neutral_iff,f,b]
  have total := sum_congr (s₁:=(univ:Finset V)) rfl (fun y _ => part y)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte] at total
  simp only [inWeight,outWeight,mass,inN,outN,sum_filter] at equal ⊢
  linarith

omit [DecidableEq V] in
/-- Test the same column equation against any signed measure. -/
theorem test_balance (p z : V → ℝ)
    (flat : ∀ x, p x+2*inWeight A p x+outWeight A p x=∑ y,p y) :
    (∑ x,z x*p x)+2*(∑ x,z x*inWeight A p x)+(∑ x,z x*outWeight A p x)=
      (∑ x,z x)*(∑ y,p y) := by
  have row (x : V) : z x*p x+2*(z x*inWeight A p x)+z x*outWeight A p x=z x*(∑ y,p y) := by
    rw [←flat x]; ring
  simpa only [sum_add_distrib,←mul_sum,←sum_mul] using sum_congr (s₁:=(univ:Finset V)) rfl (fun x _ => row x)

/-- Three times the mass of arcs, less the total mass of distinct ordered pairs. -/
def excess (A : V → V → Prop) [DecidableRel A] (w : V → ℝ) : ℝ :=
  3*(∑ x,w x*outWeight A w x)+(∑ x,w x^2)-(∑ x,w x)^2

omit [DecidableEq V] in
theorem zero_excess (p : V → ℝ) (flat : ∀ x,p x+2*inWeight A p x+outWeight A p x=∑ y,p y) :
    excess A p=0 := by
  have h := test_balance p p flat
  have count : (∑ x,p x*outWeight A p x)=∑ x,p x*inWeight A p x := weighted_double_count A p p
  simp only [←sq] at h
  dsimp [excess]; linarith

omit [DecidableEq V] in
/-- The imbalance inside any cut is exactly the difference in arc excess
between its two complementary induced parts. The identity allows fractional
or signed cuts as well as restrictions to a subset of marks. -/
theorem complement_excess (p z : V → ℝ)
    (flat : ∀ x,p x+2*inWeight A p x+outWeight A p x=∑ y,p y) :
    excess A (fun x => p x-z x)-excess A z =
      ∑ x,z x*(inWeight A p x-outWeight A p x) := by
  have linear (x : V) : outWeight A (fun y => p y-z y) x=outWeight A p x-outWeight A z x := by
    simp only [outWeight,mass,sum_sub_distrib]
  have row (x : V) : (p x-z x)*outWeight A (fun y => p y-z y) x=
      p x*outWeight A p x+z x*outWeight A z x-p x*outWeight A z x-z x*outWeight A p x := by rw [linear]; ring
  have quad (x : V) : (p x-z x)^2=p x^2+z x^2-2*(z x*p x) := by ring
  have cross : (∑ x,p x*outWeight A z x)=∑ x,z x*inWeight A p x := weighted_double_count A p z
  have zero := zero_excess p flat
  have test := test_balance p z flat
  simp only [excess,row,quad,sum_sub_distrib,sum_add_distrib,←mul_sum,cross,mul_sub] at zero ⊢
  nlinarith only [zero,test]

omit [DecidableEq V] in
/-- Exact second-moment harmonic bound, for either arc direction and arbitrary
nonnegative row degrees with the indicated incidence identity. -/
theorem harmonic_product (w d : V → ℝ) (hw : ∀ x,0≤w x) (hd : ∀ x,0≤d x)
    (arcs : 3*(∑ x,w x*d x)+(∑ x,w x^2)=(∑ x,w x)^2) :
    3*(∑ x,w x)^2 ≤ (∑ x,w x/(d x+1))*((∑ x,w x)^2-(∑ x,w x^2)+3*∑ x,w x) := by
  have hh : (∑ x,w x)^2≤(∑ x,w x/(d x+1))*∑ x,w x*(d x+1) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => div_nonneg (hw x) (by linarith [hd x]))
      (fun x _ => mul_nonneg (hw x) (by linarith [hd x])) (fun x _ => by
        have den : d x+1≠0 := by linarith [hd x]
        apply le_of_eq
        field_simp)
  have coeff : (∑ x,w x)^2-(∑ x,w x^2)+3*(∑ x,w x)=3*∑ x,w x*(d x+1) := by
    simp only [mul_add,mul_one,sum_add_distrib]; linarith only [arcs]
  rw [coeff]
  linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤3 by norm_num), mul_left_comm (∑ x,w x/(d x+1)) 3 (∑ x,w x*(d x+1))]

omit [DecidableEq V] in
/-- The q=3 harmonic threshold on the entire marked support already follows
from column balance for every integral multiplicity, in both arc directions. -/
theorem harmonic_threshold (w d : V → ℝ) (hw : ∀ x,w x=0 ∨ 1≤w x) (hd : ∀ x,0≤d x)
    (arcs : 3*(∑ x,w x*d x)+(∑ x,w x^2)=(∑ x,w x)^2) (four : 4≤∑ x,w x) :
    3*(∑ x,w x)/((∑ x,w x)+2)≤∑ x,w x/(d x+1) ∧ 2≤∑ x,w x/(d x+1) := by
  let M := ∑ x,w x
  let H := ∑ x,w x/(d x+1)
  have nonneg (x : V) : 0≤w x := (hw x).elim (fun e => by rw [e]) (fun h => by linarith)
  have hH : 0≤H := sum_nonneg (fun x _ => div_nonneg (nonneg x) (by linarith [hd x]))
  have sqsum : M≤∑ x,w x^2 := sum_le_sum (fun x _ => by
    rcases hw x with z|h
    · simp [z]
    · nlinarith only [mul_nonneg (nonneg x) (sub_nonneg.mpr h)])
  have hh := harmonic_product w d nonneg hd arcs
  change 3*M^2≤H*(M^2-(∑ x,w x^2)+3*M) at hh
  have cap : M^2-(∑ x,w x^2)+3*M≤M*(M+2) := by nlinarith only [sqsum]
  have mp : 0<M := by change 4≤M at four; linarith
  have after : M*(3*M)≤M*(H*(M+2)) := by nlinarith only [hh,mul_le_mul_of_nonneg_left cap hH]
  have scaled := (mul_le_mul_iff_right₀ mp).mp after
  have h := (div_le_iff₀ (show 0<M+2 by linarith)).mpr scaled
  refine ⟨h,le_trans ?_ h⟩
  apply (le_div_iff₀ (by linarith : 0<M+2)).mpr
  change 4≤M at four; linarith

/-- For integer mark multiplicities the harmonic inequality on the whole
support holds in both directions directly from column balance. -/
theorem both_directions (di : ∀ x y,A x y → ¬A y x) (w : V → ℝ)
    (hw : ∀ x,w x=0 ∨ 1≤w x) (four : 4≤∑ x,w x)
    (balance : ∀ x,incomingMass (outN A) w x=incomingMass (neutral A) w x) :
    2≤(∑ x,w x/(inWeight A w x+1)) ∧ 2≤(∑ x,w x/(outWeight A w x+1)) := by
  have nn (x : V) : 0≤w x := (hw x).elim (fun h => by rw [h]) (fun h => by linarith)
  have arc : 3*(∑ x,w x*outWeight A w x)+(∑ x,w x^2)=(∑ x,w x)^2 := by
    have h := zero_excess w (flat_of_columns di w balance); simpa [excess,sub_eq_zero] using h
  have swap : (∑ x,w x*outWeight A w x)=∑ x,w x*inWeight A w x := weighted_double_count A w w
  exact ⟨(harmonic_threshold w _ hw (fun x => weight_nonneg w nn (inN A x)) (swap ▸ arc) four).2,
    (harmonic_threshold w _ hw (fun x => weight_nonneg w nn (outN A x)) arc four).2⟩

end CH.TrianglePayment.Harmonic

/-- info: 'CH.TrianglePayment.Harmonic.complement_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Harmonic.complement_excess

/-- info: 'CH.TrianglePayment.Harmonic.harmonic_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Harmonic.harmonic_threshold

/-- info: 'CH.TrianglePayment.Harmonic.both_directions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Harmonic.both_directions
