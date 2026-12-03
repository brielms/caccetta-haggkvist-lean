import checkpoints.compromise_generic_20261201.cg_TagPopulation

namespace CH.CompromiseGeneric.Tagged
open PairMoment (Gram)

/-- Integer barycentric coordinates on a line of frame sizes. No division is needed to interpolate between two integral degrees. -/
structure FrameLine (s t u : Frame) (scale k : ℤ) : Prop where
  degree : scale*(u.d:ℤ)=(scale-k)*s.d+k*t.d
  ceiling : scale*(u.h:ℤ)=(scale-k)*s.h+k*t.h
  neutrals : scale*(u.z:ℤ)=(scale-k)*s.z+k*t.z
  widthT : t.z<t.d ↔ s.z<s.d
  widthU : u.z<u.d ↔ s.z<s.d
  pos : 0<s.h ∧ 0<t.h ∧ 0<u.h
  room : 3≤s.pop ∧ 3≤t.pop ∧ 3≤u.pop

theorem budget_transport {s t : Frame} (same : t.z<t.d ↔ s.z<s.d) (flag : Triple) (w : Weights) (i : ℕ) :
    budget t flag w i=budget s flag w i := by simp [budget,active,same]

theorem rate_transport {s t : Frame} (same : t.z<t.d ↔ s.z<s.d) (flag : Triple) (w : Weights) (e : Extension) :
    rate t flag w e=rate s flag w e := by simp only [rate,budget_transport same]

theorem FrameLine.bias_eq {s t u : Frame} {scale k : ℤ} (L : FrameLine s t u scale k) (flag : Triple) (w : Weights) :
    scale*bias u flag w=(scale-k)*bias s flag w+k*bias t flag w := by
  have ht (f : Frame) (pos : 0<f.h) :
      ((if rich flag.u then f.h else f.h-1:ℕ):ℤ)=(f.h:ℤ)-(if rich flag.u then 0 else 1) := by
    by_cases r : rich flag.u=true <;> simp [r]
    omega
  simp only [bias,ht _ L.pos.1,ht _ L.pos.2.1,ht _ L.pos.2.2,
    budget_transport L.widthT,budget_transport L.widthU]
  linear_combination -w.sizeA*L.degree - w.sizeZ*L.neutrals - w.sizeP*L.ceiling -
    w.outEq*L.degree - inWeight flag w*L.ceiling - 3*budget s flag w 0*L.neutrals -
    3*budget s flag w 1*(L.neutrals+L.ceiling-L.degree)

theorem FrameLine.extensions {s t u : Frame} {scale k : ℤ} (L : FrameLine s t u scale k) :
    scale*((u.pop-3:ℕ):ℤ)=(scale-k)*((s.pop-3:ℕ):ℤ)+k*((t.pop-3:ℕ):ℤ) := by
  rw [Nat.cast_sub L.room.1,Nat.cast_sub L.room.2.1,Nat.cast_sub L.room.2.2]
  simp only [Frame.pop,Nat.cast_add]
  linear_combination L.degree+L.ceiling+L.neutrals

theorem FrameLine.point_eq {V : Type*} {s t u : Frame} {scale k : ℤ} (L : FrameLine s t u scale k)
    (w : ℕ → Weights) (g : Gram) (col : V → ℕ) (m : V → V → ℕ) (v a b c : V) :
    scale*point u w g 0 col m v a b c=(scale-k)*point s w g 0 col m v a b c+
    k*point t w g 0 col m v a b c := by
  let flag := triple col m a b c
  let wt := w (key flag)
  let rateV := rate s flag wt (extension col m a b c v)
  let p := pKey (col b) (col c) (m b c)
  let code := fun x => xKey (col x) (m b x) (m c x)
  simp only [point,affine,square,Nat.cast_zero,zero_mul,add_zero,rate_transport L.widthT,rate_transport L.widthU]
  linear_combination L.bias_eq flag wt + (rateV-2*g p (code a) (code v))*L.extensions

theorem sum4_linear {V : Type*} (f g h : V → V → V → V → ℤ) (scale k : ℤ)
    (eq : ∀ v u x y, scale*h v u x y=(scale-k)*f v u x y+k*g v u x y) (a b c d : V) :
    scale*sum4 h a b c d=(scale-k)*sum4 f a b c d+k*sum4 g a b c d := by
  simp only [sum4,mul_add,eq]
  abel

theorem FrameLine.score_eq {s t u : Frame} {scale k : ℤ} (L : FrameLine s t u scale k) (w : ℕ → Weights) (g : Gram)
    (a b c d ab ac ad bc bd cd : ℕ) :
    scale*score u w g 0 a b c d ab ac ad bc bd cd=(scale-k)*score s w g 0 a b c d ab ac ad bc bd cd+
    k*score t w g 0 a b c d ab ac ad bc bd cd := by
  apply sum4_linear
  exact L.point_eq w g _ _

theorem same_legal {s t : Frame} (row : t.z<t.d ↔ s.z<s.d) (other : t.z+t.h<2*t.d ↔ s.z+s.h<2*s.d)
    (a b c d ab ac ad bc bd cd : ℕ) :
    legal t true a b c d ab ac ad bc bd cd=legal s true a b c d ab ac ad bc bd cd := by
  have width : t.d+t.z<2*t.d ↔ s.d+s.z<2*s.d := by omega
  have eq : localPair t true=localPair s true := by
    funext col m i j
    simp only [localPair,sameDense,Bool.true_or,Bool.true_and,Bool.and_true,width,other]
  simp only [legal,eq]

/-- The same tagged certificate works throughout an interval if both endpoint
scores are positive, and on a forward ray if all slopes are nonnegative. -/
theorem FrameLine.propagate {s t u : Frame} {scale k : ℤ} (L : FrameLine s t u scale k)
    (den : 0<scale) (forward : 0≤k) (w : ℕ → Weights) (g : Gram)
    (a b c d ab ac ad bc bd cd : ℕ) :
    let val := fun x => score x w g 0 a b c d ab ac ad bc bd cd
    0<val s → ((k≤scale ∧ 0<val t) ∨ val s≤val t) → 0<val u := by
  let val := fun x => score x w g 0 a b c d ab ac ad bc bd cd
  change 0<val s → ((k≤scale ∧ 0<val t) ∨ val s≤val t) → 0<val u
  have line : scale*val u=(scale-k)*val s+k*val t := L.score_eq w g a b c d ab ac ad bc bd cd
  intro positive toward
  by_contra! nonpos
  have upper := mul_nonpos_of_nonneg_of_nonpos den.le nonpos
  rcases toward with ⟨within,last⟩|growth
  · have left := mul_le_mul_of_nonneg_left (show 1≤val s by omega) (sub_nonneg.mpr within)
    have right := mul_le_mul_of_nonneg_left (show 1≤val t by omega) forward
    linarith only [left,right,upper,line,den]
  · have slope := mul_le_mul_of_nonneg_left growth forward
    have base := mul_pos den positive
    linarith only [slope,base,upper,line]

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.FrameLine.score_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.FrameLine.score_eq