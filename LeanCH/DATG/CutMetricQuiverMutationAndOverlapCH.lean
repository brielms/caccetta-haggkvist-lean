import LeanCH.DATG.BallPinTowerTwoOrbitAndCapacityCH

/-!
# Discounted returns, quiver signs and row overlap

Pillars 42–44. All graph games use the binary diagonal and the cutoff convention
of Core. Distances charge gates, including the final gate and excluding the root.
Flow rates are real, with extended nonnegative reals used for the cut infimum.

The quiver arguments distinguish principal matrix mutation from the geometric
projection data used in counting wall crossings. A separate argument uses
tropical changes of seed and two small forward balls. The overlap criterion uses a
minimum-weight circuit after contracting private paths of an induced failure.
-/

open Finset

namespace DATG.Capstone.Discounted

open scoped Classical
noncomputable section

variable {n q : ℕ} {D : OrientedDigraph n} {a p w : Fin n → ℝ} {r : Fin n} {L k : ℝ}

abbrev Site (n : ℕ) := Fin n × Bool

/-- A split walk starts at the root exit and pays only for gates. -/
inductive Reach (D : OrientedDigraph n) (a : Fin n → ℝ) (r : Fin n) :
    Site n → ℝ → Prop
  | start : Reach D a r (r,true) 0
  | transit {x y c} : Reach D a r (x,true) c → D.adj x y = true → y ≠ r →
      Reach D a r (y,false) c
  | gate {x c} : Reach D a r (x,false) c → x ≠ r → Reach D a r (x,true) (c + a x)

def Lower (D : OrientedDigraph n) (a : Fin n → ℝ) (r : Fin n) (L : ℝ) :=
  ∀ x ∈ D.inNbrs r, ∀ c, Reach D a r (x,true) c → L ≤ c

def returnLength (D : OrientedDigraph n) (a : Fin n → ℝ) (r : Fin n) :=
  sInf {c | ∃ x ∈ D.inNbrs r, Reach D a r (x,true) c}

def CycleCover (q : ℕ) (D : OrientedDigraph n) (a : Fin n → ℝ) :=
  ∀ r, ∀ x ∈ D.inNbrs r, ∀ c, Reach D a r (x,true) c → (q : ℝ) + 1 ≤ a r + c

structure Quasimetric (h : Site n → Site n → ℝ) : Prop where
  diag : ∀ x, h x x = 0
  nonneg : ∀ x y, 0 ≤ h x y
  tri : ∀ x y z, h x z ≤ h x y + h y z

def CutCoordinate (f : Site n → ℝ) (x y : Site n) := max (f y - f x) 0

structure Feasible (D : OrientedDigraph n) (a : Fin n → ℝ) (r : Fin n)
    (h : Site n → Site n → ℝ) (L : ℝ) : Prop where
  gate : ∀ x, x ≠ r → h (x,false) (x,true) ≤ a x
  transit : ∀ x y, D.adj x y = true → y ≠ r → h (x,true) (y,false) ≤ 0
  target : ∀ x ∈ D.inNbrs r, L ≤ h (r,true) (x,true)

theorem cutCoordinate_quasimetric (f : Site n → ℝ) : Quasimetric (CutCoordinate f) := by
  refine ⟨fun x => by simp [CutCoordinate],fun _ _ => le_max_right _ _,fun x y z => ?_⟩
  unfold CutCoordinate
  exact max_le (by linarith [le_max_left (f y - f x) 0,le_max_left (f z - f y) 0])
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem feasible_lower {h : Site n → Site n → ℝ} (hm : Quasimetric h)
    (hf : Feasible D a r h L) : Lower D a r L := by
  have cost {v c} (hv : Reach D a r v c) : h (r,true) v ≤ c := by
    induction hv with
    | start => exact (hm.diag _).le
    | @transit x y c _ e ne ih =>
      exact (hm.tri _ (x,true) _).trans ((add_le_add ih (hf.transit x y e ne)).trans_eq
        (add_zero c))
    | gate _ ne ih => exact (hm.tri _ _ _).trans (add_le_add ih (hf.gate _ ne))
  exact fun x hx _ p => (hf.target x hx).trans (cost p)

private lemma positive (ha : ∀ x, 0 ≤ a x) {v c} (h : Reach D a r v c) : 0 ≤ c := by
  induction h with
  | start => exact le_rfl
  | transit _ _ _ ih => exact ih
  | gate _ _ ih => exact add_nonneg ih (ha _)

/-- Capping also gives a distance at inaccessible sites. -/
theorem attain (ha : ∀ x, 0 ≤ a x) (hl : 0 ≤ L) (h : Lower D a r L) :
    ∃ f : Site n → ℝ, Feasible D a r (CutCoordinate f) L := by
  let S (v : Site n) := {c : ℝ | c = L ∨ Reach D a r v c}
  let f v := sInf (S v)
  have ne (v) : (S v).Nonempty := ⟨L,.inl rfl⟩
  have b (v) : BddBelow (S v) :=
    ⟨0,fun _ hc => hc.elim (fun e => e.symm ▸ hl) (positive ha)⟩
  have cap (v) : f v ≤ L := csInf_le (b v) (.inl rfl)
  have le (v c) (hc : Reach D a r v c) : f v ≤ c := csInf_le (b v) (.inr hc)
  refine ⟨f,fun x hx => max_le ?_ (ha x),fun x y e hy =>
    max_le (sub_nonpos.mpr ?_) le_rfl,fun x hx => ?_⟩
  · rw [sub_le_comm]
    refine le_csInf (ne _) (fun c hc => ?_)
    rcases hc with rfl | hc
    · linarith [cap (x,true),ha x]
    exact sub_le_iff_le_add.mpr (le _ _ (.gate hc hx))
  · refine le_csInf (ne _) fun c hc => ?_
    exact hc.elim (fun e => e.symm ▸ cap _) fun a => le _ _ (.transit a e hy)
  · have low : L ≤ f (x,true) :=
      le_csInf (ne _) (fun c hc => hc.elim (fun e => e.ge) (h x hx c))
    exact le_max_of_le_left (by linarith [le _ _ .start])

/-- Formula (23) holds in every intermediate family containing the cut coordinates. -/
theorem relaxation (ha : ∀ x, 0 ≤ a x)
    (existsReturn : ∃ c, ∃ x ∈ D.inNbrs r, Reach D a r (x,true) c)
    (K : Set (Site n → Site n → ℝ)) (cuts : ∀ f, CutCoordinate f ∈ K)
    (qm : ∀ h ∈ K, Quasimetric h) :
    IsGreatest {L | ∃ h ∈ K, Feasible D a r h L} (returnLength D a r) := by
  let S := {c | ∃ x ∈ D.inNbrs r, Reach D a r (x,true) c}
  have b : ∀ c ∈ S, 0 ≤ c := fun _ ⟨_,_,hc⟩ => positive ha hc
  have lo : Lower D a r (returnLength D a r) :=
    fun x hx _ hc => csInf_le (show BddBelow S from ⟨0,fun c => b c⟩) ⟨x,hx,hc⟩
  obtain ⟨f,hf⟩ := attain ha (le_csInf (show S.Nonempty from existsReturn) b) lo
  refine ⟨⟨_,cuts f,hf⟩,?_⟩
  rintro L ⟨h,hk,hh⟩
  exact le_csInf (show S.Nonempty from existsReturn)
    fun _ ⟨x,hx,hc⟩ => feasible_lower (qm h hk) hh x hx _ hc

theorem cover_lower (h : CycleCover q D a) (ha : ∀ x, a x ≤ 1) (r) :
    Lower D a r q := fun x hx c p => by linarith [h r x hx c p,ha r]

/-- Conservation is tested against arbitrary functions on the split sites. -/
structure Routing (D : OrientedDigraph n) (p : Fin n → ℝ) (r : Fin n) (k : ℝ) where
  gate : Fin n → ℝ
  transit : Fin n → Fin n → ℝ
  gate_nonneg : ∀ z, 0 ≤ gate z
  transit_nonneg : ∀ x y, 0 ≤ transit x y
  root : gate r = 0
  free : ∀ x y, transit x y ≠ 0 → D.adj x y = true ∧ y ≠ r
  balance : ∀ f : Site n → ℝ,
    (∑ z, gate z * (f (z,true) - f (z,false))) +
      (∑ x, ∑ y, transit x y * (f (y,false) - f (x,true))) =
    k * ∑ x ∈ D.inNbrs r, p x * (f (x,true) - f (r,true))

def Concurrent (D : OrientedDigraph n) (a p : Fin n → ℝ) (r : Fin n) (k : ℝ) :=
  ∃ F : Routing D p r k, ∀ z, a z * F.gate z ≤ p z

theorem Routing.cost (F : Routing D p r k) (ha : ∀ x, 0 ≤ a x)
    (hp : ∀ x, 0 ≤ p x) (hk : 0 ≤ k) (hl : 0 ≤ L) (h : Lower D a r L) :
    L * k * (∑ x ∈ D.inNbrs r, p x) ≤ ∑ z, a z * F.gate z := by
  rcases hl.eq_or_lt with h0 | hpos
  · rw [← h0,zero_mul,zero_mul]
    exact sum_nonneg fun z _ => mul_nonneg (ha z) (F.gate_nonneg z)
  obtain ⟨f,hf⟩ := attain ha hpos.le h
  have gate : (∑ z, F.gate z * (f (z,true) - f (z,false))) ≤ ∑ z, a z * F.gate z := by
    refine sum_le_sum fun z _ => ?_
    rw [mul_comm (a z)]
    by_cases e : z = r
    · simp [e,F.root]
    exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hf.gate z e)) (F.gate_nonneg z)
  have tr : (∑ x, ∑ y, F.transit x y * (f (y,false) - f (x,true))) ≤ 0 := by
    refine sum_nonpos fun x _ => sum_nonpos fun y _ => ?_
    by_cases hxy : F.transit x y = 0
    · simp [hxy]
    obtain ⟨e,hy⟩ := F.free x y hxy
    exact mul_nonpos_of_nonneg_of_nonpos (F.transit_nonneg _ _)
      ((le_max_left _ _).trans (hf.transit x y e hy))
  have b : L * (∑ x ∈ D.inNbrs r, p x) ≤ ∑ x ∈ D.inNbrs r,
      p x * (f (x,true) - f (r,true)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hp x)
    exact (le_max_iff.mp (hf.target x hx)).resolve_right (not_le.mpr hpos)
  have m := mul_le_mul_of_nonneg_left b hk
  rw [← F.balance] at m
  linarith only [m,gate,tr]

theorem charged_bound (ha : ∀ x, 0 ≤ a x) (hp : PathProbability p)
    (hk : 0 ≤ k) (hl : 0 ≤ L) (h : Lower D a r L) (hc : Concurrent D a p r k) :
    L * k * (∑ x ∈ D.inNbrs r, p x) ≤ 1 - p r := by
  obtain ⟨F,cap⟩ := hc
  apply (F.cost ha hp.1 hk hl h).trans
  rw [← hp.2,← add_sum_erase _ _ (mem_univ r),F.root,mul_zero,zero_add,
    ← add_sum_erase _ p (mem_univ r),add_sub_cancel_left]
  exact sum_le_sum fun z _ => cap z

theorem quantitative (ha : ∀ x, 0 ≤ a x) (hp : PathProbability p)
    (hk : 0 < k) (hl : 0 < L) (h : Lower D a r L) (hc : Concurrent D a p r k) (q : ℕ) :
    binaryColumnLoad q D p r ≤ p r + q * (1 - p r) / (L*k) := by
  rw [binaryColumnLoad,mul_div_assoc]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (le_div_iff₀' (mul_pos hl hk)).mpr (charged_bound ha hp hk.le hl.le h hc)

theorem product_weightedCH (ha : ∀ x, 0 ≤ a x) (hp : PathProbability p)
    (test : ∀ r, 0 < ∑ x ∈ D.inNbrs r, p x →
      ∃ L k : ℝ, 0 ≤ L ∧ 0 ≤ k ∧ Lower D a r L ∧ Concurrent D a p r k ∧ q ≤ L*k) :
    WeightedBinaryCH q D := by
  apply hasCHDualCert_implies_weightedBinaryCH
  refine ⟨p,hp.1,hp.2,fun r => ?_⟩
  rcases (sum_nonneg (s := D.inNbrs r) fun i _ => hp.1 i).eq_or_lt with he | he
  · rw [← he,mul_zero,add_zero]
    exact (single_le_sum (fun i _ => hp.1 i) (mem_univ r)).trans_eq hp.2
  obtain ⟨l,k,hl,hk,h,hc,hb⟩ := test r he
  linarith only [charged_bound ha hp hk hl h hc,mul_le_mul_of_nonneg_right hb he.le]

theorem unit_weightedCH (ha : ∀ x, 0 ≤ a x) (hu : ∀ x, a x ≤ 1) (hp : PathProbability p)
    (h : CycleCover q D a) (hc : ∀ r, Concurrent D a p r 1) : WeightedBinaryCH q D :=
  product_weightedCH ha hp fun r _ => ⟨q,1,Nat.cast_nonneg _,zero_le_one,
    cover_lower h hu r,hc r,by simp⟩

def Shared (D : OrientedDigraph n) (a p w : Fin n → ℝ) :=
  ∃ F : ∀ r, Routing D p r (w r), ∀ z, a z * (∑ r, (F r).gate z) ≤ p z * (1 - w z)

def Routing.scale (F : Routing D p r 1) (t : ℝ) (ht : 0 ≤ t) : Routing D p r t where
  gate z := t * F.gate z
  transit x y := t * F.transit x y
  gate_nonneg _ := mul_nonneg ht (F.gate_nonneg _)
  transit_nonneg _ _ := mul_nonneg ht (F.transit_nonneg _ _)
  root := by simp [F.root]
  free x y h := F.free x y (right_ne_zero_of_mul h)
  balance f := by
    simpa only [mul_assoc,← Finset.mul_sum,← mul_add,one_mul] using
      congrArg (t * ·) (F.balance f)

theorem universal_shared (ha : ∀ z, 0 ≤ a z) (hp : PathProbability p) :
    (∀ w, PathProbability w → Shared D a p w) ↔ ∀ r, Concurrent D a p r 1 := by
  constructor
  · intro h r
    let w (i : Fin n) : ℝ := if i = r then 1 else 0
    obtain ⟨F,b⟩ := h w ⟨fun i => by unfold w; split <;> simp,by simp [w]⟩
    suffices Concurrent D a p r (w r) by simpa [w] using this
    refine ⟨F r,fun z => ?_⟩
    apply (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => (F i).gate z)
      (fun i _ => (F i).gate_nonneg z) (mem_univ r)) (ha z)).trans
    exact (b z).trans (mul_le_of_le_one_right (hp.1 z) (by unfold w; split <;> simp))
  intro h w hw
  choose F hF using h
  refine ⟨fun r => (F r).scale (w r) (hw.1 r),fun z => ?_⟩
  change a z * (∑ r, w r * (F r).gate z) ≤ _
  rw [← add_sum_erase _ _ (mem_univ z),(F z).root,mul_zero,zero_add,
    show 1 - w z = ∑ i ∈ univ.erase z, w i from by rw [sum_erase_eq_sub (mem_univ z),hw.2],
    Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun r _ => by
    simpa only [mul_left_comm,mul_comm,mul_assoc] using
      mul_le_mul_of_nonneg_left (hF r z) (hw.1 r)

theorem shared_at_input (ha : ∀ x, 0 ≤ a x) (hu : ∀ x, a x ≤ 1) (hp : PathProbability p)
    (hw : PathProbability w) (h : CycleCover q D a) (hs : Shared D a p w) :
    (∑ x, p x * binaryRowScore q D w x) ≤ 1 := by
  obtain ⟨F,b⟩ := hs
  have l := sum_le_sum (s := univ) fun r _ =>
    (F r).cost ha hp.1 (hw.1 r) (Nat.cast_nonneg q) (cover_lower h hu r)
  rw [sum_comm (f := fun r z => a z * (F r).gate z)] at l
  simp_rw [← Finset.mul_sum] at l
  have u := l.trans (sum_le_sum fun z _ => b z)
  unfold binaryRowScore
  rw [binary_score_pairing]
  simp only [add_mul,sum_add_distrib,mul_sub,mul_one,sum_sub_distrib,hp.2] at u ⊢
  have eq (z) : ((q : ℝ) * ∑ x ∈ D.inNbrs z, p x) * w z =
      q * w z * ∑ x ∈ D.inNbrs z, p x := by ring
  simp_rw [eq]
  linarith only [u]

end
end DATG.Capstone.Discounted

namespace DATG.Capstone.Discounted

open scoped Classical
noncomputable section

section FlowCut
variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
  (s t : E → V) (c : E → ℝ) (u v : I → V) (b : I → ℝ)

def PriceBound (f : V → ℝ) : Prop :=
  (∑ i, b i * (f (v i) - f (u i))) ≤ ∑ e, c e * max (f (t e) - f (s e)) 0

private lemma lift_binary
    (cuts : ∀ f : V → ℝ, (∀ x, f x = 0 ∨ f x = 1) → PriceBound s t c u v b f)
    (S : Finset ℝ) (f : V → ℝ) (hf : ∀ x, f x ∈ S) : PriceBound s t c u v b f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases h : ∀ x y, f x = f y
    · unfold PriceBound
      simp only [show ∀ x y, f x - f y = 0 from fun x y => sub_eq_zero.mpr (h x y),
        max_self,mul_zero,sum_const_zero,le_refl]
    push Not at h
    obtain ⟨x,y,ne⟩ := h
    let M := S.max' ⟨f x,hf x⟩
    have hm : M ∈ S := max'_mem _ _
    have he : (S.erase M).Nonempty := by
      by_cases e : f x = M
      · exact ⟨_,mem_erase.mpr ⟨fun k => ne (e.trans k.symm),hf y⟩⟩
      exact ⟨_,mem_erase.mpr ⟨e,hf x⟩⟩
    let m := (S.erase M).max' he
    have ma : m ∈ S.erase M := max'_mem _ _
    have l : m ≤ M := le_max' _ _ (mem_erase.mp ma).2
    let g z := if f z = M then m else f z
    let a z : ℝ := if f z = M then 1 else 0
    have bound (z) (hz : f z ≠ M) : f z ≤ m := le_max' _ _ (mem_erase.mpr ⟨hz,hf z⟩)
    have sub (z) : g z ∈ S.erase M := by
      unfold g; split
      · exact ma
      next e => exact mem_erase.mpr ⟨e,hf z⟩
    have eq (z w) : f z - f w = (g z - g w) + (M-m) * (a z - a w) := by
      unfold g a
      split_ifs <;> linarith
    have pos (z w) : max (f z - f w) 0 =
        max (g z - g w) 0 + (M-m) * max (a z - a w) 0 := by
      by_cases ez : f z = M <;> by_cases ew : f w = M
      · simp [a,g,ez,ew]
      · have h := bound w ew
        simp [a,g,ez,ew,max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr
          (h.trans l))]
      · have h := bound z ez
        simp [a,g,ez,ew,max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr
          (h.trans l))]
      simp [a,g,ez,ew]
    have h1 := ih _ (erase_ssubset hm) g sub
    have h2 := mul_le_mul_of_nonneg_left (cuts a (fun z => by unfold a; split <;> simp)) (sub_nonneg.mpr l)
    unfold PriceBound at h1 ⊢
    have eqb (i) := eq (v i) (u i)
    simp_rw [pos,eqb,mul_add,mul_left_comm _ (M-m),sum_add_distrib,← Finset.mul_sum]
    exact add_le_add h1 h2

/-- Finite real-capacity flow/cut duality. The separation argument is applied
to a compact box of edge flows. No integrality of capacities is required. -/
theorem finite_flow_cut (hc : ∀ e, 0 ≤ c e)
    (cuts : ∀ f : V → ℝ, (∀ x, f x = 0 ∨ f x = 1) → PriceBound s t c u v b f) :
    ∃ g : E → ℝ, (∀ e, 0 ≤ g e) ∧ (∀ e, g e ≤ c e) ∧
      ∀ f : V → ℝ, (∑ e, g e * (f (t e) - f (s e))) =
        ∑ i, b i * (f (v i) - f (u i)) := by
  let d (x y : V) : V → ℝ := Pi.single y (1 : ℝ) - Pi.single x 1
  let A (g : E → ℝ) := ∑ e, g e • d (s e) (t e)
  let B := ∑ i, b i • d (u i) (v i)
  let K := A '' Set.Icc 0 c
  have mem : B ∈ K := by
    by_contra nn
    have cv : Convex ℝ K := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
      refine ⟨_,convex_Icc (𝕜 := ℝ) (0 : E → ℝ) c hx hy ha hb hab,?_⟩
      simp only [A,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,sum_add_distrib,
        Finset.smul_sum]
    have cl : IsClosed K := (isCompact_Icc.image (show Continuous A by unfold A; fun_prop)).isClosed
    obtain ⟨l,_,lt,sep⟩ := geometric_hahn_banach_point_closed cv cl nn
    let f (x) := -l (Pi.single x 1)
    let g (e) := if f (s e) ≤ f (t e) then c e else 0
    have hg : g ∈ Set.Icc 0 c := by
      constructor <;> intro e <;> simp only [g,Pi.zero_apply] <;> split <;> simp [hc]
    have a := lt.trans (sep _ ⟨g,hg,rfl⟩)
    have ed (x y) : l (d x y) = -(f y - f x) := by simp [d,f,sub_eq_add_neg,add_comm]
    have ge (e) : g e * (f (t e) - f (s e)) = c e * max (f (t e) - f (s e)) 0 := by
      unfold g; split
      next h => rw [max_eq_left (sub_nonneg.mpr h)]
      next h => rw [max_eq_right (sub_nonpos.mpr (not_le.mp h).le),zero_mul,mul_zero]
    simp only [A,B,map_sum,map_smul,smul_eq_mul,ed,mul_neg,ge,sum_neg_distrib,neg_lt_neg_iff] at a
    exact a.not_ge (lift_binary s t c u v b cuts (univ.image f) f
      fun x => mem_image_of_mem _ (mem_univ x))
  obtain ⟨g,hg,eq⟩ := mem
  refine ⟨g,hg.1,hg.2,fun f => ?_⟩
  have e := congrArg (fun z : V → ℝ => dotProduct z f) eq
  simpa only [A,B,d,sum_dotProduct,smul_dotProduct,smul_eq_mul,sub_dotProduct,
    single_dotProduct,one_mul] using e

end FlowCut

end
end DATG.Capstone.Discounted

namespace DATG.Capstone.Discounted

open scoped Classical
noncomputable section

variable {n q : ℕ} {D : OrientedDigraph n} {a p w : Fin n → ℝ} {r : Fin n} {L k : ℝ}

/-- A shore is encoded by zero on the source side and one on the far side.
Free transit arcs and zero-price gates must not leave the source side. -/
structure Shore (D : OrientedDigraph n) (a : Fin n → ℝ) (r : Fin n) (f : Site n → ℝ) : Prop where
  binary : ∀ v, f v = 0 ∨ f v = 1
  root : f (r,true) = 0
  transit : ∀ x y, D.adj x y = true → y ≠ r → f (y,false) ≤ f (x,true)
  gate : ∀ z, a z = 0 → f (z,true) ≤ f (z,false)

def demand (D : OrientedDigraph n) (p : Fin n → ℝ) (r : Fin n) (f : Site n → ℝ) :=
  ∑ x ∈ D.inNbrs r, p x * f (x,true)

def capacity (a p : Fin n → ℝ) (f : Site n → ℝ) :=
  ∑ z, (p z / a z) * max (f (z,true) - f (z,false)) 0

def Cuts (D : OrientedDigraph n) (a p : Fin n → ℝ) (r : Fin n) (k : ℝ) :=
  ∀ f, Shore D a r f → k * demand D p r f ≤ capacity a p f

/-- Formula (25), including the empty infimum for unbounded concurrency. -/
def kappa (D : OrientedDigraph n) (a p : Fin n → ℝ) (r : Fin n) : ENNReal :=
  sInf {v | ∃ f, Shore D a r f ∧ 0 < demand D p r f ∧
    v = ENNReal.ofReal (capacity a p f / demand D p r f)}

theorem kappa_iff (ha : ∀ z, 0 ≤ a z) (hp : ∀ z, 0 ≤ p z) (hk : 0 ≤ k) :
    ENNReal.ofReal k ≤ kappa D a p r ↔ Cuts D a p r k := by
  have nn (f) : 0 ≤ capacity a p f := sum_nonneg fun z _ =>
    mul_nonneg (div_nonneg (hp z) (ha z)) (le_max_right _ _)
  constructor
  · intro h f hf
    by_cases he : 0 < demand D p r f
    · have b := h.trans (sInf_le (show ENNReal.ofReal (capacity a p f / demand D p r f) ∈
        {v | ∃ g, Shore D a r g ∧ 0 < demand D p r g ∧
          v = ENNReal.ofReal (capacity a p g / demand D p r g)} from ⟨f,hf,he,rfl⟩))
      exact (le_div_iff₀ he).mp ((ENNReal.ofReal_le_ofReal_iff
        (div_nonneg (nn f) he.le)).mp b)
    exact (mul_nonpos_of_nonneg_of_nonpos hk (not_lt.mp he)).trans (nn f)
  intro h
  apply le_sInf
  rintro _ ⟨f,hf,he,rfl⟩
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ he).mpr (h f hf))

theorem Concurrent.cuts (hc : Concurrent D a p r k) (ha : ∀ z, 0 ≤ a z)
    (_hp : ∀ z, 0 ≤ p z) : Cuts D a p r k := by
  obtain ⟨F,hF⟩ := hc
  intro f hf
  have e := F.balance f
  simp only [hf.root,sub_zero] at e
  unfold demand
  rw [← e]
  apply add_le_of_le_of_nonpos
  · refine sum_le_sum fun z _ => ?_
    rcases (ha z).eq_or_lt with h | h
    · rw [← h,div_zero,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (F.gate_nonneg z) (sub_nonpos.mpr (hf.gate z h.symm))
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (F.gate_nonneg z)).trans
      (mul_le_mul_of_nonneg_right ((le_div_iff₀' h).mpr (hF z)) (le_max_right _ _))
  refine sum_nonpos fun x _ => sum_nonpos fun y _ => ?_
  by_cases h : F.transit x y = 0
  · simp [h]
  obtain ⟨a,b⟩ := F.free x y h
  exact mul_nonpos_of_nonneg_of_nonpos (F.transit_nonneg _ _) (sub_nonpos.mpr (hf.transit _ _ a b))

private abbrev Edge (n : ℕ) := Fin n ⊕ (Fin n × Fin n)
private def tail : Edge n → Site n
  | .inl z => (z,false)
  | .inr e => (e.1,true)
private def head : Edge n → Site n
  | .inl z => (z,true)
  | .inr e => (e.2,false)

private def cap (D : OrientedDigraph n) (a p : Fin n → ℝ) (r : Fin n) (M : ℝ) :
    Edge n → ℝ
  | .inl z => if z = r then 0 else if a z = 0 then M else p z / a z
  | .inr e => if D.adj e.1 e.2 = true ∧ e.2 ≠ r then M else 0

private lemma cut_lift (ha : ∀ z, 0 ≤ a z) (hp : ∀ z, 0 ≤ p z) (hk : 0 ≤ k)
    (h : Cuts D a p r k) (f : Site n → ℝ) (bin : ∀ v, f v = 0 ∨ f v = 1) :
    PriceBound tail head (cap D a p r (k * ∑ x ∈ D.inNbrs r, p x))
      (fun _ => (r,true)) (fun x => (x,true))
      (fun x => if x ∈ D.inNbrs r then k * p x else 0) f := by
  let M := k * ∑ x ∈ D.inNbrs r, p x
  let C := cap D a p r M
  have hm : 0 ≤ M := mul_nonneg hk (sum_nonneg fun x _ => hp x)
  have nn (e) : 0 ≤ C e := by
    cases e <;> simp only [C,cap] <;> split_ifs <;> first
      | exact le_rfl
      | exact hm
      | exact div_nonneg (hp _) (ha _)
  let d (e) := max (f (head e) - f (tail e)) 0
  have pos (e) (_ : e ∈ univ) : 0 ≤ C e * d e := mul_nonneg (nn e) (le_max_right _ _)
  unfold PriceBound
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,mul_assoc,← Finset.mul_sum]
  by_cases high : M ≤ ∑ e, C e * d e
  · apply le_trans _ high
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
      mul_le_of_le_one_right (hp x) ?_) hk
    rcases bin (x,true) with a | a <;> rcases bin (r,true) with b | b <;> simp [a,b]
  have safe (e) (eq : C e = M) : f (head e) ≤ f (tail e) := by
    by_contra! bad
    have l := single_le_sum pos (mem_univ e)
    have a : d e = 1 := by
      unfold d
      rcases bin (head e) with a | a <;> rcases bin (tail e) with b | b
      · rw [a,b] at bad; exact (lt_irrefl _ bad).elim
      · rw [a,b] at bad; exact (zero_le_one.not_gt bad).elim
      · simp [a,b]
      · rw [a,b] at bad; exact (lt_irrefl _ bad).elim
    rw [eq,a,mul_one] at l
    exact high l
  rcases bin (r,true) with hr | hr
  · have hf : Shore D a r f := by
      refine ⟨bin,hr,fun x y e ne => safe (.inr (x,y)) (by simp [C,cap,e,ne]),fun z hz => ?_⟩
      by_cases ne : z = r
      · subst z
        rcases bin (r,false) with b | b <;> simp [hr,b]
      exact safe (.inl z) (by simp [C,cap,ne,hz])
    simp only [hr,sub_zero]
    apply (h f hf).trans
    rw [Fintype.sum_sum_type]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun e _ => pos (.inr e) (mem_univ _))
    refine sum_le_sum fun z _ => ?_
    by_cases ne : z = r
    · subst z
      have hz : f (r,true) ≤ f (r,false) := by
        rcases bin (r,false) with b | b <;> simp [hr,b]
      simp [cap,head,tail,max_eq_right (sub_nonpos.mpr hz)]
    by_cases hz : a z = 0
    · rw [hz,div_zero,zero_mul]
      exact pos (.inl z) (mem_univ _)
    simp [cap,ne,hz,head,tail]
  refine le_trans (mul_nonpos_of_nonneg_of_nonpos hk (sum_nonpos fun x _ =>
    mul_nonpos_of_nonneg_of_nonpos (hp x) ?_)) (sum_nonneg pos)
  rcases bin (x,true) with a | a <;> simp [a,hr]

theorem cuts_concurrent (ha : ∀ z, 0 ≤ a z) (hp : ∀ z, 0 ≤ p z) (hk : 0 ≤ k)
    (h : Cuts D a p r k) : Concurrent D a p r k := by
  let M := k * ∑ x ∈ D.inNbrs r, p x
  let C := cap D a p r M
  have hm : 0 ≤ M := mul_nonneg hk (sum_nonneg fun x _ => hp x)
  have nn (e) : 0 ≤ C e := by
    cases e <;> simp only [C,cap] <;> split_ifs <;> first
      | exact le_rfl
      | exact hm
      | exact div_nonneg (hp _) (ha _)
  obtain ⟨g,lo,hi,e⟩ := finite_flow_cut _ _ C _ _ _ nn (cut_lift ha hp hk h)
  have root : g (.inl r) = 0 := le_antisymm (by simpa [C,cap] using hi (.inl r)) (lo _)
  refine ⟨⟨fun z => g (.inl z),fun x y => g (.inr (x,y)),fun _ => lo _,fun _ _ => lo _,
    root,?_,?_⟩,?_⟩
  · intro x y ne
    by_contra bad
    exact ne (le_antisymm (by simpa [C,cap,bad] using hi (.inr (x,y))) (lo _))
  · intro f
    simpa only [Fintype.sum_sum_type,Fintype.sum_prod_type,head,tail,ite_mul,zero_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter,mul_assoc,← Finset.mul_sum] using e f
  intro z
  change a z * g (.inl z) ≤ p z
  by_cases he : z = r
  · simpa [he,root] using hp r
  rcases (ha z).eq_or_lt with hz | hz
  · simpa [← hz] using hp z
  exact (le_div_iff₀' hz).mp (by simpa [C,cap,he,hz.ne'] using hi (.inl z))

theorem concurrency_iff (ha : ∀ z, 0 ≤ a z) (hp : ∀ z, 0 ≤ p z) (hk : 0 ≤ k) :
    ENNReal.ofReal k ≤ kappa D a p r ↔ Concurrent D a p r k :=
  (kappa_iff ha hp hk).trans ⟨cuts_concurrent ha hp hk,fun h => h.cuts ha hp⟩

/-- A separator deletes only positive-price gates. The reachability recursion
also allows a deleted target, but the root cannot be deleted. -/
inductive Avoid (D : OrientedDigraph n) (Z : Finset (Fin n)) (r : Fin n) : Fin n → Prop
  | root : Avoid D Z r r
  | step {x y} : Avoid D Z r x → D.adj x y = true → y ∉ Z → Avoid D Z r y

def SeparatorTest (D : OrientedDigraph n) (a p : Fin n → ℝ) (r : Fin n) (k : ℝ) :=
  ∀ T ⊆ D.inNbrs r, ∀ Z : Finset (Fin n), r ∉ Z → (∀ z ∈ Z, 0 < a z) →
    (∀ x ∈ T, ¬ Avoid D Z r x) → k * (∑ x ∈ T, p x) ≤ ∑ z ∈ Z, p z / a z

/-- Formula (24) in threshold form, so a zero denominator needs no convention. -/
theorem separators_iff (ha : ∀ z, 0 ≤ a z) (hp : ∀ z, 0 ≤ p z) (hk : 0 ≤ k) :
    SeparatorTest D a p r k ↔ Cuts D a p r k := by
  constructor
  · intro h f hf
    let T := (D.inNbrs r).filter fun x => f (x,true) = 1
    let Z := univ.filter fun z => f (z,false) < f (z,true)
    have root : r ∉ Z := by
      rcases hf.binary (r,false) with e | e <;> simp [Z,e,hf.root]
    have pos (z) (hz : z ∈ Z) : 0 < a z :=
      (ha z).lt_of_ne fun e => (mem_filter.mp hz).2.not_ge (hf.gate _ e.symm)
    have reach (x) (ax : Avoid D Z r x) : f (x,true) ≤ 0 := by
      induction ax with
      | root => exact hf.root.le
      | @step u y _ e ne ih =>
        by_cases eq : y = r
        · simp [eq,hf.root]
        have l : f (y,true) ≤ f (y,false) :=
          not_lt.mp fun b => ne (mem_filter.mpr ⟨mem_univ _,b⟩)
        exact l.trans ((hf.transit _ _ e eq).trans ih)
    have a1 : demand D p r f = ∑ x ∈ T, p x := by
      unfold demand T
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by rcases hf.binary (x,true) with e | e <;> simp [e]
    have a2 : capacity a p f = ∑ z ∈ Z, p z / a z := by
      unfold capacity Z
      rw [sum_filter]
      exact sum_congr rfl fun z _ => by
        rcases hf.binary (z,true) with e | e <;> rcases hf.binary (z,false) with b | b <;>
          norm_num [e,b]
    rw [a1,a2]
    exact h T (filter_subset _ _) Z root pos fun x hx ax => by
      have l := reach x ax
      norm_num [(mem_filter.mp hx).2] at l
  intro h T ht Z _hz pos sep
  let f (v : Site n) : ℝ := if Avoid D Z r v.1 ∨ (v.2 = false ∧ v.1 ∈ Z) then 0 else 1
  have hf : Shore D a r f := by
    refine ⟨fun v => by unfold f; split <;> simp,by simp [f,Avoid.root],?_,?_⟩
    · intro x y e _
      by_cases hy : y ∈ Z
      · simp [f,hy]; split <;> simp
      by_cases hx : Avoid D Z r x
      · simp [f,hx,Avoid.step hx e hy]
      simp [f,hx]; split <;> simp
    intro z hz
    have ne : z ∉ Z := fun h => (pos z h).ne' hz
    simp [f,ne]
  apply le_trans _ (le_trans (h f hf) ?_)
  · apply mul_le_mul_of_nonneg_left _ hk
    have e : (∑ x ∈ T, p x) = ∑ x ∈ T, p x * f (x,true) :=
      sum_congr rfl fun x hx => by simp [f,sep x hx]
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg ht fun x _ _ => mul_nonneg (hp x)
      (by rcases hf.binary (x,true) with e | e <;> simp [e])
  unfold capacity
  rw [← sum_filter_of_ne (s := univ) (p := fun z => z ∈ Z)]
  · simp only [filter_mem_eq_inter,univ_inter]
    refine sum_le_sum fun z _ => mul_le_of_le_one_right (div_nonneg (hp z) (ha z)) ?_
    rcases hf.binary (z,true) with e | e <;> rcases hf.binary (z,false) with b | b <;>
      norm_num [e,b]
  intro z _ hne
  exact of_not_not fun hz => hne (by simp [f,hz])

theorem kappa_weightedCH (ha : ∀ z, 0 ≤ a z) (hp : PathProbability p)
    (h : ∀ r, 0 < ∑ x ∈ D.inNbrs r, p x → 0 < returnLength D a r ∧
      ENNReal.ofReal ((q : ℝ) / returnLength D a r) ≤ kappa D a p r) :
    WeightedBinaryCH q D := by
  apply product_weightedCH ha hp
  intro r hr
  obtain ⟨hl,hk⟩ := h r hr
  have nn := div_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) hl.le
  refine ⟨_,_,hl.le,nn,?_,(concurrency_iff ha hp.1 nn).mp hk,
    (mul_div_cancel₀ _ hl.ne').ge⟩
  intro x hx c hc
  exact csInf_le (show BddBelow {t | ∃ z ∈ D.inNbrs r, Reach D a r (z,true) t} from
    ⟨0,fun _ ⟨_,_,p⟩ => positive ha p⟩) ⟨x,hx,hc⟩

end
end DATG.Capstone.Discounted

namespace DATG.Capstone.Discounted

variable {n q : ℕ} {D : OrientedDigraph n} {a p : Fin n → ℝ}

/-- Closing every marked return is equivalent to the pointwise length test. -/
theorem cycleCover_iff (ha : ∀ z, 0 ≤ a z)
    (hex : ∀ r, ∃ c, ∃ x ∈ D.inNbrs r, Reach D a r (x,true) c) :
    CycleCover q D a ↔ ∀ r, (q : ℝ) + 1 ≤ a r + returnLength D a r := by
  constructor
  · intro h r
    rw [← sub_le_iff_le_add']
    exact le_csInf (show {c | ∃ x ∈ D.inNbrs r, Reach D a r (x,true) c}.Nonempty from hex r)
      fun c ⟨x,hx,e⟩ => sub_le_iff_le_add'.mpr (h r x hx c e)
  intro h r x hx c e
  apply (h r).trans
  exact add_le_add_right (csInf_le (show BddBelow
    {t | ∃ z ∈ D.inNbrs r, Reach D a r (z,true) t} from
    ⟨0,fun _ ⟨_,_,u⟩ => positive ha u⟩) ⟨x,hx,e⟩) _

theorem shared_weightedCH (ha : ∀ x, 0 ≤ a x) (hu : ∀ x, a x ≤ 1)
    (hp : PathProbability p) (h : CycleCover q D a)
    (hs : ∀ w, PathProbability w → Shared D a p w) :
    WeightedBinaryCH q D :=
  unit_weightedCH ha hu hp h ((universal_shared ha hp).mp hs)

theorem separator_weightedCH (ha : ∀ x, 0 ≤ a x) (hu : ∀ x, a x ≤ 1)
    (hp : PathProbability p) (h : CycleCover q D a)
    (hs : ∀ r, SeparatorTest D a p r 1) :
    WeightedBinaryCH q D :=
  unit_weightedCH ha hu hp h fun r => cuts_concurrent ha hp.1 zero_le_one
    ((separators_iff ha hp.1 zero_le_one).mp (hs r))

end DATG.Capstone.Discounted

namespace DATG.Capstone.QuiverSwitch

open scoped Classical
variable {n m q : ℕ} {D : OrientedDigraph n} {r : Fin n}

private lemma ball_mono (D : OrientedDigraph n) (r : Fin n) {a b : ℕ} (h : a ≤ b) :
    intertwinerBall D r a ⊆ intertwinerBall D r b := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (fun _ hx => mem_union_left _ hx)

private lemma ball_root (D : OrientedDigraph n) (r : Fin n) (k : ℕ) :
    r ∈ intertwinerBall D r k := ball_mono D r (Nat.zero_le k) (by simp [intertwinerBall])

private lemma ball_step {i : ℕ} {x y : Fin n} (hx : x ∈ intertwinerBall D r i)
    (he : D.adj x y = true) : y ∈ intertwinerBall D r (i+1) :=
  mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,he⟩⟩)

private lemma ball_no_return (hf : ¬ D.hasDirectedCycleLe q) {i : ℕ} (hi : i < q)
    {x : Fin n} (hx : x ∈ intertwinerBall D r i) : D.adj x r ≠ true := by
  have h : ∃ t ≤ i, D.hasWalk t r x := by
    clear hi
    induction i generalizing x with
    | zero => exact ⟨0,le_rfl,(mem_singleton.mp hx).symm⟩
    | succ i ih =>
      rcases mem_union.mp hx with h | h
      · obtain ⟨t,ht,e⟩ := ih h
        exact ⟨t,by omega,e⟩
      obtain ⟨y,hy,a⟩ := mem_biUnion.mp h
      obtain ⟨t,ht,e⟩ := ih hy
      exact ⟨t+1,by omega,binaryWalkAppend e
        (show D.hasWalk 1 y x from ⟨x,(mem_filter.mp a).2,rfl⟩)⟩
  obtain ⟨t,ht,e⟩ := h
  exact fun a => hf ⟨t+1,by omega,by omega,x,r,a,e⟩

/-- At prices beating the game, one sink from each short ball has
total diagonal mass strictly above q times the root price. -/
private lemma shell_prices (hq : 2 ≤ q) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (bad : ∀ i, ∑ j, w j < w i + q * ∑ j ∈ D.outNbrs i, w j)
    (u : Fin q → Fin n) (hu : ∀ i, u i ∈ intertwinerBall D r i.val)
    (hs : ∀ i, ∀ j ∈ intertwinerBall D r i.val, D.adj (u i) j ≠ true) :
    (q : ℝ) * w r < ∑ i, w (u i) := by
  let M (i : ℕ) := ∑ j ∈ intertwinerBall D r i, w j
  have step (i : Fin q) : ∑ j, w j < w (u i) + q * (M (i.val+1) - M i.val) := by
    have sub : D.outNbrs (u i) ⊆
        intertwinerBall D r (i.val+1) \ intertwinerBall D r i.val := by
      intro j hj
      have e := (mem_filter.mp hj).2
      exact mem_sdiff.mpr ⟨ball_step (hu i) e, fun h => hs i j h e⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun j _ _ => hw j)
    rw [sum_sdiff_eq_sub (ball_mono D r (Nat.le_succ _))] at h
    exact (bad (u i)).trans_le (add_le_add_right (mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg q)) _)
  have ne : (univ : Finset (Fin q)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have bound := sum_lt_sum_of_nonempty ne (fun i _ => step i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    Fin.sum_univ_eq_sum_range (fun i => M (i+1) - M i),sum_range_sub] at bound
  have hz : M 0 = w r := by simp [M,intertwinerBall]
  have hq' : M q ≤ ∑ j, w j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => hw j)
  rw [hz] at bound
  linarith only [bound,mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) q)]

/-- A single feedback vertex suffices. The last row in its complement
can only hit the omitted root, paying for the diagonal of the shell rows. -/
theorem feedback_vertex_weightedCH (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) (hs : ∀ S : Finset (Fin n), S.Nonempty → r ∉ S →
      ∃ i ∈ S, ∀ j ∈ S, D.adj i j ≠ true) : WeightedBinaryCH q D := by
  intro w hw
  by_contra! bad
  have out (x : Fin n) : ∃ y, D.adj x y = true := by
    by_contra! h
    have ht : D.outNbrs x = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun y hy => h y (mem_filter.mp hy).2)
    have a := bad x
    rw [ht,sum_empty,mul_zero,add_zero] at a
    exact (not_lt_of_ge (single_le_sum (f := w) (fun i _ => hw i) (mem_univ x))) a
  obtain ⟨v,hv⟩ := out r
  have vr : v ≠ r := by rintro rfl; simp [D.irrefl] at hv
  have one (i : Fin q) : ∃ x ∈ intertwinerBall D r i.val,
      ∀ j ∈ intertwinerBall D r i.val, D.adj x j ≠ true := by
    by_cases h : i.val = 0
    · exact ⟨r,ball_root _ _ _,by simp [h,intertwinerBall,D.irrefl]⟩
    have vv := ball_mono D r (by omega : 0+1 ≤ i.val) (ball_step (ball_root D r 0) hv)
    obtain ⟨x,hx,hx'⟩ := hs ((intertwinerBall D r i.val).erase r)
      ⟨v,mem_erase.mpr ⟨vr,vv⟩⟩ (notMem_erase _ _)
    refine ⟨x,(mem_erase.mp hx).2,fun j hj => ?_⟩
    by_cases e : j = r
    · subst j; exact ball_no_return hf i.isLt (mem_erase.mp hx).2
    exact hx' j (mem_erase.mpr ⟨e,hj⟩)
  choose u hu hu' using one
  have ht := shell_prices hq w hw bad u hu hu'
  obtain ⟨z,hz,hz'⟩ := hs (univ.erase r) ⟨v,mem_erase.mpr ⟨vr,mem_univ _⟩⟩ (notMem_erase _ _)
  have only (y : Fin n) (e : D.adj z y = true) : y = r :=
    Classical.byContradiction fun h => hz' y (mem_erase.mpr ⟨h,mem_univ _⟩) e
  have sub : D.outNbrs z ⊆ {r} := fun y hy => mem_singleton.mpr (only y (mem_filter.mp hy).2)
  have hzle := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun j _ _ => hw j)
  rw [sum_singleton] at hzle
  have ne (i j : Fin q) (lt : i < j) : u i ≠ u j := by
    obtain ⟨y,e⟩ := out (u i)
    have hy := ball_mono D r (show i.val+1 ≤ j.val from lt) (ball_step (hu i) e)
    exact fun eq => hu' j y hy (eq ▸ e)
  have inj : Function.Injective u := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (ne i j h e).elim
    · exact h
    · exact (ne j i h e.symm).elim
  have zu : z ∉ univ.image u := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    obtain ⟨y,a⟩ := out z
    have b := only _ a
    subst y
    exact ball_no_return hf i.isLt (hu i) (e.symm ▸ a)
  have cap := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ (insert z (univ.image u)))
    (fun j _ _ => hw j)
  rw [sum_insert zu,sum_image inj.injOn] at cap
  linarith only [ht,cap,bad z,mul_le_mul_of_nonneg_left hzle (Nat.cast_nonneg (α := ℝ) q)]

/-! ## Admissible quasi-Cartan signs

A chordless undirected circuit can be cut at two edges into two disjoint
induced paths, one of which may be a singleton. Even parity says that
switching all but one edge negative forces that last edge negative too.
For directed circuits we use the equivalent odd test that no switch
makes the entire circuit negative. A chordless directed circuit is a
minimal nonempty sinkless vertex set.
-/

def Joined (D : OrientedDigraph n) (x y : Fin n) : Prop :=
  D.adj x y = true ∨ D.adj y x = true

def InducedArm (D : OrientedDigraph n) (x : ℕ → Fin n) (a : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ a → x i ≠ x j ∧ (Joined D (x i) (x j) ↔ j = i+1)

structure Frame (D : OrientedDigraph n) (x y : ℕ → Fin n) (a b : ℕ) : Prop where
  pos : 0 < a+b
  left : InducedArm D x a
  right : InducedArm D y b
  separate : ∀ i ≤ a, ∀ j ≤ b, x i ≠ y j
  cross : ∀ i ≤ a, ∀ j ≤ b,
    Joined D (x i) (y j) ↔ (i = 0 ∧ j = 0) ∨ (i = a ∧ j = b)

def Around (D : OrientedDigraph n) (x y : ℕ → Fin n) (a b : ℕ) : Prop :=
  D.adj (x 0) (y 0) = true ∧ D.adj (y b) (x a) = true ∧
  (∀ i < a, D.adj (x (i+1)) (x i) = true) ∧ (∀ j < b, D.adj (y j) (y (j+1)) = true)

def SinklessSet (D : OrientedDigraph n) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, D.adj i j = true

def InducedCircuit (D : OrientedDigraph n) (S : Finset (Fin n)) : Prop :=
  SinklessSet D S ∧ ∀ T ⊆ S, SinklessSet D T → T = S

def Negative (s : Fin n → Fin n → Bool) (u : Fin n → Bool) (x y : Fin n) : Prop :=
  s x y = (u x != u y)

def Balanced (D : OrientedDigraph n) (s : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∃ u : Fin n → Bool, ∀ x ∈ S, ∀ y ∈ S, D.adj x y = true → Negative s u x y

/-- The two parity tests on the given graph. -/
structure Parity (D : OrientedDigraph n) (s : Fin n → Fin n → Bool) : Prop where
  odd : ∀ S, InducedCircuit D S → ¬ Balanced D s S
  even : ∀ x y a b, Frame D x y a b → ¬ Around D x y a b →
    ¬ Around (binaryReverse D) x y a b → ∀ u : Fin n → Bool,
    (∀ i < a, Negative s u (x i) (x (i+1))) →
    (∀ j < b, Negative s u (y j) (y (j+1))) →
    Negative s u (x a) (y b) → Negative s u (x 0) (y 0)

/-- The sign bit is true on the positive edges. -/
structure Admissible (D : OrientedDigraph n) (s : Fin n → Fin n → Bool) : Prop where
  symm : ∀ x y, s x y = s y x
  parity : Parity D s

structure QuasiCartan (D : OrientedDigraph n) (C : Matrix (Fin n) (Fin n) ℤ) : Prop where
  symm : ∀ x y, C x y = C y x
  diagonal : ∀ x, C x x = 2
  modulus : ∀ x y, x ≠ y → (C x y).natAbs = if Joined D x y then 1 else 0
  sign : Admissible D (fun x y => decide (0 < C x y))

variable {s : Fin n → Fin n → Bool}

private lemma neg_swap (h : Admissible D s) {u : Fin n → Bool} {x y : Fin n}
    (e : Negative s u x y) : Negative s u y x := by
  rw [Negative,h.symm,e]
  cases u x <;> cases u y <;> rfl

private lemma circuit_of_sinkless {S : Finset (Fin n)} (e : SinklessSet D S) :
    ∃ T ⊆ S, InducedCircuit D T := by
  obtain ⟨T,hT,minT⟩ := exists_min_image (S.powerset.filter (SinklessSet D)) Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,e⟩⟩
  obtain ⟨hs,ht⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp hs
  exact ⟨T,sub,ht,fun U hu he => eq_of_subset_of_card_le hu
    (minT U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans sub),he⟩))⟩

private lemma circuit_image {S : Finset (Fin m)} {f : Fin m → Fin n}
    (hc : InducedCircuit (binaryInduce D f) S) :
    InducedCircuit D (S.image f) := by
  constructor
  · refine ⟨hc.1.1.image f,fun i h => ?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,e⟩ := hc.1.2 x hx
    exact ⟨f y,mem_image_of_mem _ hy,e⟩
  intro T ht hT
  let U := S.filter fun x => f x ∈ T
  have sub : U ⊆ S := filter_subset _ _
  have eq : U = S := by
    apply hc.2 U sub
    constructor
    · obtain ⟨i,hi'⟩ := hT.1
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (ht hi')
      exact ⟨x,mem_filter.mpr ⟨hx,hi'⟩⟩
    intro x hx
    obtain ⟨j,hj,e⟩ := hT.2 (f x) (mem_filter.mp hx).2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (ht hj)
    exact ⟨y,mem_filter.mpr ⟨hy,hj⟩,e⟩
  refine Subset.antisymm ht fun i h => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp (show x ∈ U from eq.symm ▸ hx)).2

private lemma arm_image {f : Fin m → Fin n} (hi : Function.Injective f)
    {x : ℕ → Fin m} {a : ℕ} (e : InducedArm (binaryInduce D f) x a) :
    InducedArm D (f ∘ x) a :=
  fun i j h l => ⟨hi.ne (e i j h l).1,(e i j h l).2⟩

theorem Admissible.induce (h : Admissible D s) (f : Fin m → Fin n) (hi : Function.Injective f) :
    Admissible (binaryInduce D f) (fun x y => s (f x) (f y)) := by
  refine ⟨fun x y => h.symm (f x) (f y),?_,?_⟩
  · rintro S hc ⟨u,hu⟩
    apply h.parity.odd _ (circuit_image hc)
    refine ⟨Function.extend f u (fun _ => false),fun x hx y hy e => ?_⟩
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    simpa only [Negative,hi.extend_apply] using hu i hi' j hj e
  intro x y a b F ne ne' u hx hy ht
  have G : Frame D (f ∘ x) (f ∘ y) a b :=
    ⟨F.pos,arm_image hi F.left,arm_image hi F.right,
      fun i e j l => hi.ne (F.separate i e j l),F.cross⟩
  let v := Function.extend f u (fun _ => false)
  have sw (i j : Fin m) :
      Negative s v (f i) (f j) ↔ Negative (fun x y => s (f x) (f y)) u i j := by
    simp only [Negative,v,hi.extend_apply]
  exact (sw _ _).mp (h.parity.even _ _ _ _ G ne ne' v (fun i e => (sw _ _).mpr (hx i e))
    (fun j e => (sw _ _).mpr (hy j e)) ((sw _ _).mpr ht))

private lemma reverse_sinkless {S : Finset (Fin n)} (h : InducedCircuit D S) :
    SinklessSet (binaryReverse D) S := by
  let T := S.filter fun i => ∃ j ∈ S, D.adj j i = true
  have eq : T = S := by
    apply h.2 T (filter_subset _ _)
    have step (i) (hi : i ∈ S) : ∃ j ∈ T, D.adj i j = true := by
      obtain ⟨j,hj,e⟩ := h.1.2 i hi
      exact ⟨j,mem_filter.mpr ⟨hj,i,hi,e⟩,e⟩
    obtain ⟨i,hi⟩ := h.1.1
    obtain ⟨j,hj,_⟩ := step i hi
    exact ⟨⟨j,hj⟩,fun k hk => step k (mem_filter.mp hk).1⟩
  exact ⟨h.1.1,fun i hi => (mem_filter.mp (show i ∈ T from eq.symm ▸ hi)).2⟩

private lemma reverse_circuit {S : Finset (Fin n)} (h : InducedCircuit D S) :
    InducedCircuit (binaryReverse D) S := by
  refine ⟨reverse_sinkless h,fun T ht hT => ?_⟩
  obtain ⟨U,hu,hU⟩ := circuit_of_sinkless hT
  have eq := h.2 _ (hu.trans ht) (reverse_sinkless hU)
  exact Subset.antisymm ht (eq ▸ hu)

private lemma arm_reverse {x : ℕ → Fin n} {a : ℕ}
    (e : InducedArm (binaryReverse D) x a) : InducedArm D x a :=
  fun i j h l => ⟨(e i j h l).1,or_comm.trans (e i j h l).2⟩

theorem Admissible.reverse (h : Admissible D s) : Admissible (binaryReverse D) s := by
  refine ⟨h.symm,?_,?_⟩
  · rintro S hc ⟨u,hu⟩
    exact h.parity.odd S (reverse_circuit hc)
      ⟨u,fun x hx y hy e => neg_swap h (hu y hy x hx e)⟩
  intro x y a b F ne ne'
  have G : Frame D x y a b := ⟨F.pos,arm_reverse F.left,arm_reverse F.right,F.separate,
    fun i hi j hj => or_comm.trans (F.cross i hi j hj)⟩
  exact h.parity.even _ _ _ _ G ne' ne

/-- A balanced induced subgraph has a sink in each nonempty restriction. -/
theorem Admissible.acyclic (h : Admissible D s) {S : Finset (Fin n)} (hb : Balanced D s S)
    (T : Finset (Fin n)) (ht : T ⊆ S) (hne : T.Nonempty) :
    ∃ i ∈ T, ∀ j ∈ T, D.adj i j ≠ true := by
  by_contra! bad
  obtain ⟨U,hu,c⟩ := circuit_of_sinkless (D := D) (S := T) ⟨hne,bad⟩
  obtain ⟨u,he⟩ := hb
  exact h.parity.odd U c
    ⟨u,fun x hx y hy => he x (ht (hu hx)) y (ht (hu hy))⟩

private lemma depth_exists (D : OrientedDigraph n) (r x : Fin n) (q : ℕ) :
    ∃ k : ℕ, x ∈ intertwinerBall D r k ∨ q ≤ k := ⟨q, Or.inr le_rfl⟩

private noncomputable def dep (D : OrientedDigraph n) (r : Fin n) (q : ℕ) (x : Fin n) :=
  Nat.find (depth_exists D r x q)

private lemma dep_le {x : Fin n} {i : ℕ} (hx : x ∈ intertwinerBall D r i) :
    dep D r q x ≤ i := Nat.find_min' (depth_exists D r x q) (Or.inl hx)

private lemma dep_mem {x : Fin n} (hx : dep D r q x < q) :
    x ∈ intertwinerBall D r (dep D r q x) :=
  (Nat.find_spec (depth_exists D r x q)).resolve_right (not_le.mpr hx)

private lemma dep_zero {x : Fin n} (hx : dep D r q x < q) (hz : dep D r q x = 0) :
    x = r := by
  have hm := dep_mem hx
  rw [hz,intertwinerBall] at hm
  exact mem_singleton.mp hm

private lemma parent_exists (D : OrientedDigraph n) (r : Fin n) (q : ℕ) :
    ∃ P : Fin n → Fin n, ∀ x, 0 < dep D r q x → dep D r q x < q →
      D.adj (P x) x = true ∧ dep D r q (P x) + 1 = dep D r q x := by
  have ex (x : Fin n) : ∃ y, 0 < dep D r q x → dep D r q x < q →
      D.adj y x = true ∧ dep D r q y + 1 = dep D r q x := by
    by_cases h : 0 < dep D r q x ∧ dep D r q x < q
    · have hmem := dep_mem h.2
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
      rw [hk] at hmem
      rcases mem_union.mp hmem with hm | hm
      · have := dep_le (q := q) hm; omega
      obtain ⟨y,hy,e⟩ := mem_biUnion.mp hm
      have ly := dep_le (q := q) hy
      have le := dep_le (q := q) (ball_step (dep_mem (show dep D r q y < q by omega))
        (show D.adj y x = true from (mem_filter.mp e).2))
      exact ⟨y,fun _ _ => ⟨(mem_filter.mp e).2,by omega⟩⟩
    exact ⟨x,fun hp hl => (h ⟨hp,hl⟩).elim⟩
  exact Classical.axiomOfChoice ex

private def treeColor (s : Fin n → Fin n → Bool) (P : Fin n → Fin n) :
    ℕ → Fin n → Bool
  | 0, _ => false
  | k+1, x => s (P x) x != treeColor s P k (P x)

private structure Arm (D : OrientedDigraph n) (r : Fin n) (q : ℕ)
    (s : Fin n → Fin n → Bool) (u : Fin n → Bool) (x : ℕ → Fin n) (m : ℕ) : Prop where
  short : m < q
  depth : ∀ i ≤ m, dep D r q (x i) + i = m
  step : ∀ i < m, D.adj (x (i+1)) (x i) = true
  good : ∀ i < m, Negative s u (x i) (x (i+1))

variable {u : Fin n → Bool} {x y : ℕ → Fin n} {l a b : ℕ}

private lemma make_arms (h : Admissible D s) (r : Fin n) (q : ℕ) :
    ∃ u : Fin n → Bool, ∀ v, dep D r q v < q →
      ∃ x, x 0 = v ∧ Arm D r q s u x (dep D r q v) := by
  obtain ⟨P,hp⟩ := parent_exists D r q
  let u (v : Fin n) := treeColor s P (dep D r q v) v
  refine ⟨u,fun v hv => ?_⟩
  let x (i : ℕ) := P^[i] v
  have step (i : ℕ) : x (i+1) = P (x i) := Function.iterate_succ_apply' P i v
  have d (i : ℕ) (hi : i ≤ dep D r q v) : dep D r q (x i) + i = dep D r q v := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := ih (by omega)
      have ee := (hp (x i) (by omega) (by omega)).2
      rw [step]; omega
  refine ⟨x,rfl,hv,d,fun i hi => ?_,fun i hi => ?_⟩
  · have e := d i hi.le
    rw [step]
    exact (hp (x i) (by omega) (by omega)).1
  have e := d i hi.le
  have ee := (hp (x i) (by omega) (by omega)).2
  rw [step]
  apply neg_swap h
  unfold Negative u
  rw [← ee,treeColor]
  cases s (P (x i)) (x i) <;> cases treeColor s P (dep D r q (P (x i))) (P (x i)) <;> rfl

private lemma Arm.walk (X : Arm D r q s u x m) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ m) :
    D.hasWalk (j-i) (x j) (x i) := by
  induction j,hi using Nat.le_induction with
  | base => rw [Nat.sub_self]; rfl
  | succ j h ih =>
    rw [Nat.succ_sub h]
    exact ⟨x j,X.step j hj,ih (by omega)⟩

private lemma Arm.induced (X : Arm D r q s u x m) (hf : ¬ D.hasDirectedCycleLe q)
    (ha : a ≤ m) : InducedArm D x a := by
  intro i j hij hj
  have di := X.depth i (by omega)
  have dj := X.depth j (by omega)
  have sm := X.short
  refine ⟨fun e => ?_,?_,fun e => Or.inr (by rw [e]; exact X.step _ (by omega))⟩
  · rw [e] at di; omega
  rintro (h|h)
  · exact (hf ⟨j-i+1,by omega,by omega,x i,x j,h,X.walk hij.le (by omega)⟩).elim
  have le := dep_le (q := q) (ball_step (dep_mem (show dep D r q (x j) < q by omega)) h)
  omega

private lemma Arm.root (X : Arm D r q s u x m) : x m = r := by
  have := X.depth m le_rfl
  have sm := X.short
  exact dep_zero (D := D) (q := q) (by omega) (by omega)

private lemma Arm.no_around (X : Arm D r q s u x m) (Y : Arm D r q s u y l)
    (hf : ¬ D.hasDirectedCycleLe q) (ha : a ≤ m) (hb : b ≤ l) : ¬ Around D x y a b := by
  rintro ⟨e,f,_,g⟩
  have sm := X.short
  have sl := Y.short
  have b0 : b = 0 := by
    by_contra! h
    have t := D.antisymm _ _ (g 0 (by omega))
    exact Bool.false_ne_true (t.symm.trans (Y.step 0 (by omega)))
  subst b
  by_cases hm : a = m
  · rw [hm,X.root] at f
    have d := Y.depth 0 (Nat.zero_le _)
    exact ball_no_return hf (by omega : dep D r q (y 0) < q) (dep_mem (by omega)) f
  have w : D.hasWalk (a+1) (y 0) (x 0) :=
    ⟨x a,f,by simpa only [Nat.sub_zero] using X.walk (Nat.zero_le a) ha⟩
  exact hf ⟨a+1+1,by omega,by omega,x 0,y 0,e,w⟩

private lemma arm_frame (X : Arm D r q s u x m) (Y : Arm D r q s u y l)
    (h : Admissible D s) (hf : ¬ D.hasDirectedCycleLe q)
    (e : D.adj (x 0) (y 0) = true) (bad : ¬ Negative s u (x 0) (y 0)) :
    ∃ a b, a ≤ m ∧ b ≤ l ∧ Frame D x y a b := by
  let T := (range (m+1) ×ˢ range (l+1)).filter
    fun z => 0 < z.1 + z.2 ∧ Joined D (x z.1) (y z.2)
  have member (i j : ℕ) : (i,j) ∈ T ↔
      (i ≤ m ∧ j ≤ l) ∧ 0 < i+j ∧ Joined D (x i) (y j) := by
    simp [T]
  have hx : m = 0 → x 0 = r := fun hm => hm ▸ X.root
  have hy : l = 0 → y 0 = r := fun hl => hl ▸ Y.root
  have big : 2 ≤ m+l := by
    by_contra! t
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rcases Nat.eq_zero_or_pos l with hl | hl
      · rw [hx hm,hy hl,D.irrefl] at e; contradiction
      have a := Y.good 0 hl
      rw [show y (0+1) = x 0 by rw [hx hm,← Y.root]; congr; omega] at a
      exact bad (neg_swap h a)
    have a := X.good 0 hm
    rw [show x (0+1) = y 0 by rw [hy (by omega),← X.root]; congr; omega] at a
    exact bad a
  have nonempty : T.Nonempty := by
    by_cases hm : m = 0
    · refine ⟨(m,l-1),(member _ _).mpr ⟨⟨le_rfl,by omega⟩,by omega,Or.inl ?_⟩⟩
      rw [X.root,← Y.root]
      simpa only [show l-1+1 = l by omega] using Y.step (l-1) (by omega)
    refine ⟨(m-1,l),(member _ _).mpr ⟨⟨by omega,le_rfl⟩,by omega,Or.inr ?_⟩⟩
    rw [Y.root,← X.root]
    simpa only [show m-1+1 = m by omega] using X.step (m-1) (by omega)
  obtain ⟨⟨a,b⟩,hxy,hmin⟩ := exists_min_image T (fun z => z.1 + z.2) nonempty
  obtain ⟨⟨ha,hb⟩,pos,top⟩ := (member a b).mp hxy
  have sep (i : ℕ) (hi : i ≤ a) (j : ℕ) (hj : j ≤ b) (c : Joined D (x i) (y j)) :
      (i = 0 ∧ j = 0) ∨ (i = a ∧ j = b) := by
    by_cases z : i+j = 0
    · left; omega
    have le : a+b ≤ i+j := hmin (i,j) ((member i j).mpr ⟨⟨by omega,by omega⟩,by omega,c⟩)
    right; omega
  refine ⟨a,b,ha,hb,pos,X.induced hf ha,Y.induced hf hb,?_,fun i hi j hj =>
    ⟨sep i hi j hj,fun t => ?_⟩⟩
  · intro i hi j hj eq
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst i
      rcases Nat.eq_zero_or_pos j with j0 | j0
      · subst j; rw [eq,D.irrefl] at e; contradiction
      have f := Y.step (j-1) (by omega)
      rw [show j-1+1 = j by omega,← eq] at f
      have z := sep 0 hi (j-1) (by omega) (Or.inl f)
      have g := Y.good 0 (by omega)
      rw [show y (0+1) = x 0 by rw [eq]; congr; omega] at g
      exact bad (neg_swap h g)
    have f := X.step (i-1) (by omega)
    rw [show i-1+1 = i by omega,eq] at f
    have z := sep (i-1) (by omega) j hj (Or.inr f)
    have g := X.good 0 (by omega)
    rw [show x (0+1) = y 0 by rw [show j = 0 by omega] at eq; rw [← eq]; congr; omega] at g
    exact bad g
  · rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl e
    exact top

/-- One breadth-first switch works simultaneously on all balls strictly
inside the cutoff. A first wrong edge and a nearest earlier contact would
give a chordless circuit with only one positive edge. -/
theorem Admissible.forward_switch (h : Admissible D s) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) : ∃ u : Fin n → Bool, ∀ k < q, ∀ x ∈ intertwinerBall D r k,
      ∀ y ∈ intertwinerBall D r k, D.adj x y = true → Negative s u x y := by
  obtain ⟨u,arms⟩ := make_arms h r q
  have all (t : ℕ) (v w : Fin n) (hv : dep D r q v < q) (hw : dep D r q w < q)
      (ht : dep D r q v + dep D r q w = t) (e : D.adj v w = true) : Negative s u v w := by
    induction t using Nat.strong_induction_on generalizing v w with
    | h t ih =>
      obtain ⟨x,ex,X⟩ := arms v hv
      obtain ⟨y,ey,Y⟩ := arms w hw
      subst v w
      by_contra bad
      obtain ⟨a,b,ha,hb,F⟩ := arm_frame X Y h hf e bad
      have pos := F.pos
      have dx := X.depth a ha
      have dy := Y.depth b hb
      have join := (F.cross a le_rfl b le_rfl).mpr (Or.inr ⟨rfl,rfl⟩)
      have last : Negative s u (x a) (y b) := by
        rcases join with ea | ea
        · exact ih _ (by omega : dep D r q (x a) + dep D r q (y b) < t)
            _ _ (by omega) (by omega) rfl ea
        exact neg_swap h (ih _ (by omega : dep D r q (y b) + dep D r q (x a) < t)
            _ _ (by omega) (by omega) rfl ea)
      have p : Parity D s := h.parity
      apply bad
      refine p.even x y a b F (X.no_around Y hf ha hb) ?_ u
        (fun i hi => X.good i (by omega)) (fun i hi => Y.good i (by omega)) last
      intro z
      exact Bool.false_ne_true ((D.antisymm _ _ e).symm.trans z.1)
  exact ⟨u,fun _ hk x hx y hy => all _ x y ((dep_le hx).trans_lt hk)
    ((dep_le hy).trans_lt hk) rfl⟩

theorem Admissible.ball_switching (h : Admissible D s) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) {k : ℕ} (hk : k < q) :
    Balanced D s (intertwinerBall D r k) ∧
    Balanced (binaryReverse D) s (intertwinerBall (binaryReverse D) r k) := by
  obtain ⟨u,a⟩ := h.forward_switch hf r
  obtain ⟨v,b⟩ := h.reverse.forward_switch (binaryReverse_qfree hf) r
  exact ⟨⟨u,a k hk⟩,⟨v,b k hk⟩⟩

theorem Admissible.weightedCH (h : Admissible D s) (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) : WeightedBinaryCH q D := by
  intro w hw
  by_contra! bad
  obtain ⟨r,_,hr⟩ := exists_max_image univ w (univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)
  have sinks (i : Fin q) := h.acyclic (h.ball_switching hf r i.isLt).1
    _ Subset.rfl ⟨r,ball_root _ _ _⟩
  choose u hu he using sinks
  have ht := shell_prices hq w hw bad u hu he
  have cap := sum_le_sum (s := univ) (fun i _ => hr (u i) (mem_univ _))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cap
  exact ht.not_ge cap

theorem QuasiCartan.hereditary {C : Matrix (Fin n) (Fin n) ℤ}
    (h : QuasiCartan D C) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (f : Fin m → Fin n) (hi : Function.Injective f) (hm : 0 < m) :
    pathGameValue q (binaryInduce D f) hm ≤ 1 :=
  (pathGameValue_le_one_iff hm).mpr
    ((h.sign.induce f hi).weightedCH hm hq (binaryInduce_qfree hf f))

/-! ## Short reddening galleries

The input from cluster geometry is separated below. Principal matrix
mutation defines the word. The projection data record rank-one
restrictions and the plain and notched radii in the restriction to each
chordless directed circuit. No lower bound on the number of crossings
is part of the projection data.
-/

private lemma sinkless_size (hf : ¬ D.hasDirectedCycleLe q) {S : Finset (Fin n)}
    (hs : SinklessSet D S) : q < S.card := by
  have a (x : S) : ∃ y : S, D.adj x y = true := by
    obtain ⟨y,hy,e⟩ := hs.2 x x.property
    exact ⟨⟨y,hy⟩,e⟩
  choose f h using a
  have w (k : ℕ) (x : S) : D.hasWalk k x (f^[k] x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact ⟨f x,h x,ih _⟩
  obtain ⟨x,hx⟩ := hs.1
  let r : S := ⟨x,hx⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (S.card+1) => f^[i.val] r) (by simp)
  have aux (a b : Fin (S.card+1)) (lt : a.val < b.val)
      (e : f^[a.val] r = f^[b.val] r) : q < S.card := by
    by_contra! le
    apply hf
    refine ⟨b.val-a.val,by omega,by omega,f^[a.val] r,?_⟩
    have u := w (b.val-a.val) (f^[a.val] r)
    rwa [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le,← e] at u
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l | l
  · exact aux i j l eq
  exact aux j i l eq.symm

def mutateEntry (a b c : ℤ) : ℤ := a + max b 0 * max c 0 - max (-b) 0 * max (-c) 0

/-- Principal coefficients, using the rectangular mutation formula. -/
structure ReddeningWord (D : OrientedDigraph n) (L : ℕ) where
  pivot : ℕ → Fin n
  B : ℕ → Matrix (Fin n) (Fin n) ℤ
  C : ℕ → Matrix (Fin n) (Fin n) ℤ
  exchange : ∀ i j, B 0 i j =
    (if D.adj i j then 1 else 0) - (if D.adj j i then 1 else 0)
  initial : C 0 = 1
  top : ∀ t < L, ∀ i j, B (t+1) i j =
    if i = pivot t ∨ j = pivot t then -(B t i j)
    else mutateEntry (B t i j) (B t i (pivot t)) (B t (pivot t) j)
  bottom : ∀ t < L, ∀ i j, C (t+1) i j =
    if j = pivot t then -(C t i j)
    else mutateEntry (C t i j) (C t i (pivot t)) (B t (pivot t) j)
  red : ∀ i j, C L i j ≤ 0

variable {L : ℕ}

def ReddeningWord.wall (W : ReddeningWord D L) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun i => W.C t i (W.pivot t) ≠ 0

/-- A projected gallery in a punctured polygon. Both tags can be present
only at one boundary vertex. At most one old radius leaves and at most
one new radius enters per flip. Deleted crossings are stationary. -/
structure TaggedProjection (W : ReddeningWord D L) (S : Finset (Fin n)) where
  plain : ℕ → Finset (Fin n)
  notch : ℕ → Finset (Fin n)
  start : plain 0 = S ∧ notch 0 = ∅
  finish : plain L = ∅ ∧ notch L = S
  compatible : ∀ t ≤ L, ∀ i ∈ plain t, ∀ j ∈ notch t, i = j
  remove : ∀ t < L, (plain t).card ≤ (plain (t+1)).card + 1
  insert : ∀ t < L, (notch (t+1)).card ≤ (notch t).card + 1
  stationary : ∀ t < L, ¬ W.wall t ⊆ S →
    plain (t+1) = plain t ∧ notch (t+1) = notch t

/-- Geometric inputs to the counting proof. The passage from arbitrary
matrix words to these restrictions is a separate cluster-theoretic step. -/
structure GalleryProjections (W : ReddeningWord D L) where
  nonzero : ∀ t < L, (W.wall t).Nonempty
  chamber : Fin n → ℕ → Bool
  opposite : ∀ i, chamber i 0 ≠ chamber i L
  rankOne : ∀ i t, t < L → chamber i t ≠ chamber i (t+1) → W.wall t ⊆ {i}
  polygon : ∀ S, InducedCircuit D S → TaggedProjection W S

variable {W : ReddeningWord D L} {S : Finset (Fin n)}

def supported (W : ReddeningWord D L) (S : Finset (Fin n)) : Finset ℕ :=
  (range L).filter fun t => W.wall t ⊆ S

private lemma TaggedProjection.small (P : TaggedProjection W S) (t : ℕ) (ht : t ≤ L) :
    1 < (P.plain t).card → (P.notch t).card = 0 := by
  intro h
  by_contra h'
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h')
  have sub : P.plain t ⊆ {j} :=
    fun i hi => mem_singleton.mpr (P.compatible t ht i hi j hj)
  have le := card_le_card sub
  rw [card_singleton] at le
  omega

/-- Each retained flip can increase the excess of notched over plain
radii, counting only radii beyond the first of each tag, by at most one. -/
theorem TaggedProjection.length_bound (P : TaggedProjection W S) :
    2 * S.card ≤ (supported W S).card + 2 := by
  let F (t : ℕ) : ℤ := ((P.notch t).card - 1 : ℕ) - (((P.plain t).card - 1 : ℕ) : ℤ)
  have step (t : ℕ) (ht : t ∈ range L) :
      F (t+1) - F t ≤ if W.wall t ⊆ S then (1 : ℤ) else 0 := by
    have h := mem_range.mp ht
    split_ifs with e
    · have a := P.remove t h
      have b := P.insert t h
      have c := P.small t h.le
      have d := P.small (t+1) h
      unfold F
      omega
    obtain ⟨a,b⟩ := P.stationary t h e
    simp [F,a,b]
  have h := sum_le_sum step
  rw [sum_range_sub,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  change F L - F 0 ≤ ((supported W S).card : ℤ) at h
  simp only [F,P.start.1,P.start.2,P.finish.1,P.finish.2,card_empty] at h
  omega

private lemma GalleryProjections.single (P : GalleryProjections W) (i : Fin n) :
    ∃ t ∈ range L, W.wall t = {i} := by
  by_contra! bad
  have const (t : ℕ) (ht : t ≤ L) : P.chamber i 0 = P.chamber i t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      apply (ih (by omega)).trans
      by_contra e
      have sub := P.rankOne i t ht e
      exact bad t (mem_range.mpr ht)
        (eq_of_subset_of_card_le sub (by rw [card_singleton]; exact card_pos.mpr (P.nonzero t ht)))
  exact P.opposite i (const L le_rfl)

/-- Reserve a distinct singleton crossing for each vertex. In the short
regime every remaining crossing is supported on every induced circuit. -/
theorem GalleryProjections.common_support (P : GalleryProjections W) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (len : L ≤ n+q-1) :
    ∃ E ⊆ range L, E.card + n = L ∧ ∀ S, InducedCircuit D S →
      S.card = q+1 ∧ E.card + 1 = q ∧ E ⊆ supported W S := by
  choose f hf' he using P.single
  have inj : Function.Injective f := by
    intro i j eq
    exact singleton_injective (by rw [← he,← he,eq])
  let R := univ.image f
  let E := range L \ R
  have sub : R ⊆ range L := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact hf' i
  have card : R.card = n := by simp [R,card_image_of_injective _ inj]
  have ce : E.card + n = L := by
    have a := card_sdiff_add_card_eq_card sub
    rwa [card,card_range] at a
  refine ⟨E,sdiff_subset,ce,fun S hS => ?_⟩
  have a : supported W S \ R ⊆ E := by
    intro t ht
    obtain ⟨ht,htr⟩ := mem_sdiff.mp ht
    exact mem_sdiff.mpr ⟨(mem_filter.mp ht).1,htr⟩
  have b : supported W S ∩ R ⊆ S.image f := by
    intro t ht
    obtain ⟨ht,htr⟩ := mem_inter.mp ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp htr
    have sub' := (mem_filter.mp ht).2
    rw [he] at sub'
    exact mem_image_of_mem _ (singleton_subset_iff.mp sub')
  have upper := card_le_card a
  have lower := (card_le_card b).trans card_image_le
  have add := card_sdiff_add_card_inter (supported W S) R
  have circ := (P.polygon S hS).length_bound
  have large := sinkless_size hf hS.1
  have eq := eq_of_subset_of_card_le a (by omega)
  exact ⟨by omega,by omega,eq ▸ (sdiff_subset : supported W S \ R ⊆ supported W S)⟩

theorem GalleryProjections.feedback (P : GalleryProjections W) (hn : 0 < n)
    (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) (len : L ≤ n+q-1) :
    ∃ r : Fin n, ∀ S : Finset (Fin n), S.Nonempty → r ∉ S →
      ∃ i ∈ S, ∀ j ∈ S, D.adj i j ≠ true := by
  obtain ⟨E,hE,_,he⟩ := P.common_support hq hf len
  have root : ∃ r : Fin n, ∀ S, InducedCircuit D S → r ∈ S := by
    by_cases h : ∃ S, InducedCircuit D S
    · obtain ⟨S,hS⟩ := h
      have c := (he S hS).2.1
      obtain ⟨t,ht⟩ := card_pos.mp (show 0 < E.card by omega)
      obtain ⟨r,hr⟩ := P.nonzero t (mem_range.mp (hE ht))
      exact ⟨r,fun T hT => (mem_filter.mp ((he T hT).2.2 ht)).2 hr⟩
    exact ⟨⟨0,hn⟩,fun T hT => (h ⟨T,hT⟩).elim⟩
  obtain ⟨z,hz⟩ := root
  refine ⟨z,fun S hs hzs => ?_⟩
  by_contra! bad
  obtain ⟨T,sub,hT⟩ := circuit_of_sinkless (D := D) (S := S) ⟨hs,bad⟩
  exact hzs (sub (hz T hT))

theorem ReddeningWord.short_weightedCH (W : ReddeningWord D L) (P : GalleryProjections W)
    (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) (len : L ≤ n+q-1) :
    WeightedBinaryCH q D := by
  obtain ⟨z,hz⟩ := P.feedback hn hq hf len
  exact feedback_vertex_weightedCH hq hf z hz

/-! The endpoint L ≤ n has an elementary matrix-only proof. -/
namespace ReddeningWord

private lemma skew (W : ReddeningWord D L) (t : ℕ) (ht : t ≤ L) :
    ∀ i j, W.B t i j = -W.B t j i := by
  induction t with
  | zero =>
    intro i j
    rw [W.exchange,W.exchange]
    ring
  | succ t ih =>
    intro i j
    rw [W.top _ ht,W.top _ ht]
    by_cases h : i = W.pivot t ∨ j = W.pivot t
    · rw [ite_eq_left h,ite_eq_left h.symm,ih (by omega) i j]
    rw [ite_eq_right h,ite_eq_right (fun e => h (Or.symm e))]
    rw [ih (by omega) i j, ih (by omega) i (W.pivot t), ih (by omega) (W.pivot t) j]
    simp only [mutateEntry,neg_neg]
    ring

private lemma fresh (W : ReddeningWord D L) {t : ℕ} (ht : t ≤ L)
    (x : Fin n) (h : ∀ a < t, W.pivot a ≠ x) (y : Fin n) :
    W.C t x y = if x = y then 1 else 0 := by
  induction t generalizing y with
  | zero => rw [W.initial,Matrix.one_apply]
  | succ t ih =>
    have ne := h t (by omega)
    have e := ih (by omega) (fun a ha => h a (by omega))
    rw [W.bottom _ ht,e (W.pivot t),ite_eq_right (Ne.symm ne)]
    by_cases g : y = W.pivot t
    · subst y
      simp [Ne.symm ne,e (W.pivot t)]
    · simp [g,mutateEntry,e y]

private lemma once (W : ReddeningWord D L) (hl : L ≤ n) :
    0 < L ∧ Set.InjOn W.pivot (↑(range L) : Set ℕ) := by
  have all : (range L).image W.pivot = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    by_contra e
    have h (a : ℕ) (ha : a < L) : W.pivot a ≠ x :=
      fun eq => e (mem_image.mpr ⟨a,mem_range.mpr ha,eq⟩)
    have hh := W.red x x
    rw [W.fresh le_rfl x h x,ite_eq_left rfl] at hh
    omega
  have le := card_image_le (s := range L) (f := W.pivot)
  rw [all,card_univ,Fintype.card_fin,card_range] at le
  exact ⟨by have := (W.pivot 0).isLt; omega,
    card_image_iff.mp (by rw [all,card_univ,Fintype.card_fin,card_range]; omega)⟩

private lemma green (W : ReddeningWord D L) (hl : L ≤ n) (t : ℕ) (ht : t ≤ L)
    (j : Fin n) (hj : ∀ s < t, W.pivot s ≠ j) (i : Fin n) : 0 ≤ W.C t i j := by
  induction t generalizing j with
  | zero => rw [W.initial,Matrix.one_apply]; split <;> omega
  | succ t ih =>
    have ne := hj t (by omega)
    have he := ih (by omega) j (fun s hs => hj s (by omega))
    have hp := ih (by omega) (W.pivot t) (fun s hs eq =>
      hs.ne ((W.once hl).2 (mem_range.mpr (by omega)) (mem_range.mpr ht) eq))
    rw [W.bottom _ ht,ite_eq_right ne.symm,mutateEntry,max_eq_right (neg_nonpos.mpr hp),
      zero_mul,sub_zero]
    exact add_nonneg he (mul_nonneg (le_max_right _ _) (le_max_right _ _))

/-- With at most one mutation per vertex, a last nonsink mutation
would leave a positive coefficient in the final seed. -/
theorem no_repeats_weightedCH (W : ReddeningWord D L) (hl : L ≤ n) (q : ℕ) :
    WeightedBinaryCH q D := by
  obtain ⟨pos,inj⟩ := W.once hl
  let T := (range L).filter fun t => ∃ j, 0 < W.B t (W.pivot t) j
  apply weightedBinaryCH_of_sink (i := W.pivot 0)
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have e := (mem_filter.mp hj).2
  have z : 0 ∈ T := by
    refine mem_filter.mpr ⟨mem_range.mpr pos,j,?_⟩
    simp [W.exchange,e,D.antisymm _ _ e]
  obtain ⟨a,ha,last⟩ := exists_max_image T id ⟨0,z⟩
  obtain ⟨ht, y, hy⟩ := mem_filter.mp ha
  have h := mem_range.mp ht
  let x := W.pivot a
  have ne : y ≠ x := by
    intro eq
    change 0 < W.B a x y at hy
    rw [eq] at hy
    have := W.skew a h.le x x
    omega
  have keep (t : ℕ) (lo : a+1 ≤ t) (hi : t ≤ L) :
      0 < W.B t y x ∧ 0 < W.C t x y := by
    induction t,lo using Nat.le_induction with
    | base =>
      have freshA (s : ℕ) (hs : s < a) : W.pivot s ≠ x :=
        fun eq => hs.ne (inj (mem_range.mpr (by omega)) ht eq)
      constructor
      · rw [W.top a h,ite_eq_left (show y = W.pivot a ∨ x = W.pivot a from Or.inr rfl),W.skew a h.le y x,neg_neg]
        exact hy
      rw [W.bottom a h,ite_eq_right ne,W.fresh h.le x freshA y,ite_eq_right ne.symm,
        W.fresh h.le x freshA (W.pivot a),ite_eq_left (show x = W.pivot a from rfl)]
      rw [mutateEntry,max_eq_left hy.le]
      simp only [max_eq_left (show (0 : ℤ) ≤ 1 by omega),
        max_eq_right (show -(1 : ℤ) ≤ 0 by omega),zero_mul,one_mul,zero_add,sub_zero]
      exact hy
    | succ t lo ih =>
      obtain ⟨a',b'⟩ := ih (by omega)
      have sink (j) : W.B t (W.pivot t) j ≤ 0 := by
        by_contra! p
        have le : t ≤ a := last t (mem_filter.mpr ⟨mem_range.mpr hi,j,p⟩)
        omega
      have nx : x ≠ W.pivot t := fun eq => (show a ≠ t by omega) (inj ht (mem_range.mpr hi) eq)
      have ny : y ≠ W.pivot t := fun eq => a'.not_ge (eq.symm ▸ sink x)
      have g := W.green hl t (by omega) (W.pivot t) (fun s hs eq =>
        hs.ne (inj (mem_range.mpr (by omega)) (mem_range.mpr hi) eq)) x
      constructor
      · rw [W.top t hi,ite_eq_right (not_or.mpr ⟨ny,nx⟩),mutateEntry,
          max_eq_right (sink x),W.skew t (by omega) y (W.pivot t),neg_neg,max_eq_right (sink y)]
        rw [mul_zero,zero_mul,add_zero,sub_zero]
        exact a'
      rw [W.bottom t hi,ite_eq_right ny,mutateEntry,max_eq_right (sink y),
        max_eq_right (neg_nonpos.mpr g),mul_zero,zero_mul,add_zero,sub_zero]
      exact b'
  exact (keep L h le_rfl).2.not_ge (W.red x y)

end ReddeningWord

end DATG.Capstone.QuiverSwitch

namespace DATG.Capstone.QuiverSwitch

open MarkedCore

variable {n q : ℕ} {D : OrientedDigraph n}

private lemma order_mono (D : OrientedDigraph n) (r : Fin n) {i j : ℕ} (h : i ≤ j) :
    intertwinerBall D r i ⊆ intertwinerBall D r j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (fun _ hx => mem_union_left _ hx)

private lemma order_step {x y r : Fin n} {i : ℕ} (hx : x ∈ intertwinerBall D r i)
    (e : D.adj x y = true) : y ∈ intertwinerBall D r (i+1) :=
  mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,e⟩⟩)

private lemma order_walk {p : ℕ → Fin n} (e : ∀ i, D.adj (p i) (p (i+1)) = true)
    {i j : ℕ} (h : i ≤ j) : D.hasWalk (j-i) (p i) (p j) := by
  induction j,h using Nat.le_induction with
  | base => rw [Nat.sub_self]; rfl
  | succ j h ih =>
    rw [Nat.succ_sub h]
    exact binaryWalkAppend ih (show D.hasWalk 1 (p j) (p (j+1)) from ⟨_,e j,rfl⟩)

private lemma order_continue {p : ℕ → Fin n} (e : ∀ i, D.adj (p i) (p (i+1)) = true)
    {i j k : ℕ} {r : Fin n} (h : i ≤ j) (hi : p i ∈ intertwinerBall D r k) :
    p j ∈ intertwinerBall D r (k + (j-i)) := by
  induction j,h using Nat.le_induction with
  | base => rwa [Nat.sub_self,Nat.add_zero]
  | succ j h ih =>
    rw [Nat.succ_sub h,Nat.add_succ]
    exact order_step ih (e j)

private lemma order_distinct (H : InducedGameFailure q D) {p : ℕ → Fin n}
    (e : ∀ i, D.adj (p i) (p (i+1)) = true) {i j : ℕ} (lt : i < j) (hj : j ≤ q) :
    p i ≠ p j := by
  intro eq
  have a := order_walk e lt.le
  rw [eq] at a
  exact H.free ⟨j-i,by omega,by omega,p j,a⟩

private lemma order_forward (H : InducedGameFailure q D) {p : ℕ → Fin n}
    (e : ∀ i, D.adj (p i) (p (i+1)) = true) {i j : ℕ} (hi : i < q)
    (a : D.adj (p i) (p j) = true) : i < j := by
  by_contra! hj
  exact H.free ⟨i-j+1,by omega,by omega,p i,p j,a,order_walk e hj⟩

/-- A first ball of size q forces a full chain of q−1 private arrows.
A second root adds at least two vertices to its union with that ball. -/
theorem two_small_balls_impossible (H : InducedGameFailure q D) (hq : 2 ≤ q)
    (x y : Fin n) (ne : x ≠ y) (a : (intertwinerBall D x (q-1)).card ≤ q)
    (b : (intertwinerBall D x (q-1) ∪ intertwinerBall D y (q-1)).card ≤ q+1) : False := by
  have out (i : Fin n) : ∃ j, D.adj i j = true := by
    by_contra! h
    exact H.bad (weightedBinaryCH_of_sink (i := i) (eq_empty_iff_forall_notMem.mpr
      (fun j hj => h j (mem_filter.mp hj).2)))
  choose f hf using out
  let p (i : ℕ) := f^[i] x
  have e (i : ℕ) : D.adj (p i) (p (i+1)) = true := by
    unfold p
    rw [Function.iterate_succ_apply']
    exact hf _
  let A := intertwinerBall D x (q-1)
  let B := intertwinerBall D y (q-1)
  have inj (k : ℕ) (hk : k ≤ q) : Set.InjOn p (↑(range k) : Set ℕ) := by
    intro i hi j hj eq
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    rcases lt_trichotomy i j with l | l | l
    · exact (order_distinct H e l (by omega) eq).elim
    · exact l
    exact (order_distinct H e l (by omega) eq.symm).elim
  have mem (i : ℕ) : p i ∈ intertwinerBall D x i := by
    induction i with
    | zero => exact mem_singleton.mpr rfl
    | succ i ih => exact order_step ih (e i)
  have sub : (range q).image p ⊆ A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact order_mono D x (by have := mem_range.mp hi; omega : i ≤ q-1) (mem i)
  have size : ((range q).image p).card = q := by rw [card_image_of_injOn (inj q le_rfl),card_range]
  have eq : (range q).image p = A := eq_of_subset_of_card_le sub (a.trans_eq size.symm)
  have full : A.card = q := eq ▸ size
  have repr (z) (hz : z ∈ A) : ∃ i < q, p i = z := by
    rw [← eq] at hz
    obtain ⟨i,hi,h⟩ := mem_image.mp hz
    exact ⟨i,mem_range.mp hi,h⟩
  have stop : p q ∉ A := by
    intro h
    obtain ⟨i,hi,t⟩ := repr _ h
    exact order_distinct H e hi le_rfl t
  have marks (i : ℕ) (hi : i < q-1) : D.outNbrs (p i) = {p (i+1)} := by
    ext z
    constructor
    · intro hz
      have edge := (mem_filter.mp hz).2
      have hz' : z ∈ A := order_mono D x (by omega : i+1 ≤ q-1) (order_step (mem i) edge)
      obtain ⟨j,hj,rfl⟩ := repr _ hz'
      have lt := order_forward H e (by omega) edge
      have j1 : j = i+1 := by
        by_contra bad
        exact stop (order_mono D x (by omega : i+1+(q-j) ≤ q-1)
          (order_continue e hj.le (order_step (mem i) edge)))
      exact mem_singleton.mpr (congrArg p j1)
    intro hz
    rw [mem_singleton.mp hz]
    exact mem_filter.mpr ⟨mem_univ _,e _⟩
  have all : (range (q-1)).image p = markedTails D := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,by rw [marks i (mem_range.mp hi),card_singleton]⟩
    rw [card_image_of_injOn (inj (q-1) (by omega)),card_range]
    have := fewer_than_q H hq
    omega
  have unmarked (z) (hz : z ∉ (range (q-1)).image p) : 1 < (D.outNbrs z).card := by
    rw [all] at hz
    have h : (D.outNbrs z).card ≠ 1 := fun t => hz (mem_filter.mpr ⟨mem_univ _,t⟩)
    have g : (D.outNbrs z).card ≠ 0 :=
      fun t => H.bad (weightedBinaryCH_of_sink (card_eq_zero.mp t))
    omega
  have extra : (B \ A).card ≤ 1 := by
    have k := card_sdiff_add_card_eq_card (show A ⊆ A ∪ B from subset_union_left)
    rw [show (A ∪ B) \ A = B \ A by ext; simp only [mem_sdiff,mem_union]; tauto,full] at k
    change (A ∪ B).card ≤ q+1 at b
    omega
  by_cases hy : y ∈ A
  · obtain ⟨i,hi,eqy⟩ := repr _ hy
    have pos : 0 < i := Nat.pos_of_ne_zero fun h => ne (by subst i; exact eqy)
    have nz : p (q-1) ∉ (range (q-1)).image p := by
      intro h
      obtain ⟨j,hj,g⟩ := mem_image.mp h
      exact order_distinct H e (mem_range.mp hj) (by omega) g
    have sub' : D.outNbrs (p (q-1)) ⊆ B \ A := by
      intro z hz
      have g := (mem_filter.mp hz).2
      have start : p i ∈ intertwinerBall D y 0 := mem_singleton.mpr eqy
      have last := order_continue e (by omega : i ≤ q-1) start
      refine mem_sdiff.mpr ⟨order_mono D y (by omega : 0+(q-1-i)+1 ≤ q-1)
        (order_step last g),fun u => ?_⟩
      obtain ⟨j,hj,rfl⟩ := repr _ u
      have := order_forward H e (by omega) g
      omega
    exact (unmarked _ nz).not_ge ((card_le_card sub').trans extra)
  have ny : y ∉ (range (q-1)).image p := by
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hy (sub (mem_image_of_mem _ (mem_range.mpr (by have := mem_range.mp hi; omega))))
  have sub' : D.outNbrs y ⊆ {x} := by
    intro z hz
    have g := (mem_filter.mp hz).2
    have zy : z ∈ B := order_mono D y (by omega : 0+1 ≤ q-1)
      (order_step (show y ∈ intertwinerBall D y 0 from mem_singleton.mpr rfl) g)
    have my : y ∈ B := order_mono D y (Nat.zero_le _) (mem_singleton.mpr rfl)
    have za : z ∈ A := by
      by_contra h
      have u := card_le_one_iff.mp extra (mem_sdiff.mpr ⟨zy,h⟩) (mem_sdiff.mpr ⟨my,hy⟩)
      rw [u,D.irrefl] at g
      contradiction
    obtain ⟨i,hi,rfl⟩ := repr _ za
    cases i with
    | zero => exact mem_singleton.mpr rfl
    | succ i =>
      have he := marks i (by omega)
      have neq : p i ≠ y := fun u => hy (u ▸ sub (mem_image_of_mem _ (mem_range.mpr (by omega))))
      refine ((H.antichains hq).1 ⟨p i,y,neq,?_⟩).elim
      rw [he]
      exact singleton_subset_iff.mpr hz
  exact (unmarked _ ny).not_ge ((card_le_card sub').trans_eq (card_singleton x))

end DATG.Capstone.QuiverSwitch

namespace DATG.Capstone.QuiverSwitch

open scoped Classical
variable {n m q : ℕ} {D : OrientedDigraph n} {r : Fin n}

variable {L : ℕ}

namespace ReddeningWord

open Matrix

variable (W : ReddeningWord D L)

/-- Sign coherence turns the rectangular mutation into an ordinary
column operation, also at the pivot itself. -/
private lemma column_change (t : ℕ) (ht : t < L)
    (h : (∀ i, 0 ≤ W.C t i (W.pivot t)) ∨ (∀ i, W.C t i (W.pivot t) ≤ 0))
    (j : Fin n) : ∃ a : ℤ, ∀ i, W.C (t+1) i j = W.C t i j + a * W.C t i (W.pivot t) := by
  by_cases hj : j = W.pivot t
  · subst j
    refine ⟨-2,fun i => ?_⟩
    rw [W.bottom t ht,ite_eq_left rfl]
    ring
  rcases h with h|h
  · refine ⟨max (W.B t (W.pivot t) j) 0,fun i => ?_⟩
    rw [W.bottom t ht,ite_eq_right hj,mutateEntry,max_eq_left (h i),
      max_eq_right (neg_nonpos.mpr (h i))]
    ring
  · refine ⟨max (-W.B t (W.pivot t) j) 0,fun i => ?_⟩
    rw [W.bottom t ht,ite_eq_right hj,mutateEntry,max_eq_right (h i),
      max_eq_left (neg_nonneg.mpr (h i))]
    ring

/-- An integral inverse with nonpositive rows of a nonpositive matrix
is a negative permutation. Row coherence suffices to force the sign. -/
private lemma last_frame (G : Matrix (Fin n) (Fin n) ℤ)
    (h : G * (W.C L)ᵀ = 1) (hc : ∀ i j k, G i j < 0 → G i k ≤ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j i, G i (σ j) = if i = j then -1 else 0 := by
  have dot (i j) : ∑ a, G i a * W.C L j a = if i = j then 1 else 0 := by
    simpa only [mul_apply,transpose_apply,one_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) h
  have hit (j) : ∃ a, G j a < 0 ∧ W.C L j a < 0 := by
    by_contra! bad
    have each (a) : G j a * W.C L j a ≤ 0 := by
      rcases lt_or_ge (G j a) 0 with e|e
      · rw [le_antisymm (W.red j a) (bad a e),mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos e (W.red _ _)
    have hh := sum_nonpos (s := univ) fun a _ => each a
    rw [dot,ite_eq_left rfl] at hh
    omega
  choose f hf hg using hit
  have nonpos (i a) : G i a ≤ 0 := hc i _ a (hf i)
  have le (i j) : G i (f j) * W.C L j (f j) ≤ if i = j then 1 else 0 := by
    rw [← dot]
    exact single_le_sum (fun a _ => mul_nonneg_of_nonpos_of_nonpos (nonpos i a) (W.red j a))
      (mem_univ _)
  have value (j i) : G i (f j) = if i = j then -1 else 0 := by
    have e := le i j
    have a : W.C L j (f j) ≤ -1 := by have := hg j; omega
    have b := mul_le_mul_of_nonpos_left a (nonpos i (f j))
    rw [mul_neg_one] at b
    by_cases h' : i = j
    · subst i
      rw [ite_eq_left rfl] at e ⊢
      have := hf j
      omega
    · rw [ite_eq_right h'] at e ⊢
      have := nonpos i (f j)
      omega
  have inj : Function.Injective f := by
    intro a b e
    by_contra ne
    have ha := value a a
    rw [e,value,ite_eq_right ne,ite_eq_left rfl] at ha
    omega
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩,value⟩

/-- Principal coefficients determine the endpoints of the dual frames.
At a single mutation only the pivot column of the frame can move. -/
theorem endpoints (G : ℕ → Matrix (Fin n) (Fin n) ℤ)
    (inv : ∀ t ≤ L, G t * (W.C t)ᵀ = 1)
    (coh : ∀ t ≤ L, ∀ i j k, G t i j < 0 → G t i k ≤ 0)
    (green : ∀ t < L, (∀ i, 0 ≤ W.C t i (W.pivot t)) ∨ (∀ i, W.C t i (W.pivot t) ≤ 0)) :
    G 0 = 1 ∧
    (∀ t < L, ∀ j, j ≠ W.pivot t → ∀ i, G (t+1) i j = G t i j) ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ j i, G L i (σ j) = if i = j then -1 else 0 := by
  refine ⟨by simpa [W.initial] using inv 0 (Nat.zero_le _),?_,
    W.last_frame _ (inv L le_rfl) (coh L le_rfl)⟩
  intro t ht j hj i
  have old : (W.C t)ᵀ * G t = 1 := mul_eq_one_comm.mp (inv t ht.le)
  have fixed (b) : ((W.C (t+1))ᵀ * G t) b j = (1 : Matrix (Fin n) (Fin n) ℤ) b j := by
    obtain ⟨a,ha⟩ := W.column_change t ht (green t ht) b
    calc
      _ = ((W.C t)ᵀ * G t) b j + a * ((W.C t)ᵀ * G t) (W.pivot t) j := by
        simp only [mul_apply,transpose_apply,ha,add_mul,sum_add_distrib,_root_.mul_assoc,← Finset.mul_sum]
      _ = _ := by rw [old,one_apply_ne hj.symm,mul_zero,add_zero]
  calc
    _ = (G (t+1) * (1 : Matrix (Fin n) (Fin n) ℤ)) i j := by rw [Matrix.mul_one]
    _ = (G (t+1) * ((W.C (t+1))ᵀ * G t)) i j := by
      simp only [mul_apply (M := G (t+1)),fixed]
    _ = _ := by rw [← Matrix.mul_assoc,inv _ ht,Matrix.one_mul]

end ReddeningWord

end DATG.Capstone.QuiverSwitch

namespace DATG.Capstone.QuiverSwitch

open scoped Classical
variable {n m q : ℕ} {D : OrientedDigraph n} {r : Fin n}

variable {L : ℕ}

/-! ## A second length test using tropical changes of initial seed

Only row signs at changes of initial seed of depth less than the
cutoff are used. In particular one does not need to project any
crossing onto the scattering diagram of an induced polygon.
-/
namespace Tropical

open Matrix

def changeB (B : Matrix (Fin n) (Fin n) ℤ) (x : Fin n) :=
  Matrix.of fun i j => if i = x ∨ j = x then -B i j else mutateEntry (B i j) (B i x) (B x j)

def changeG (B G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n) :=
  Matrix.of fun i j => if i = x then -G i j else mutateEntry (G i j) (B i x) (G x j)

/-- Row sign coherence in every tropical chart of at most the given depth. -/
def ChartSigns (B G : Matrix (Fin n) (Fin n) ℤ) : ℕ → Prop
  | 0 => ∀ i j h, G i j < 0 → G i h ≤ 0
  | k+1 => (∀ i j h, G i j < 0 → G i h ≤ 0) ∧
      ∀ x, ChartSigns (changeB B x) (changeG B G x) k

structure ClusterSigns (q : ℕ) (W : ReddeningWord D L) (G : ℕ → Matrix (Fin n) (Fin n) ℤ) : Prop where
  dual : ∀ t ≤ L, G t * (W.C t)ᵀ = 1
  column : ∀ t < L, (∀ i, 0 ≤ W.C t i (W.pivot t)) ∨ (∀ i, W.C t i (W.pivot t) ≤ 0)
  rows : ∀ t ≤ L, ChartSigns (W.B 0) (G t) (q-1)

variable {B G : Matrix (Fin n) (Fin n) ℤ} {x j u v : Fin n} {k l : ℕ}

private lemma here (h : ChartSigns B G k) : ∀ i j h, G i j < 0 → G i h ≤ 0 := by
  cases k with
  | zero => exact h
  | succ k => rw [ChartSigns] at h; exact h.1

private def near (D : OrientedDigraph n) (x : Fin n) (k : ℕ) (i : Fin n) :=
  ∃ t ≤ k, D.hasWalk t x i

private lemma incompatible (h : ChartSigns B G l) (hf : ¬ D.hasDirectedCycleLe q)
    (hkl : k ≤ l) (hk : k < q) (p : D.hasWalk k x j)
    (matchB : ∀ i, near D x k i → ∀ z, near D x k z →
      B i z = (if D.adj i z then 1 else 0) - (if D.adj z i then 1 else 0))
    (neg : G x u < 0) (weak : ∀ i, near D x k i → G i u ≤ 0)
    (old : ∀ i, G i v = if i = j then 1 else 0) : False := by
  induction k generalizing l x B G with
  | zero =>
    change x = j at p
    have a := here h x u v neg
    rw [old,ite_eq_left p] at a
    omega
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      obtain ⟨y,xy,p⟩ := p
      have sub (i) (hi : near D y k i) : near D x (k+1) i := by
        obtain ⟨t,ht,p⟩ := hi
        exact ⟨t+1,by omega,y,xy,p⟩
      have no (i) (hi : near D y k i) : i ≠ x ∧ D.adj i x ≠ true := by
        obtain ⟨t,ht,w⟩ := hi
        refine ⟨fun eq => hf ⟨t+1,by omega,by omega,x,y,xy,eq ▸ w⟩,fun a => ?_⟩
        exact hf ⟨t+1+1,by omega,by omega,i,x,a,y,xy,w⟩
      have root : near D x (k+1) x := ⟨0,by omega,rfl⟩
      have sign (i) (hi : near D y k i) : B i x ≤ 0 ∧ 0 ≤ B x i := by
        rw [matchB _ (sub i hi) _ root,matchB _ root _ (sub i hi),ite_eq_right (no _ hi).2]
        split <;> omega
      have xj := (no j ⟨k,le_rfl,p⟩).1.symm
      rw [ChartSigns] at h
      apply ih (h.2 x) (by omega) (by omega) p
      · intro i hi z hz
        rw [changeB,Matrix.of_apply,ite_eq_right (not_or.mpr ⟨(no _ hi).1,(no _ hz).1⟩),
          mutateEntry,max_eq_right (sign i hi).1,max_eq_right (neg_nonpos.mpr (sign z hz).2),
          zero_mul,mul_zero,add_zero,sub_zero]
        exact matchB _ (sub _ hi) _ (sub _ hz)
      · have yy : near D y k y := ⟨0,by omega,rfl⟩
        have byx : B y x = -1 := by
          rw [matchB _ (sub _ yy) _ root]
          simp [xy,D.antisymm x y xy]
        rw [changeG,Matrix.of_apply,ite_eq_right (no _ yy).1,mutateEntry,byx]
        have := weak _ (sub _ yy)
        rw [max_eq_right (show (-1 : ℤ) ≤ 0 by omega),neg_neg,
          max_eq_left (show (0 : ℤ) ≤ 1 by omega),zero_mul,one_mul,add_zero]
        omega
      · intro i hi
        rw [changeG,Matrix.of_apply,ite_eq_right (no _ hi).1,mutateEntry,
          max_eq_right (sign i hi).1,zero_mul,add_zero]
        exact sub_nonpos.mpr ((weak _ (sub _ hi)).trans
          (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
      intro i
      rw [changeG,Matrix.of_apply,old x,ite_eq_right xj,old i]
      by_cases e : i = x
      · simp [e,xj]
      simp [e,mutateEntry]

/-- A final negative basis column is incompatible with any surviving initial
basis column in its forward ball. -/
theorem short_path (W : ReddeningWord D L) (hf : ¬ D.hasDirectedCycleLe q)
    (h : ChartSigns (W.B 0) G (q-1)) (hk : k < q) (p : D.hasWalk k x j)
    (final : ∀ i, G i u = if i = x then -1 else 0)
    (old : ∀ i, G i v = if i = j then 1 else 0) : False :=
  incompatible (u := u) (v := v) h hf (by omega) hk p (fun i _ z _ => W.exchange i z)
    (by simp [final]) (fun i _ => by rw [final]; split <;> omega) old

end Tropical
end DATG.Capstone.QuiverSwitch

namespace DATG.Capstone.QuiverSwitch.Tropical

open scoped Classical
variable {n m q L : ℕ} {D : OrientedDigraph n}

private lemma within {f : Fin m → Fin n} {x z : Fin m} {k : ℕ}
    (h : z ∈ intertwinerBall (binaryInduce D f) x k) :
    ∃ l ≤ k, D.hasWalk l (f x) (f z) := by
  induction k generalizing z with
  | zero =>
    rw [intertwinerBall,mem_singleton] at h
    subst z; exact ⟨0,le_rfl,rfl⟩
  | succ k ih =>
    rcases mem_union.mp h with hz | hz
    · obtain ⟨l,hl,p⟩ := ih hz
      exact ⟨l,by omega,p⟩
    obtain ⟨y,hy,e⟩ := mem_biUnion.mp hz
    obtain ⟨l,hl,p⟩ := ih hy
    exact ⟨l+1,by omega,binaryWalkAppend p (show D.hasWalk 1 (f y) (f z) from
      ⟨_,(mem_filter.mp e).2,rfl⟩)⟩

/-- The last change of each final column gives an injective time stamp.
At each time the number of initial columns lost minus final columns
already fixed is at most the excess of the word length over the order. -/
private lemma times (W : ReddeningWord D L) (hf : ¬ D.hasDirectedCycleLe q)
    (hq : 2 ≤ q) (len : L ≤ n+q-1) (G : ℕ → Matrix (Fin n) (Fin n) ℤ)
    (start : G 0 = 1) (step : ∀ t < L, ∀ j, j ≠ W.pivot t → ∀ i, G (t+1) i j = G t i j)
    (σ : Equiv.Perm (Fin n)) (last : ∀ j i, G L i (σ j) = if i = j then -1 else 0)
    (rows : ∀ t ≤ L, ChartSigns (W.B 0) (G t) (q-1)) :
    ∃ τ : Fin n → ℕ, Function.Injective τ ∧ ∀ x, τ x < L ∧
      ∀ S : Finset (Fin n), (∀ z ∈ S, ∃ y, τ y ≤ τ x ∧ ∃ k < q, D.hasWalk k y z) →
        S.card ≤ (S.filter (fun z => τ z ≤ τ x)).card + (q-1) := by
  let seen (t) := (range t).image W.pivot
  have old (t : ℕ) (ht : t ≤ L) (z) (hz : z ∉ seen t) (i) :
      G t i z = if i = z then 1 else 0 := by
    induction t with
    | zero => rw [start,Matrix.one_apply]
    | succ t ih =>
      have ne : z ≠ W.pivot t := fun e => hz (mem_image.mpr ⟨t,mem_range.mpr (by omega),e.symm⟩)
      rw [step t ht _ ne]
      exact ih (by omega) (fun h => hz (image_subset_image (range_mono (by omega)) h))
  have occ (j) : ((range L).filter (fun t => W.pivot t = σ j)).Nonempty := by
    by_contra no
    have nz : σ j ∉ seen L := by
      intro mem
      obtain ⟨t,ht,eq⟩ := mem_image.mp mem
      exact no ⟨t,mem_filter.mpr ⟨ht,eq⟩⟩
    have bad := old L le_rfl _ nz (σ j)
    rw [last,ite_eq_left rfl] at bad
    split at bad <;> omega
  choose τ hτ hm using fun j => exists_max_image _ id (occ j)
  have lt (j) : τ j < L := mem_range.mp (mem_filter.mp (hτ j)).1
  have hit (j) : W.pivot (τ j) = σ j := (mem_filter.mp (hτ j)).2
  have inj : Function.Injective τ := fun i j e => σ.injective (by rw [← hit,← hit,e])
  have frozen (t) (ht : t ≤ L) (y) (hy : τ y < t) (i) :
      G t i (σ y) = if i = y then -1 else 0 := by
    have keep (k) (h : t ≤ k) (h' : k ≤ L) : G k i (σ y) = G t i (σ y) := by
      induction k,h using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have ne : σ y ≠ W.pivot k := by
          intro e
          have le : k ≤ τ y := hm y k (mem_filter.mpr ⟨mem_range.mpr h',e.symm⟩)
          omega
        rw [step k h' _ ne,ih (by omega)]
    rw [← keep L ht le_rfl,last]

  refine ⟨τ,inj,fun x => ⟨lt x,fun S reach => ?_⟩⟩
  let t := τ x + 1
  let finished := univ.filter fun z => τ z ≤ τ x
  have ht : t ≤ L := lt x
  have seen_of (z y) (hy : τ y ≤ τ x) {k} (hk : k < q) (p : D.hasWalk k y z) :
      z ∈ seen t := by
    by_contra miss
    exact short_path W hf (rows t ht) hk p (frozen t ht y (by unfold t; omega)) (old t ht z miss)
  have sub : finished ⊆ seen t := fun z hz =>
    seen_of z z (mem_filter.mp hz).2 (by omega : 0 < q) rfl
  have seenS : S ⊆ seen t := by
    intro z hz
    obtain ⟨y,hy,k,hk,p⟩ := reach z hz
    exact seen_of z y hy hk p
  have bound : (finishedᶜ).image τ ⊆ range L \ range t := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact mem_sdiff.mpr ⟨mem_range.mpr (lt z),fun h =>
      mem_compl.mp hz (mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ (mem_range.mp h)⟩)⟩
  have c := card_le_card bound
  rw [card_image_of_injective _ inj,card_compl,Fintype.card_fin,
    card_sdiff_of_subset (range_mono ht),card_range,card_range] at c
  have e : (seen t).card ≤ t := card_image_le.trans_eq (card_range t)
  have d := card_le_card (show S \ finished ⊆ seen t \ finished from
    fun z hz => mem_sdiff.mpr ⟨seenS (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩)
  rw [card_sdiff_of_subset sub] at d
  have eq : S.filter (fun z => τ z ≤ τ x) = S ∩ finished := by ext; simp [finished]
  rw [eq]
  have := card_sdiff_add_card_inter S finished
  omega

theorem two_balls (W : ReddeningWord D L) (hf : ¬ D.hasDirectedCycleLe q)
    (hq : 2 ≤ q) (len : L ≤ n+q-1) (G : ℕ → Matrix (Fin n) (Fin n) ℤ)
    (start : G 0 = 1) (step : ∀ t < L, ∀ j, j ≠ W.pivot t → ∀ i, G (t+1) i j = G t i j)
    (σ : Equiv.Perm (Fin n)) (last : ∀ j i, G L i (σ j) = if i = j then -1 else 0)
    (rows : ∀ t ≤ L, ChartSigns (W.B 0) (G t) (q-1)) (f : Fin m → Fin n)
    (hi : Function.Injective f) (hm : 2 ≤ m) :
    ∃ x y : Fin m, x ≠ y ∧ (intertwinerBall (binaryInduce D f) x (q-1)).card ≤ q ∧
      (intertwinerBall (binaryInduce D f) x (q-1) ∪
        intertwinerBall (binaryInduce D f) y (q-1)).card ≤ q+1 := by
  obtain ⟨τ,inj,b⟩ := times W hf hq len G start step σ last rows
  let T i := τ (f i)
  let B i := intertwinerBall (binaryInduce D f) i (q-1)
  obtain ⟨x,hx,minx⟩ := exists_min_image univ T ⟨⟨0,by omega⟩,mem_univ _⟩
  have ne : (univ.erase x).Nonempty := by
    rw [← card_pos,card_erase_of_mem hx,card_univ,Fintype.card_fin]; omega
  obtain ⟨y,hy,miny⟩ := exists_min_image _ T ne
  have bound (i) (S : Finset (Fin m)) (h : ∀ z ∈ S, ∃ a, T a ≤ T i ∧ z ∈ B a) :
      S.card ≤ ((S.image f).filter (fun z => τ z ≤ T i)).card + (q-1) := by
    rw [← card_image_of_injective S hi]
    apply (b (f i)).2
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨a,le,p⟩ := h u hu
    obtain ⟨k,hk,w⟩ := within p
    exact ⟨f a,le,k,by omega,w⟩
  refine ⟨x,y,(mem_erase.mp hy).1.symm,?_,?_⟩
  · have l := bound x (B x) (fun z hz => ⟨x,le_rfl,hz⟩)
    have s : ((B x).image f).filter (fun z => τ z ≤ T x) ⊆ {f x} := by
      intro z hz
      obtain ⟨h,e⟩ := mem_filter.mp hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_singleton.mpr (inj (le_antisymm e (minx j (mem_univ _))))
    have hi' := card_le_card s
    rw [card_singleton] at hi'
    change (B x).card ≤ q
    omega
  have l := bound y (B x ∪ B y) fun z hz => (mem_union.mp hz).elim
    (fun a => ⟨x,minx y (mem_univ _),a⟩) (fun a => ⟨y,le_rfl,a⟩)
  have s : ((B x ∪ B y).image f).filter (fun z => τ z ≤ T y) ⊆ {f x, f y} := by
    intro z hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    by_cases eq : j = x
    · simp [eq]
    exact mem_insert_of_mem (mem_singleton.mpr (inj (le_antisymm e
      (miny j (mem_erase.mpr ⟨eq,mem_univ _⟩)))))
  have hi' := (card_le_card s).trans (card_insert_le _ _)
  rw [card_singleton] at hi'
  change (B x ∪ B y).card ≤ q+1
  omega

end DATG.Capstone.QuiverSwitch.Tropical

namespace DATG.Capstone.QuiverSwitch.Tropical

variable {n q L : ℕ} {D : OrientedDigraph n}

/-- A second proof of the short-word criterion. It uses tropical duality
and sign coherence through depth q−1, without polygon projections. -/
theorem ClusterSigns.weightedCH {W : ReddeningWord D L}
    {G : ℕ → Matrix (Fin n) (Fin n) ℤ} (s : ClusterSigns q W G)
    (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) (len : L ≤ n+q-1) :
    WeightedBinaryCH q D := by
  by_contra bad
  obtain ⟨m,f,hi,h⟩ := inducedGameFailure_exists hn hf bad
  obtain ⟨start,step,σ,last⟩ := W.endpoints G s.dual (fun t ht => here (s.rows t ht)) s.column
  obtain ⟨x,y,ne,a,b⟩ := two_balls W hf hq len G start step σ last s.rows f hi
    (hq.trans h.order.le)
  exact two_small_balls_impossible h hq x y ne a b

end DATG.Capstone.QuiverSwitch.Tropical

namespace DATG.Capstone.AlternatingHall

open scoped Classical
noncomputable section
variable {n q : ℕ} {D : OrientedDigraph n} {μ : Fin n → ℝ}

def F (D : OrientedDigraph n) (x : Fin n) := insert x (D.outNbrs x)
def C (D : OrientedDigraph n) (x : Fin n) := univ.filter fun y => ¬ Disjoint (F D x) (F D y)

private lemma self (D : OrientedDigraph n) (x) : x ∈ C D x :=
  mem_filter.mpr ⟨mem_univ _,not_disjoint_iff.mpr ⟨x,mem_insert_self _ _,mem_insert_self _ _⟩⟩

/-- Local Hall inequalities on the two steps, with the first layer a singleton.
In the reverse condition the only nonempty test subset is the singleton itself. -/
structure Factors (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) (a b : ℝ) : Prop where
  forward_one : 1 ≤ a
  backward_one : 1 ≤ b
  forward : ∀ u ∈ F D x, ∀ T : Finset (Fin n), (∀ y ∈ T, u ∈ F D y) →
    (∑ y ∈ T, μ y) ≤ a * ∑ v ∈ (F D x).filter (fun v => ∃ y ∈ T, v ∈ F D y), μ v
  backward : ∀ y ∈ C D x, μ x ≤ b * ∑ u ∈ F D x ∩ F D y, μ u

def P (D : OrientedDigraph n) (μ a b : Fin n → ℝ) (x : Fin n) :=
  ((∑ u ∈ F D x, μ u) / μ x)^2 * a x * b x

theorem growth (hm : ∀ x, 0 < μ x) {x : Fin n} {a b : Fin n → ℝ}
    (h : Factors D μ x (a x) (b x)) : (∑ y ∈ C D x, μ y) ≤ P D μ a b x * μ x := by
  have a0 : 0 ≤ a x := zero_le_one.trans h.forward_one
  have b0 : 0 ≤ b x := zero_le_one.trans h.backward_one
  have forward (u) (hu : u ∈ F D x) :
      (∑ y ∈ (C D x).filter (fun y => u ∈ F D y), μ y) ≤ a x * ∑ v ∈ F D x, μ v :=
    (h.forward u hu _ fun _ hy => (mem_filter.mp hy).2).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i _ _ => (hm i).le)) a0)
  have aux : (∑ y ∈ C D x, μ y * ∑ u ∈ F D x ∩ F D y, μ u) ≤
      (∑ u ∈ F D x, μ u) * (a x * ∑ v ∈ F D x, μ v) := by
    have eq (y) : F D x ∩ F D y = (F D x).filter (· ∈ F D y) := by ext; simp
    conv_lhs => simp only [eq,sum_filter,Finset.mul_sum,mul_ite,mul_zero]
    rw [sum_comm,Finset.sum_mul]
    refine sum_le_sum fun u hu => ?_
    have l := mul_le_mul_of_nonneg_left (forward u hu) (hm u).le
    simpa only [sum_filter,Finset.mul_sum,mul_ite,mul_zero,mul_comm] using l
  have l := sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h.backward y hy) (hm y).le
  simp_rw [mul_left_comm (μ _) (b x),← Finset.mul_sum,← Finset.sum_mul] at l
  apply le_of_mul_le_mul_right _ (hm x)
  apply (l.trans (mul_le_mul_of_nonneg_left aux b0)).trans
  unfold P
  have hx := (hm x).ne'
  field_simp
  exact le_of_eq (by ring)

/-- Greedy deletion at minimum competing mass gives the weighted independent-set
bound without introducing random exponential clocks. -/
theorem selection (D : OrientedDigraph n) (hm : ∀ x, 0 < μ x) (S : Finset (Fin n)) :
    ∃ T ⊆ S, (T : Set (Fin n)).PairwiseDisjoint (F D) ∧
      ∑ x ∈ S, μ x / (∑ y ∈ C D x, μ y) ≤ (T.card : ℝ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | he
    · exact ⟨∅,empty_subset _,by simp,by simp [he]⟩
    let m (x) := ∑ y ∈ C D x, μ y
    obtain ⟨x,hx,hmin⟩ := exists_min_image S m he
    have mx : 0 < m x := sum_pos (fun i _ => hm i) ⟨_,self D x⟩
    let A := S ∩ C D x
    have ha : A ⊆ S := inter_subset_left
    have xa : x ∈ A := mem_inter.mpr ⟨hx,self D x⟩
    obtain ⟨T,ht,hd,hb⟩ := ih (S \ A) ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub hx)).2 xa⟩
    have nt : x ∉ T := fun h => (mem_sdiff.mp (ht h)).2 xa
    have dis (y) (hy : y ∈ T) : Disjoint (F D x) (F D y) := by
      obtain ⟨hs,hn⟩ := mem_sdiff.mp (ht hy)
      exact of_not_not fun h => hn (mem_inter.mpr ⟨hs,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    refine ⟨insert x T,insert_subset hx (ht.trans sdiff_subset),?_,?_⟩
    · intro i hi j hj ne
      rcases mem_insert.mp hi with rfl | hii
      · exact dis _ ((mem_insert.mp hj).resolve_left ne.symm)
      rcases mem_insert.mp hj with rfl | hj
      · exact (dis _ hii).symm
      exact hd hii hj ne
    rw [card_insert_of_notMem nt,Nat.cast_add,Nat.cast_one,← sum_sdiff ha]
    apply add_le_add hb
    calc
      _ ≤ ∑ y ∈ A, μ y / m x :=
        sum_le_sum fun y hy => div_le_div_of_nonneg_left (hm y).le mx (hmin y (ha hy))
      _ ≤ 1 := by
        rw [← sum_div,div_le_one mx]
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => (hm i).le)

theorem packing_bound (hn : 0 < n) (hq : 2 ≤ q) {a b : Fin n → ℝ}
    (hm : ∀ x, 0 < μ x) (h : ∀ x, Factors D μ x (a x) (b x)) :
    pathGameValue q D hn ≤ (q : ℝ) / ⌈∑ x, (P D μ a b x)⁻¹⌉₊ := by
  obtain ⟨S,_,hd,hs⟩ := selection D hm univ
  have pos (x) : 0 < ∑ y ∈ C D x, μ y := sum_pos (fun i _ => hm i) ⟨_,self D x⟩
  have pp (x) : 0 < P D μ a b x :=
    pos_of_mul_pos_left ((pos x).trans_le (growth hm (h x))) (hm x).le
  have le : ⌈∑ x, (P D μ a b x)⁻¹⌉₊ ≤ S.card := by
    apply Nat.ceil_le.mpr
    refine le_trans (sum_le_sum fun i _ => ?_) hs
    rw [inv_eq_one_div,div_le_div_iff₀ (pp i) (pos i),one_mul,mul_comm (μ i)]
    exact growth hm (h i)
  have ht : 0 < ∑ x, (P D μ a b x)⁻¹ :=
    sum_pos (fun x _ => inv_pos.mpr (pp x)) ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨w,hw,floor⟩ := (binaryGame_attains q D hn).1
  have l (x) : pathGameValue q D hn ≤ q * ∑ y ∈ F D x, w y := by
    apply (floor x).trans
    rw [F,sum_insert (by simp [OrientedDigraph.outNbrs,D.irrefl]),mul_add,binaryRowScore]
    exact add_le_add_left (le_mul_of_one_le_left (hw.1 x) (by exact_mod_cast
      (show 1 ≤ q by omega))) _
  have v := sum_le_sum (s := S) fun x _ => l x
  rw [sum_const,nsmul_eq_mul,← mul_sum,← sum_biUnion hd] at v
  have tot := (sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ (S.biUnion (F D)))
    fun i _ _ => hw.1 i).trans_eq hw.2
  have ht' := Nat.ceil_pos.mpr ht
  apply (le_div_iff₀' (by exact_mod_cast ht')).mpr
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (binaryGame_pos q D hn).le).trans
  exact v.trans (mul_le_of_le_one_right (Nat.cast_nonneg q) tot)

theorem weightedCH (hn : 0 < n) (hq : 2 ≤ q) {a b : Fin n → ℝ}
    (hm : ∀ x, 0 < μ x) (h : ∀ x, Factors D μ x (a x) (b x))
    (ht : (q : ℝ) - 1 < ∑ x, (P D μ a b x)⁻¹) : WeightedBinaryCH q D := by
  refine (pathGameValue_le_one_iff hn).mp ((packing_bound hn hq hm h).trans ?_)
  have le : q ≤ ⌈∑ x, (P D μ a b x)⁻¹⌉₊ := by
    have l := ht.trans_le (Nat.le_ceil _)
    have e : (q : ℝ) < (⌈∑ x, (P D μ a b x)⁻¹⌉₊ : ℝ) + 1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast e)
  exact (div_le_one (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < q) le))).mpr
    (Nat.cast_le.mpr le)

end
end DATG.Capstone.AlternatingHall

namespace DATG.Capstone.Orbital

open scoped Classical
noncomputable section
variable {n q : ℕ} {D : OrientedDigraph n} {G : Type*} [Group G] [Fintype G]
  (σ : G →* Equiv.Perm (Fin n))

def miss (D : OrientedDigraph n) (x y : Fin n) :=
  univ.filter fun g => D.adj (σ g x) (σ g y) ≠ true

def average (D : OrientedDigraph n) (x y : Fin n) : ℝ :=
  1 - (miss σ D x y).card / (Fintype.card G : ℝ)

def Frequent (q : ℕ) (D : OrientedDigraph n) (x y : Fin n) :=
  q * (miss σ D x y).card < Fintype.card G

theorem frequent_iff (hq : 2 ≤ q) (D : OrientedDigraph n) (x y : Fin n) :
    Frequent σ q D x y ↔ 1 - 1 / (q : ℝ) < average σ D x y := by
  have a : (0 : ℝ) < Fintype.card G := by positivity
  have b : (0 : ℝ) < q := by positivity
  rw [average,sub_lt_sub_iff_left,div_lt_div_iff₀ a b,one_mul,mul_comm]
  unfold Frequent
  norm_cast

private lemma invariant (q : ℕ) (D : OrientedDigraph n) (g : G) (x y) :
    Frequent σ q D (σ g x) (σ g y) ↔ Frequent σ q D x y := by
  have e : (miss σ D (σ g x) (σ g y)).image (· * g) = miss σ D x y := by
    ext h
    simp only [mem_image,miss,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
    intro hh
    exact ⟨h*g⁻¹,by simpa using hh,inv_mul_cancel_right _ _⟩
  unfold Frequent
  rw [← e,card_image_of_injective _ (mul_left_injective g)]

def threshold (hq : 2 ≤ q) (D : OrientedDigraph n) : OrientedDigraph n where
  adj i j := decide (Frequent σ q D i j)
  irrefl i := by
    have a : Fintype.card G ≤ q * Fintype.card G := Nat.le_mul_of_pos_left _ (by omega)
    simp [Frequent,miss,D.irrefl,not_lt.mpr a]
  antisymm i j h := by
    rw [decide_eq_false_iff_not]
    have a : Frequent σ q D i j := of_decide_eq_true h
    intro b
    have cov : univ ⊆ miss σ D i j ∪ miss σ D j i := by
      intro g _
      by_cases e : D.adj (σ g i) (σ g j) = true
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [D.antisymm _ _ e]; decide⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    have k := (card_le_card cov).trans (card_union_le _ _)
    rw [card_univ] at k
    unfold Frequent at a b
    have u := (Nat.mul_le_mul_right _ hq).trans_lt a
    have v := (Nat.mul_le_mul_right _ hq).trans_lt b
    omega

variable {σ}

theorem threshold_free (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) :
    ¬ (threshold σ hq D).hasDirectedCycleLe q := by
  have walk {k i j} (w : (threshold σ hq D).hasWalk k i j) :
      ∃ B : Finset G, (0 < k → q * B.card < k * Fintype.card G) ∧
        q * B.card ≤ k * Fintype.card G ∧ ∀ g ∉ B, D.hasWalk k (σ g i) (σ g j) := by
    induction k generalizing i with
    | zero =>
      have e : i = j := w
      exact ⟨∅,by simp,by simp,fun _ _ => congrArg _ e⟩
    | succ k ih =>
      obtain ⟨z,e,t⟩ := w
      have a : Frequent σ q D i z := of_decide_eq_true e
      obtain ⟨B,_,b,c⟩ := ih t
      have l : q * (B ∪ miss σ D i z).card < (k+1) * Fintype.card G := by
        apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_union_le _ _))
        rw [Nat.mul_add,Nat.succ_mul]
        exact Nat.add_lt_add_of_le_of_lt b a
      refine ⟨_,fun _ => l,l.le,fun g h => ⟨σ g z,?_,c g fun hg => h (mem_union_left _ hg)⟩⟩
      exact of_not_not fun ne => h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ne⟩))
  rintro ⟨k,hk,le,x,w⟩
  obtain ⟨B,l,_,b⟩ := walk w
  have h : ¬ (univ : Finset G) ⊆ B := by
    intro a
    have c := card_le_card a
    rw [card_univ] at c
    exact (l hk).not_ge (Nat.mul_le_mul le c)
  obtain ⟨g,_,hg⟩ := not_subset.mp h
  exact hf ⟨k,hk,le,σ g x,b g hg⟩

theorem transports (hq : 2 ≤ q) (D : OrientedDigraph n) (r : Fin n)
    (ht : ∀ i, ∃ g, σ g r = i) (i) :
    ∃ L, PositiveRootIntertwiner (threshold σ hq D) r i L := by
  obtain ⟨g,hg⟩ := ht i
  refine ⟨_,positiveRootIntertwiner_of_automorphism (σ g) ?_ hg⟩
  intro x y
  simp [threshold,invariant]

theorem ball_growth (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n)
    (ht : ∀ i, ∃ g, σ g r = i) (x : Fin n) {j : ℕ} (hj : j ≤ q) :
    j * (threshold σ hq D).outDeg r + 1 ≤ (intertwinerBall (threshold σ hq D) x j).card := by
  induction j with
  | zero => simp [intertwinerBall]
  | succ j ih =>
    have hs := positiveRootIntertwiners_shell_growth r (transports hq D r ht)
      (threshold_free hq hf) x hj
    have sub : intertwinerBall (threshold σ hq D) x j ⊆
        intertwinerBall (threshold σ hq D) x (j+1) := subset_union_left
    have he := card_sdiff_add_card_eq_card sub
    have a := ih (by omega)
    rw [Nat.succ_mul]
    omega

def good (D H : OrientedDigraph n) := univ.filter fun x => D.outNbrs x ⊆ H.outNbrs x

/-- Sum over actual arcs of their probability of being lost in the orbit. -/
def loss (σ : G →* Equiv.Perm (Fin n)) (D : OrientedDigraph n) :=
  ∑ x, ∑ y ∈ D.outNbrs x, (1 - average σ D x y)

theorem exceptions (hq : 2 ≤ q) (D : OrientedDigraph n) :
    (((good D (threshold σ hq D))ᶜ).card : ℝ) ≤ q * loss σ D := by
  let U := good D (threshold σ hq D)
  have nn (x y) : 0 ≤ 1 - average σ D x y := by
    rw [average,sub_sub_cancel]
    positivity
  rw [loss,Finset.mul_sum]
  calc
    _ = ∑ _ ∈ Uᶜ, (1 : ℝ) := by simp [U]
    _ ≤ ∑ x ∈ Uᶜ, (q : ℝ) * ∑ y ∈ D.outNbrs x, (1 - average σ D x y) := by
      refine sum_le_sum fun x hx => ?_
      have e : ¬ D.outNbrs x ⊆ (threshold σ hq D).outNbrs x :=
        fun a => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,a⟩)
      obtain ⟨y,hy,b⟩ := not_subset.mp e
      have bad : ¬ Frequent σ q D x y :=
        fun a => b (mem_filter.mpr ⟨mem_univ _,decide_eq_true a⟩)
      have p : (0 : ℝ) < q := by positivity
      have l := not_lt.mp (mt (frequent_iff σ hq D x y).mpr bad)
      apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum
        (f := fun z => 1 - average σ D x z) (fun z _ => nn x z) hy) p.le)
      exact (div_le_iff₀' p).mp (by linarith)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun y _ => nn _ y)

theorem exceptional_rows (hn : 0 < n) (hq : 2 ≤ q) (_hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) (ht : ∀ i, ∃ g, σ g r = i)
    (h : (good D (threshold σ hq D)).Nonempty) :
    pathGameValue q D hn ≤ (1 + (q : ℝ) * (threshold σ hq D).outDeg r) /
      (good D (threshold σ hq D)).card := by
  let H := threshold σ hq D
  let U := good D H
  have reg := positiveRootIntertwiners_doublyRegular r (transports hq D r ht)
  have hc : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr h
  obtain ⟨w,hw,floor⟩ := (binaryGame_attains q D hn).1
  apply (le_div_iff₀' hc).mpr
  have row (i) (hi : i ∈ U) : pathGameValue q D hn ≤ binaryRowScore q H w i :=
    (floor i).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (mem_filter.mp hi).2 (fun j _ _ => hw.1 j))
      (Nat.cast_nonneg q)) _)
  have l := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at l
  apply l.trans
  have a := sum_le_sum_of_subset_of_nonneg (f := binaryRowScore q H w) (subset_univ U)
    (fun i _ _ => add_nonneg (hw.1 i) (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun j _ => hw.1 j)))
  apply a.trans
  have e := binary_score_pairing H q (fun _ => 1) w
  have d (j) : (H.inNbrs j).card = H.outDeg r := reg.2 j
  simp only [one_mul,sum_const,nsmul_eq_mul,d,mul_one,← Finset.mul_sum,hw.2] at e
  exact e.le

theorem weightedCH (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n)
    (ht : ∀ i, ∃ g, σ g r = i)
    (h : 1 + q * (threshold σ hq D).outDeg r ≤ (good D (threshold σ hq D)).card) :
    WeightedBinaryCH q D := by
  have p := lt_of_lt_of_le (by omega : 0 < 1 + q * (threshold σ hq D).outDeg r) h
  apply (pathGameValue_le_one_iff (Fin.pos r)).mp
  exact (exceptional_rows (Fin.pos r) hq hf r ht (card_pos.mp p)).trans
    ((div_le_one (by exact_mod_cast p)).mpr (by exact_mod_cast h))

end
end DATG.Capstone.Orbital

namespace DATG.Capstone.Orbital

open scoped Classical
noncomputable section

variable {n q : ℕ} {D : OrientedDigraph n} {G : Type*} [Group G] [Fintype G]
  (σ : G →* Equiv.Perm (Fin n))

theorem average_eq (D : OrientedDigraph n) (x y : Fin n) :
    average σ D x y = (∑ g, D.adjMat (σ g x) (σ g y)) / Fintype.card G := by
  have hc : (0 : ℝ) < Fintype.card G := by positivity
  have eq : (∑ g, D.adjMat (σ g x) (σ g y)) + ((miss σ D x y).card : ℝ) =
      Fintype.card G := by
    rw [miss,← sum_boole,← sum_add_distrib]
    have pt (g) : D.adjMat (σ g x) (σ g y) +
        (if D.adj (σ g x) (σ g y) ≠ true then (1 : ℝ) else 0) = 1 := by
      cases e : D.adj (σ g x) (σ g y) <;> simp [OrientedDigraph.adjMat,e]
    simp only [pt,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [average,sub_eq_iff_eq_add,← add_div,eq,div_self hc.ne']

theorem average_invariant (D : OrientedDigraph n) (g : G) (x y) :
    average σ D (σ g x) (σ g y) = average σ D x y := by
  rw [average_eq,average_eq]
  congr 1
  simpa only [Equiv.coe_mulRight,map_mul,Equiv.Perm.mul_apply] using
    Equiv.sum_comp (Equiv.mulRight g) (fun h => D.adjMat (σ h x) (σ h y))

/-- The averaging identity tested against any invariant array. -/
theorem projection (D : OrientedDigraph n) (f : Fin n → Fin n → ℝ)
    (hf : ∀ g x y, f (σ g x) (σ g y) = f x y) :
    (∑ x, ∑ y, average σ D x y * f x y) = ∑ x, ∑ y, D.adjMat x y * f x y := by
  have hc : (0 : ℝ) < Fintype.card G := by positivity
  have eq (g : G) : (∑ x, ∑ y, D.adjMat (σ g x) (σ g y) * f x y) =
      ∑ x, ∑ y, D.adjMat x y * f x y := by
    rw [← Equiv.sum_comp (σ g) (fun x => ∑ y, D.adjMat x y * f x y)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (σ g) (fun y => D.adjMat (σ g x) y * f (σ g x) y)]
    simp_rw [hf]
  have swap (x : Fin n) : (∑ y, ∑ g, D.adjMat (σ g x) (σ g y) * f x y) =
      ∑ g, ∑ y, D.adjMat (σ g x) (σ g y) * f x y := sum_comm
  simp_rw [average_eq,div_mul_eq_mul_div,Finset.sum_mul,← sum_div,swap]
  rw [sum_comm]
  simp_rw [eq,sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hc.ne'

theorem variance_loss (D : OrientedDigraph n) :
    loss σ D = ∑ x, ∑ y, average σ D x y * (1 - average σ D x y) := by
  rw [projection σ D (fun x y => 1 - average σ D x y) (fun g x y => by rw [average_invariant])]
  simp only [loss,OrientedDigraph.adjMat,Matrix.of_apply,OrientedDigraph.outNbrs,sum_filter,
    ite_mul,one_mul,zero_mul]

theorem loss_weightedCH (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n)
    (ht : ∀ i, ∃ g, σ g r = i)
    (h : 1 + (q : ℝ) * (threshold σ hq D).outDeg r + q * loss σ D ≤ n) :
    WeightedBinaryCH q D := by
  apply weightedCH hq hf r ht
  have e := exceptions (σ := σ) hq D
  let U := good D (threshold σ hq D)
  have a : (Uᶜ).card + U.card = n := by
    rw [card_compl,Fintype.card_fin]
    have := card_le_univ U
    simp only [Fintype.card_fin] at this
    omega
  have b : ((Uᶜ).card : ℝ) + U.card = n := by exact_mod_cast a
  have upper : 1 + (q : ℝ) * (threshold σ hq D).outDeg r ≤ U.card := by
    change ((Uᶜ).card : ℝ) ≤ _ at e
    linarith only [h,e,b]
  exact_mod_cast upper

end
end DATG.Capstone.Orbital

namespace DATG.Capstone.Orbital

variable {n q : ℕ} {D : OrientedDigraph n} {G : Type*} [Group G] [Fintype G]
  (σ : G →* Equiv.Perm (Fin n))

theorem frobenius_loss (D : OrientedDigraph n) :
    loss σ D = ∑ x, ∑ y, (D.adjMat x y - average σ D x y)^2 := by
  have eq (x y) : (D.adjMat x y - average σ D x y)^2 =
      D.adjMat x y * (1 - average σ D x y) +
      (average σ D x y * average σ D x y - D.adjMat x y * average σ D x y) := by
    cases e : D.adj x y <;> simp [OrientedDigraph.adjMat,e] <;> ring
  rw [variance_loss]
  simp only [eq,sum_add_distrib,sum_sub_distrib]
  rw [projection σ D (average σ D) (average_invariant σ D),sub_self,add_zero]
  exact projection σ D (fun x y => 1 - average σ D x y) (fun g x y => by rw [average_invariant])

theorem order_bound (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n)
    (ht : ∀ i, ∃ g, σ g r = i) : 1 + q * (threshold σ hq D).outDeg r ≤ n := by
  rw [add_comm]
  exact (ball_growth (σ := σ) hq hf r ht r le_rfl).trans ((card_le_univ _).trans_eq (Fintype.card_fin n))

end DATG.Capstone.Orbital

namespace DATG.Capstone.Overlap

open scoped Classical
open MarkedCore

variable {n q : ℕ} {D : OrientedDigraph n}

private def Live (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∃ y ∈ S, R x y

private structure Circuit (R : Fin n → Fin n → Prop) (S : Finset (Fin n))
    (f : Fin n → Fin n) : Prop where
  live : Live R S
  edge : ∀ x ∈ S, f x ∈ S ∧ R x (f x)
  onto : ∀ y ∈ S, ∃ x ∈ S, f x = y
  inj : Set.InjOn f S
  unique : ∀ x ∈ S, ∀ y ∈ S, R x y → y = f x
  minimal : ∀ A ⊆ S, Live R A → S ⊆ A

private lemma circuit {R : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (hs : Live R S) (hm : ∀ A ⊆ S, Live R A → S ⊆ A) :
    ∃ f, Circuit R S f := by
  obtain ⟨a,ha⟩ := hs.1
  have ex (x) : ∃ y, x ∈ S → y ∈ S ∧ R x y := by
    by_cases hx : x ∈ S
    · obtain ⟨y,hy,e⟩ := hs.2 x hx
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    exact ⟨a,fun h => (hx h).elim⟩
  choose f hf using ex
  have surj (g : Fin n → Fin n) (hg : ∀ x ∈ S, g x ∈ S ∧ R x (g x)) :
      S ⊆ S.image g := by
    refine hm _ (image_subset_iff.mpr fun x hx => (hg x hx).1) ⟨hs.1.image g,?_⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have h := (hg u hu).1
    exact ⟨_,mem_image_of_mem g h,(hg _ h).2⟩
  have inj : Set.InjOn f S :=
    card_image_iff.mp (le_antisymm card_image_le (card_le_card (surj f hf)))
  refine ⟨f,hs,hf,fun y hy => mem_image.mp (surj f hf hy),inj,?_,hm⟩
  intro x hx y hy e
  let g (u) := if u = x then y else f u
  have hg (u) (hu : u ∈ S) : g u ∈ S ∧ R u (g u) := by
    by_cases he : u = x
    · subst u; simpa [g] using And.intro hy e
    simpa [g,he] using hf u hu
  obtain ⟨z,hz,ez⟩ := mem_image.mp (surj g hg (hf x hx).1)
  by_cases eq : z = x
  · simpa [g,eq] using ez
  exact (eq (inj hz hx (by simpa [g,eq] using ez))).elim

private inductive Via (R : Fin n → Fin n → Prop) (A : Finset (Fin n)) :
    Fin n → Fin n → Prop
  | edge {x y} : R x y → Via R A x y
  | step {x y z} : R x y → y ∈ A → Via R A y z → Via R A x z

private lemma Via.join {R : Fin n → Fin n → Prop} {A : Finset (Fin n)} {x y z}
    (h : Via R A x y) (hy : y ∈ A) (k : Via R A y z) : Via R A x z := by
  induction h with
  | edge e => exact .step e hy k
  | step e hu _ ih => exact .step e hu (ih hy k)

private lemma shortcut {R : Fin n → Fin n → Prop} {U S T : Finset (Fin n)}
    {f t : Fin n → Fin n} (c : Circuit R S f) (ts : T ⊆ S)
    (d : Circuit (fun x y => x ≠ y ∧ Via R (U \ S) x (f y)) T t) :
    ∃ B A : Fin n → Finset (Fin n),
      (∀ x ∈ T, B x ⊆ S ∧ A x ⊆ U \ S ∧ Live R ((S \ B x) ∪ A x)) ∧
      (∀ v ∈ S, ∃ x ∈ T, v ∈ B x) ∧
      (∀ v, (T.filter fun x => v ∈ A x).card ≤ 2) := by
  let B x := S.filter fun v => Via R (S \ T) x v
  let A x := (U \ S).filter fun v => Via R (U \ S) x v ∧ Via R (U \ S) v (f (t x))
  have pred {x v} (hx : x ∈ T) (hv : v ∈ B x) :
      ∃ z ∈ S, f z = v ∧ (z = x ∨ z ∉ T) := by
    obtain ⟨hvs,p⟩ := mem_filter.mp hv
    have aux {u} (hu : u ∈ S) (h : u = x ∨ u ∉ T) (a : Via R (S \ T) u v) :
        ∃ z ∈ S, f z = v ∧ (z = x ∨ z ∉ T) := by
      induction a with
      | edge e => exact ⟨_,hu,(c.unique _ hu _ hvs e).symm,h⟩
      | step _ hm _ ih => exact ih hv hvs p (mem_sdiff.mp hm).1 (.inr (mem_sdiff.mp hm).2)
    exact aux (ts hx) (.inl rfl) p
  have cover (v) (hv : v ∈ S) : ∃ x ∈ T, v ∈ B x := by
    let W := S.filter fun u => ∃ x ∈ T, u ∈ B x
    have e (y) (hy : y ∈ T) : f y ∈ W := by
      obtain ⟨h,a⟩ := c.edge _ (ts hy)
      exact mem_filter.mpr ⟨h,y,hy,mem_filter.mpr ⟨h,.edge a⟩⟩
    obtain ⟨u,hu⟩ := d.live.1
    have all := c.minimal W (filter_subset _ _) ⟨⟨_,e u hu⟩,by
      intro z hz
      obtain ⟨hz,x,hx,hb⟩ := mem_filter.mp hz
      obtain ⟨h,a⟩ := c.edge z hz
      refine ⟨f z,?_,a⟩
      by_cases hh : z ∈ T
      · exact e z hh
      exact mem_filter.mpr ⟨h,x,hx,mem_filter.mpr ⟨h,(mem_filter.mp hb).2.join
        (mem_sdiff.mpr ⟨hz,hh⟩) (.edge a)⟩⟩⟩
    exact (mem_filter.mp (all hv)).2
  refine ⟨B,A,?_,cover,?_⟩
  · intro x hx
    obtain ⟨ht,hne,p⟩ := d.edge x hx
    have safe : f (t x) ∈ S \ B x := by
      refine mem_sdiff.mpr ⟨(c.edge _ (ts ht)).1,fun h => ?_⟩
      obtain ⟨z,hz,e,hz'⟩ := pred hx h
      have ez := c.inj hz (ts ht) e
      exact hz'.elim (fun a => hne (a.symm.trans ez)) (fun a => a (ez.symm ▸ ht))
    have step (z) (a : Via R (U \ S) z (f (t x)))
        (h : z = x ∨ (z ∈ U \ S ∧ Via R (U \ S) x z)) :
        ∃ y ∈ (S \ B x) ∪ A x, R z y := by
      cases a with
      | edge e => exact ⟨_,mem_union_left _ safe,e⟩
      | @step _ y _ e hy k =>
        refine ⟨y,mem_union_right _ (mem_filter.mpr ⟨hy,?_,k⟩),e⟩
        rcases h with rfl | ⟨hz,b⟩
        · exact .edge e
        exact b.join hz (.edge e)
    refine ⟨filter_subset _ _,filter_subset _ _,⟨_,mem_union_left _ safe⟩,?_⟩
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
      by_cases eq : z = x
      · subst z; exact step _ p (.inl rfl)
      obtain ⟨h,a⟩ := c.edge _ hz
      refine ⟨_,mem_union_left _ (mem_sdiff.mpr ⟨h,fun hk => ?_⟩),a⟩
      obtain ⟨u,hu,e,hu'⟩ := pred hx hk
      have eu := c.inj hu hz e
      subst u
      obtain ⟨_,b⟩ := mem_filter.mp hk
      have extend {v w} (l : Via R (S \ T) v w) (hw : w ∈ S) (he : w = f z)
          (hv : v ∈ S) : v = z ∨ Via R (S \ T) v z := by
        induction l with
        | edge edge => exact .inl (c.inj hv hz ((c.unique _ hv _ hw edge).symm.trans he))
        | step edge hm _ ih =>
          rcases ih hw he (mem_sdiff.mp hm).1 with rfl | r
          · exact .inr (.edge edge)
          exact .inr (.step edge hm r)
      exact hb (mem_filter.mpr ⟨hz,(extend b h rfl (ts hx)).resolve_left (Ne.symm eq)⟩)
    obtain ⟨hz,b,k⟩ := mem_filter.mp hz
    exact step _ k (.inr ⟨hz,b⟩)
  intro v
  by_cases h : (T.filter fun x => v ∈ A x).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    obtain ⟨hv,_,k⟩ := mem_filter.mp ha
    have sub : (T.filter fun z => v ∈ A z) ⊆ {x,t x} := by
      intro z hz
      obtain ⟨hz,a⟩ := mem_filter.mp hz
      by_cases eq : z = t x
      · simp [eq]
      have r := d.unique _ hz _ (d.edge _ hx).1 ⟨eq,(mem_filter.mp a).2.1.join hv k⟩
      exact mem_insert.mpr (.inl (d.inj hz hx r.symm))
    exact (card_le_card sub).trans (by simpa using card_insert_le x {t x})
  simp [not_nonempty_iff_eq_empty.mp h]

private lemma detours {R : Fin n → Fin n → Prop} {U S : Finset (Fin n)}
    {f : Fin n → Fin n} (c : Circuit R S f) (su : S ⊆ U)
    (many : ∀ x ∈ U, ∀ y, ∃ z ∈ U, z ≠ y ∧ R x z)
    (small : ∀ W ⊆ U \ S, ¬ Live R W) :
    ∃ T ⊆ S, ∃ t, Circuit (fun x y => x ≠ y ∧ Via R (U \ S) x (f y)) T t := by
  let P (x y) := x ≠ y ∧ Via R (U \ S) x (f y)
  have live : Live P S := by
    refine ⟨c.live.1,fun x hx => ?_⟩
    obtain ⟨z,hz,ne,e⟩ := many x (su hx) (f x)
    let W := (U \ S).filter fun v => Via R (U \ S) x v
    have hw : W.Nonempty := ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨hz,fun h => ne (c.unique _ hx _ h e)⟩,.edge e⟩⟩
    by_contra hh
    refine small W (filter_subset _ _) ⟨hw,fun v hv => ?_⟩
    obtain ⟨hv,a⟩ := mem_filter.mp hv
    obtain ⟨u,hu,une,b⟩ := many v (mem_sdiff.mp hv).1 (f x)
    have path := a.join hv (.edge b)
    refine ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun h => ?_⟩,path⟩,b⟩
    obtain ⟨y,hy,rfl⟩ := c.onto u h
    exact hh ⟨y,hy,fun eq => une (congrArg f eq.symm),path⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image (S.powerset.filter (Live P)) card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,live⟩⟩
  obtain ⟨ht,hl⟩ := mem_filter.mp hT
  have ts := mem_powerset.mp ht
  refine ⟨T,ts,circuit hl fun B hB hb => ?_⟩
  exact (eq_of_subset_of_card_le hB (hmin B (mem_filter.mpr
    ⟨mem_powerset.mpr (hB.trans ts),hb⟩))).symm.subset

/-- The order bound is local to an induced-minimal failure. Contract the private
paths and measure each core vertex by the size of its block. A minimum-weight
circuit has a family of detours whose skipped segments cover that circuit.
An outside vertex occurs in at most two detours, by exchanging their suffixes. -/
theorem failure_order (h : InducedGameFailure q D) (hq : 2 ≤ q) :
    3 * (q+1) ≤ 2*n := by
  obtain ⟨_,hu,p,g,hp,hg,k⟩ := contraction h hq
  let U := exits D
  let R := arc D g
  let W (S : Finset (Fin n)) := univ.filter fun v => p v ∈ S
  have sub {S T} (st : S ⊆ T) : W S ⊆ W T :=
    fun _ hv => mem_filter.mpr ⟨mem_univ _,st (mem_filter.mp hv).2⟩
  have many (x) (hx : x ∈ U) (y) : ∃ z ∈ U, z ≠ y ∧ R x z := by
    obtain ⟨u,hu,v,hv,ne,a,b⟩ := (k x hx).2.1
    by_cases e : u = y
    · exact ⟨_,hv,fun eq => ne (e.trans eq.symm),b⟩
    exact ⟨_,hu,e,a⟩
  have live : Live R U := by
    refine ⟨hu,fun x hx => ?_⟩
    obtain ⟨z,hz,_,e⟩ := many x hx x
    exact ⟨z,hz,e⟩
  obtain ⟨S,hs,hm⟩ := exists_min_image (U.powerset.filter (Live R)) (fun A => (W A).card)
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,live⟩⟩
  obtain ⟨su,hl⟩ := mem_filter.mp hs
  have ss := mem_powerset.mp su
  have bound : q < (W S).card := lift_size h hq hp hg S hl.1 ss hl.2
  obtain ⟨f,c⟩ := circuit hl (by
    intro A ha la x hx
    have eq := eq_of_subset_of_card_le (sub ha) (hm A (mem_filter.mpr
      ⟨mem_powerset.mpr (ha.trans ss),la⟩))
    have m : x ∈ W S := mem_filter.mpr ⟨mem_univ _,by rwa [hp.fixed (ss hx)]⟩
    rw [← eq] at m
    simpa only [hp.fixed (ss hx)] using (mem_filter.mp m).2)
  have diff (A B) : W (A \ B) = W A \ W B := by ext; simp [W]
  have out : (W (U \ S)).card + (W S).card ≤ n := by
    rw [diff,card_sdiff_add_card_eq_card (sub ss)]
    simpa using card_le_univ (W U)
  by_contra! bad
  have small (A) (ha : A ⊆ U \ S) (la : Live R A) : False := by
    have l := lift_size h hq hp hg A la.1 (ha.trans sdiff_subset) la.2
    have b := card_le_card (sub ha)
    change q < (W A).card at l
    omega
  obtain ⟨T,ts,t,d⟩ := detours c ss many small
  obtain ⟨B,A,e,cov,cap⟩ := shortcut c ts d
  have pay (x) (hx : x ∈ T) : (W (B x)).card ≤ (W (A x)).card := by
    obtain ⟨bs,au,lr⟩ := e x hx
    have l := hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset (sdiff_subset.trans ss) (au.trans sdiff_subset)),lr⟩)
    have eq (X Y) : W (X ∪ Y) = W X ∪ W Y := by ext; simp [W]
    rw [eq,diff] at l
    have a := l.trans (card_union_le _ _)
    have b := card_sdiff_add_card_eq_card (sub bs)
    omega
  have cnt (F : Fin n → Finset (Fin n)) (K : Finset (Fin n)) (hf : ∀ x ∈ T, F x ⊆ K) :
      ∑ x ∈ T, (W (F x)).card = ∑ v ∈ W K, (T.filter fun x => p v ∈ F x).card := by
    have eq (x) (hx : x ∈ T) : W (F x) = (W K).filter fun v => p v ∈ F x := by
      ext v
      exact ⟨fun hv => mem_filter.mpr ⟨sub (hf x hx) hv,(mem_filter.mp hv).2⟩,
        fun hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩⟩
    rw [sum_congr rfl fun x hx => congrArg card (eq x hx)]
    simp only [card_filter]
    exact sum_comm
  have le : (W S).card ≤ 2 * (W (U \ S)).card := by
    calc
      _ = ∑ _v ∈ W S, 1 := by simp
      _ ≤ ∑ x ∈ T, (W (B x)).card := by
        rw [cnt B S fun x hx => (e x hx).1]
        refine sum_le_sum fun v hv => card_pos.mpr ?_
        obtain ⟨x,hx,hb⟩ := cov _ (mem_filter.mp hv).2
        exact ⟨x,mem_filter.mpr ⟨hx,hb⟩⟩
      _ ≤ ∑ x ∈ T, (W (A x)).card := sum_le_sum pay
      _ ≤ ∑ _v ∈ W (U \ S), 2 := by
        rw [cnt A (U \ S) fun x hx => (e x hx).2.1]
        exact sum_le_sum fun v _ => cap (p v)
      _ = _ := by simp [Nat.mul_comm]
  omega

end DATG.Capstone.Overlap

namespace DATG.Capstone.Overlap

variable {n q : ℕ} {D : OrientedDigraph n}

def defect (D : OrientedDigraph n) (X : Finset (Fin n)) :=
  ∑ z, let d := (X ∩ D.inNbrs z).card
       d * (X.card - d)

def cost (D : OrientedDigraph n) (X : Finset (Fin n)) :=
  min X.card (max 1 (defect D X / (X.card - 1)))

private def delta (D : OrientedDigraph n) (x y : Fin n) :=
  (D.outNbrs x \ D.outNbrs y).card

theorem defect_eq_sum (D : OrientedDigraph n) (X : Finset (Fin n)) :
    defect D X = ∑ x ∈ X, ∑ y ∈ X, delta D x y := by
  have e (x y) : delta D x y =
      ∑ z, (if x ∈ D.inNbrs z then 1 else 0) * (if y ∈ D.inNbrs z then 0 else 1) := by
    have eq : D.outNbrs x \ D.outNbrs y =
        univ.filter fun z => x ∈ D.inNbrs z ∧ y ∉ D.inNbrs z := by
      ext; simp [OrientedDigraph.outNbrs,OrientedDigraph.inNbrs]
    rw [delta,eq,card_filter]
    exact sum_congr rfl fun z _ => by split_ifs <;> simp_all
  simp_rw [e]
  rw [show (∑ x ∈ X, ∑ y ∈ X, ∑ z, (if x ∈ D.inNbrs z then 1 else 0) *
    (if y ∈ D.inNbrs z then 0 else 1)) = ∑ z, ∑ x ∈ X, ∑ y ∈ X,
    (if x ∈ D.inNbrs z then 1 else 0) * (if y ∈ D.inNbrs z then 0 else 1) by
      simp_rw [show ∀ x, (∑ y ∈ X, ∑ z, (if x ∈ D.inNbrs z then 1 else 0 : ℕ) *
        (if y ∈ D.inNbrs z then 0 else 1)) = ∑ z, ∑ y ∈ X,
        (if x ∈ D.inNbrs z then 1 else 0) * (if y ∈ D.inNbrs z then 0 else 1)
        from fun _ => sum_comm]
      exact sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have eq : (X ∩ D.inNbrs z).card = ∑ x ∈ X, if x ∈ D.inNbrs z then 1 else 0 := by
    rw [← card_filter]
    congr 1
  have eq' : X.card - (X ∩ D.inNbrs z).card = ∑ y ∈ X, if y ∈ D.inNbrs z then 0 else 1 := by
    rw [← card_sdiff_of_subset (show X ∩ D.inNbrs z ⊆ X from inter_subset_left)]
    have a : X \ (X ∩ D.inNbrs z) = X.filter fun y => y ∉ D.inNbrs z := by ext; simp
    rw [a,card_filter]
    simp
  dsimp only
  rw [eq',eq,Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private lemma cross (S : Finset (Fin n)) (hs : 2 ≤ S.card)
    (hi : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ D.outNbrs x ⊆ D.outNbrs y)
    (u : Fin n) : S.card ≤ ∑ x ∈ S, (delta D x u + delta D u x) := by
  have pos {x y} (h : ¬ D.outNbrs x ⊆ D.outNbrs y) : 1 ≤ delta D x y :=
    card_pos.mpr (sdiff_nonempty.mpr h)
  by_cases he : ∃ z ∈ S, D.outNbrs z = D.outNbrs u
  · obtain ⟨z,hz,e⟩ := he
    have h : ∑ _ ∈ S.erase z, 2 ≤ ∑ x ∈ S.erase z, (delta D x u + delta D u x) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      exact Nat.add_le_add (pos (by rw [← e]; exact hi x hx z hz ne))
        (pos (by rw [← e]; exact hi z hz x hx ne.symm))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hz] at h
    rw [← add_sum_erase _ _ hz]
    omega
  calc
    _ = ∑ _ ∈ S, 1 := by simp
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      by_cases a : D.outNbrs x ⊆ D.outNbrs u
      · have b := pos (show ¬ D.outNbrs u ⊆ D.outNbrs x from
          fun h => he ⟨x,hx,Subset.antisymm a h⟩)
        omega
      exact (pos a).trans (Nat.le_add_right _ _)

theorem antichain_cost {S X : Finset (Fin n)} (sub : S ⊆ X)
    (hi : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ D.outNbrs x ⊆ D.outNbrs y) :
    S.card ≤ cost D X := by
  have le := card_le_card sub
  refine le_min le ?_
  by_cases hs : 2 ≤ S.card
  · have row (x) (hx : x ∈ S) : S.card - 1 ≤ ∑ y ∈ S, delta D x y := by
      rw [← add_sum_erase _ _ hx]
      apply le_add_left
      rw [← card_erase_of_mem hx, show (S.erase x).card = ∑ _ ∈ S.erase x, 1 by simp]
      exact sum_le_sum fun y hy => card_pos.mpr (sdiff_nonempty.mpr
        (hi x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm))
    have l := sum_le_sum row
    have b := sum_le_sum (s := X \ S) fun u _ => cross S hs hi u
    rw [sum_const,smul_eq_mul] at l
    rw [sum_const,smul_eq_mul] at b
    simp_rw [sum_add_distrib] at b
    rw [sum_comm (s := X \ S) (t := S) (f := fun u x => delta D x u)] at b
    apply le_max_of_le_right
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [defect_eq_sum,← sum_sdiff sub]
    have eq (x) := (sum_sdiff sub (f := delta D x))
    simp_rw [← eq, sum_add_distrib]
    have e : S.card * (X.card - 1) = S.card * (S.card - 1) + (X \ S).card * S.card := by
      rw [Nat.mul_comm (X \ S).card,← Nat.mul_add,card_sdiff_of_subset sub]
      congr 1; omega
    omega
  exact le_max_of_le_left (by omega)

/-- Sets may use either incidence direction. The cost is truncated at the set size. -/
theorem fractional_cover_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) {I : Type*} [Fintype I]
    (X : I → Finset (Fin n)) (rev : I → Bool) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i)
    (cover : ∀ v, 1 ≤ ∑ i, if v ∈ X i then t i else 0)
    (low : (∑ i, t i * cost (if rev i then binaryReverse D else D) (X i)) <
      ((q + 1 + (q+2)/2 : ℕ) : ℝ)) : WeightedBinaryCH q D := by
  by_contra hb
  obtain ⟨m,f,inj,h⟩ := inducedGameFailure_exists hn hf hb
  let S := univ.image f
  have cs : S.card = m := by simp [S,card_image_of_injective _ inj]
  have aux (E : OrientedDigraph n) (a : ¬ HasOutDomination (binaryInduce E f)) (i) :
      (S ∩ X i).card ≤ cost E (X i) := by
    apply antichain_cost inter_subset_right
    intro x hx y hy ne sub
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
    exact a ⟨u,v,fun e => ne (congrArg f e),fun z hz => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩))).2⟩⟩
  have bound := sum_le_sum (s := S) (fun v _ => cover v)
  rw [sum_const,nsmul_eq_mul,mul_one,cs,sum_comm] at bound
  have b : (m : ℝ) < ((q + 1 + (q+2)/2 : ℕ) : ℝ) := by
    refine lt_of_le_of_lt (bound.trans (sum_le_sum fun i _ => ?_)) low
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (ht i)
    have eq : S.filter (· ∈ X i) = S ∩ X i := by ext; simp
    rw [eq]
    apply Nat.cast_le.mpr
    split
    · exact aux (binaryReverse D) (h.antichains hq).2 i
    exact aux _ (h.antichains hq).1 i
  have l := Nat.cast_lt (α := ℝ) |>.mp b
  have := failure_order h hq
  omega

end DATG.Capstone.Overlap
