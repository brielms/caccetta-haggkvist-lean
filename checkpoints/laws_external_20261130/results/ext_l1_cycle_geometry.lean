import checkpoints.r10_20261128.claude_LawS22
import Mathlib.Order.Interval.Finset.Nat

namespace LeanCH.BR.ExtL1Geometry
open Finset BRq2 BRq3 ClaudeLawS22

structure Circuit (D : CH.Digraph) (V C : Finset ℕ) (q g : ℕ) (F : ℕ → ℕ) : Prop where
  free : QFree D V q
  long : q < g
  per : ∀ n, F (n+g)=F n
  arc : ∀ n, F (n+1) ∈ V ∧ D (F n) (F (n+1))=true
  points : C=(range g).image F

variable {D : CH.Digraph} {V C : Finset ℕ} {q g : ℕ} {F : ℕ → ℕ}

theorem Circuit.rep (c : Circuit D V C q g F) {z : ℕ} (zm : z ∈ C) : ∃ j < g, F j=z := by
  rw [c.points] at zm
  obtain ⟨j,jr,eq⟩ := mem_image.mp zm
  exact ⟨j,mem_range.mp jr,eq⟩

theorem Circuit.on_cycle (c : Circuit D V C q g F) (i : ℕ) : F i ∈ C := by
  rw [c.points]
  exact mem_image.mpr ⟨i%g,mem_range.mpr (Nat.mod_lt _ (by have := c.long; omega)),Fmod c.per i⟩

/-- One walk from a cycle position limits the number of cycle heads
at its endpoint, including walks of length zero. -/
theorem Circuit.out_cap (c : Circuit D V C q g F) {i x l : ℕ} (ig : i < g) (fit : l + 1 ≤ q)
    (path : Walk D V (F i) x l) : ((outN D V x) ∩ C).card ≤ l+(g-q) := by
  have subset : (outN D V x) ∩ C ⊆ (Icc 1 (l+(g-q))).image (fun a => F (i+a)) := by
    intro y ym
    obtain ⟨yo,yc⟩ := mem_inter.mp ym
    obtain ⟨j,jg,rfl⟩ := c.rep yc
    obtain ⟨a,a1,cap,h⟩ := win c.free c.per c.arc ig jg (by omega) fit
      (path.snoc (mem_outN.mp yo).1 (mem_outN.mp yo).2)
    refine mem_image.mpr ⟨a,mem_Icc.mpr ⟨a1,by have := c.long; omega⟩,?_⟩
    rcases h with eq | eq
    · rw [←eq]
    rw [←eq,c.per]
  exact (card_le_card subset).trans (card_image_le.trans (by simp))

/-- Many cycle positions with the same short distance to a vertex force
that vertex to have no cycle head. -/
theorem Circuit.blind (c : Circuit D V C q g F) {S : Finset ℕ} {x l : ℕ}
    (sub : S ⊆ C) (big : l + (g - q) < S.card) (time : l + 1 ≤ q)
    (reach : ∀ a ∈ S, Walk D V a x l) : ∀ y ∈ C, D x y ≠ true := by
  intro y yc edge
  obtain ⟨j,jg,rfl⟩ := c.rep yc
  have subset : S ⊆ (Icc 1 (l+(g-q))).image (fun a => F (j+g-a)) := by
    intro s sm
    obtain ⟨i,ig,rfl⟩ := c.rep (sub sm)
    have yv := ClaudeLawS22.memF (by have := c.long; omega : 1 ≤ g) c.per c.arc j
    obtain ⟨a,a1,cap,h⟩ := win c.free c.per c.arc ig jg (by omega) time ((reach _ sm).snoc yv edge)
    refine mem_image.mpr ⟨a,mem_Icc.mpr ⟨a1,by have := c.long; omega⟩,?_⟩
    rcases h with eq | eq
    · rw [show j+g-a=i+g by omega,c.per]
    rw [show j+g-a=i by omega]
  have small : S.card ≤ l+(g-q) := (card_le_card subset).trans (card_image_le.trans (by simp))
  omega

/-- More than d cycle positions contain a pair at circular gap at least d
in both directions. Fold the two intervals near their least position. -/
theorem gap_pair {I : Finset ℕ} {g d : ℕ} (rangeI : I ⊆ range g)
    (large : d < I.card) (time : 2 * d ≤ g) (d1 : 1 ≤ d) :
    ∃ i ∈ I, ∃ j ∈ I, i < j ∧ d ≤ j-i ∧ (j-i)+d ≤ g := by
  classical
  by_contra! no
  have ne := card_pos.mp (by omega : 0 < I.card)
  let p := I.min' ne
  have pm : p ∈ I := min'_mem _ _
  let f := fun x => if x-p < d then x-p else x-p-(g-d)
  have near {x : ℕ} (xm : x ∈ I) : x-p < d ∨ g-d < x-p := by
    have h := min'_le I x xm
    change p ≤ x at h
    by_cases e : x=p
    · subst x
      omega
    have hp := no p pm x xm (by omega)
    omega
  have inj {x y : ℕ} (xm : x ∈ I) (ym : y ∈ I) (xy : x < y) : f x ≠ f y := by
    have h1 := near xm
    have h2 := near ym
    have x0 := min'_le I x xm
    have y0 := min'_le I y ym
    change p ≤ x at x0
    change p ≤ y at y0
    have alt := no x xm y ym xy
    dsimp only [f]
    split <;> split <;> omega
  have fit (x : ℕ) (xm : x ∈ I) : f x ∈ range d := by
    have h := near xm
    have top := mem_range.mp (rangeI xm)
    rw [mem_range]
    dsimp only [f]
    split <;> omega
  have cnt := card_le_card_of_injOn f (fun x hx => fit x hx) (fun x xm y ym eq => by
    rcases lt_trichotomy x y with lt | same | gt
    · exact (inj xm ym lt eq).elim
    · exact same
    exact (inj ym xm gt eq.symm).elim)
  rw [card_range] at cnt
  omega

theorem Circuit.two (c : Circuit D V C q g F) {S X : Finset ℕ} {r : ℕ}
    (q3 : 3 ≤ q) (spacing : 2 * (g - q + 2) ≤ g) (sc : S ⊆ C) (large : g - q + 2 < S.card)
    (xv : X ⊆ V) (small : X.card ≤ q) (three : 3 ≤ X.card)
    (price : X.card + (g - q) ≤ r + 1)
    (rows : ∀ a ∈ S, r ≤ (outN D V a).card ∧ outN D V a ⊆ X ∪ C)
    (head : ∀ x ∈ X, (∀ y ∈ C, D x y ≠ true) → ∃ y ∈ X, D x y = true) : False := by
  classical
  let I := (range g).filter (fun i => F i ∈ S)
  have cover : S ⊆ I.image F := by
    intro x xs
    obtain ⟨i,ig,rfl⟩ := c.rep (sc xs)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ig,xs⟩,rfl⟩
  obtain ⟨i,ii,j,ji,ij,gap1,gap2⟩ := gap_pair (I := I) (filter_subset _ _)
    (large.trans_le ((card_le_card cover).trans card_image_le)) spacing (by omega)
  have hits {a} (am : a ∈ I) : ∃ m, ∀ x ∈ X, x ≠ m → D (F a) x=true := by
    have ⟨deg,inc⟩ := rows _ (mem_filter.mp am).2
    have cnt := c.out_cap (mem_range.mp (mem_filter.mp am).1) (by omega : 0+1 ≤ q) (.refl _)
    have split : outN D V (F a) ⊆ outN D X (F a) ∪ (outN D V (F a) ∩ C) := by
      intro y yo
      rcases mem_union.mp (inc yo) with yx | yc
      · exact mem_union_left _ (mem_outN.mpr ⟨yx,(mem_outN.mp yo).2⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨yo,yc⟩)
    have size := deg.trans ((card_le_card split).trans (card_union_le _ _))
    have part := card_sdiff_add_card_eq_card (show outN D X (F a) ⊆ X from fun _ hm => (mem_outN.mp hm).1)
    have cap : (X \ outN D X (F a)).card ≤ 1 := by omega
    rcases (X \ outN D X (F a)).eq_empty_or_nonempty with empty | ⟨m,mm⟩
    · refine ⟨0,fun x xm _ => ?_⟩
      by_contra no
      have z := mem_sdiff.mpr ⟨xm,fun (edge : x ∈ outN D X (F a)) => no (mem_outN.mp edge).2⟩
      rw [empty] at z
      exact notMem_empty _ z
    refine ⟨m,fun x xm ne => ?_⟩
    by_contra no
    exact ne (card_le_one.mp cap _ (mem_sdiff.mpr ⟨xm,fun edge => no (mem_outN.mp edge).2⟩) _ mm)
  obtain ⟨m,h1⟩ := hits ii
  obtain ⟨m',h2⟩ := hits ji
  apply two_source c.free c.per c.arc q3 xv small three ij (mem_range.mp (mem_filter.mp ji).1) gap1 gap2 h1 h2
  intro x xm miss
  exact head x xm (fun y yc => by obtain ⟨a,_,rfl⟩ := c.rep yc; exact miss a)

#print axioms Circuit.out_cap
#print axioms Circuit.blind
#print axioms Circuit.two
end LeanCH.BR.ExtL1Geometry
