import checkpoints.compromise_eleven_20261201.el_FlagPopulation

namespace CH.CompromiseEleven.Flags
open Finset CH.CompromiseSeven

variable {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

def shade (y v : V) : Nat :=
  if adj y v then 0 else if v ∈ second adj y then (if 0 < uu adj y v then 1 else 2) else 3

def returning (y : V) := (second adj y).filter (fun v => 0 < uu adj y v)
def otherColumns (y : V) := second adj y \ returning adj y
def population (y : V) : Finset V := univ.erase y

variable {adj}
variable (H : Amb11 adj) (y : V) (top : TopFrame adj y)

private theorem colour_on_rows {v : V} (h : v ∈ outN adj y) : shade adj y v = 0 := by
  simp [shade,(mem_outN _ _ _).mp h]

private theorem colour_on_returns {v : V} (h : v ∈ returning adj y) : shade adj y v = 1 := by
  obtain ⟨hz, hr⟩ := mem_filter.mp h
  simp only [shade,ite_eq_right ((mem_second _ _ _).mp hz).2.1,ite_eq_left hz,ite_eq_left hr]

private theorem colour_on_columns {v : V} (h : v ∈ otherColumns adj y) : shade adj y v = 2 := by
  obtain ⟨hz, hr⟩ := mem_sdiff.mp h
  have no : ¬ 0 < uu adj y v := fun p => hr (mem_filter.mpr ⟨hz,p⟩)
  simp only [shade,ite_eq_right ((mem_second _ _ _).mp hz).2.1,ite_eq_left hz,ite_eq_right no]

include H in
private theorem colour_on_parents {v : V} (h : v ∈ inN adj y) : shade adj y v = 3 := by
  have vy := (mem_inN _ _ _).mp h
  have nz : v ∉ second adj y := by
    intro z
    obtain ⟨_,_,a,ya,av⟩ := (mem_second _ _ _).mp z
    exact H.noTri y a v ya av vy
  simp [shade,H.noDigon v y vy,nz]

include H top in
theorem population_partition :
    ((outN adj y ∪ returning adj y) ∪ otherColumns adj y) ∪ inN adj y = population y := by
  have rs : returning adj y ⊆ second adj y := filter_subset _ _
  have z : returning adj y ∪ otherColumns adj y = second adj y :=
    by rw [union_comm]; exact sdiff_union_of_subset rs
  rw [union_assoc (outN adj y),z]
  ext v
  constructor
  · intro h
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    rintro rfl
    simp [H.loopless] at h
  · intro h
    have full : v ∈ (({y} ∪ outN adj y) ∪ second adj y) ∪ inN adj y :=
      top.covers.symm ▸ mem_univ v
    simp only [mem_union,mem_singleton] at full ⊢
    exact full.elim (fun h' => Or.inl (h'.elim (fun h'' => Or.inl (h''.resolve_left (mem_erase.mp h).1)) Or.inr)) Or.inr

include H top in
/-- The four exact rooted affine tests hold on the 32 actual labels of an order-33
counterexample, for any table row with signed equality and nonnegative inequality weights. -/
theorem frame_population_bound (u : V) (hu : u ∈ population y) (w : Weights) :
    constant (returning adj y).card (shade adj y u) w +
      (∑ v ∈ population y, effect w (shade adj y u) (shade adj y v) (mode adj u v)) ≤ 0 := by
  classical
  let A := outN adj y
  let R := returning adj y
  let N := otherColumns adj y
  let P := inN adj y
  let B := population y
  let a := shade adj y u
  have ca (v : V) (h : v ∈ A) : shade adj y v = 0 := colour_on_rows y h
  have cr (v : V) (h : v ∈ R) : shade adj y v = 1 := colour_on_returns y h
  have cn (v : V) (h : v ∈ N) : shade adj y v = 2 := colour_on_columns y h
  have cp (v : V) (h : v ∈ P) : shade adj y v = 3 := colour_on_parents H y h
  have d1 : Disjoint A R := disjoint_left.mpr (fun v h t => by have := ca v h; have := cr v t; omega)
  have d2 : Disjoint (A ∪ R) N := by
    apply disjoint_left.mpr
    intro v h t
    have := cn v t
    rcases mem_union.mp h with h | h <;> first | have := ca v h; omega | have := cr v h; omega
  have d3 : Disjoint ((A ∪ R) ∪ N) P := by
    apply disjoint_left.mpr
    intro v h t
    have := cp v t
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h <;> first | have := ca v h; omega | have := cr v h; omega
    · have := cn v h; omega
  have part : ((A ∪ R) ∪ N) ∪ P = B := population_partition H y top
  have split (S : Finset V) :
      (S ∩ A).card + (S ∩ R).card + (S ∩ N).card + (S ∩ P).card = (S.erase y).card := by
    have s : S ∩ B = S.erase y := by ext; simp [B,population,and_comm]
    have add (X Y : Finset V) (apart : Disjoint X Y) :
        (S ∩ (X ∪ Y)).card = (S ∩ X).card + (S ∩ Y).card := by
      rw [inter_union_distrib_left,card_union_of_disjoint (apart.mono inter_subset_right inter_subset_right)]
    rw [← s, ← part,add _ _ d3,add _ _ d2,add _ _ d1]
  have locate := hu
  change u ∈ B at locate
  rw [← part] at locate
  have classes : (u ∈ A ∧ a = 0) ∨ (u ∈ R ∧ a = 1) ∨ (u ∈ N ∧ a = 2) ∨ (u ∈ P ∧ a = 3) := by
    rcases mem_union.mp locate with h | h
    · rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact Or.inl ⟨h,ca _ h⟩
        · exact Or.inr (Or.inl ⟨h,cr _ h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h,cn _ h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,cp _ h⟩))
  have hA : a = 0 ↔ u ∈ A := ⟨fun eq => by rcases classes with h|h|h|h <;> first | exact h.1 | omega, ca u⟩
  have hR : a = 1 ↔ u ∈ R := ⟨fun eq => by rcases classes with h|h|h|h <;> first | exact h.1 | omega, cr u⟩
  have hP : a = 3 ↔ u ∈ P := ⟨fun eq => by rcases classes with h|h|h|h <;> first | exact h.1 | omega, cp u⟩
  have small : a ≤ 3 := by rcases classes with h|h|h|h <;> omega
  let h := fun S : Finset V => ((outN adj u ∩ S).card : ℤ)
  let p := fun S : Finset V => ((inN adj u ∩ S).card : ℤ)
  have out : h A+h R+h N+h P = if a = 3 then 10 else 11 := by
    have s := split (outN adj u)
    by_cases par : a = 3
    · have mem : y ∈ outN adj u := (mem_outN _ _ _).mpr ((mem_inN _ _ _).mp (hP.mp par))
      rw [card_erase_of_mem mem,H.regular] at s
      simp only [h,ite_eq_left par]; omega
    · have mem : y ∉ outN adj u := fun m => par (hP.mpr ((mem_inN _ _ _).mpr ((mem_outN _ _ _).mp m)))
      rw [erase_eq_of_notMem mem,H.regular] at s
      simp only [h,ite_eq_right par]; omega
  have inc : p A+p R+p N+p P ≤ if a = 0 then 12 else 13 := by
    have s := split (inN adj u)
    have max := H.in_le_thirteen u
    by_cases row : a = 0
    · have mem : y ∈ inN adj u := (mem_inN _ _ _).mpr ((mem_outN _ _ _).mp (hA.mp row))
      rw [card_erase_of_mem mem] at s
      simp only [p,ite_eq_left row]; omega
    · have le := card_le_card (erase_subset y (inN adj u))
      simp only [p,ite_eq_right row]; omega
  have rs : R ⊆ second adj y := filter_subset _ _
  have zj : N ∪ R = second adj y := sdiff_union_of_subset rs
  have dr : Disjoint N R := sdiff_disjoint
  have cz (S : Finset V) : (S ∩ N).card + (S ∩ R).card = (S ∩ second adj y).card := by
    rw [← zj,inter_union_distrib_left,card_union_of_disjoint (dr.mono inter_subset_right inter_subset_right)]
  have ret (eq : a = 1) : 3*(p A+p R+p N)+2*h A ≤ 23 := by
    have rr := hR.mp eq
    have cost := nine_return_cost H y top.columns u (mem_filter.mp rr).1 (mem_filter.mp rr).2
    have s := card_sdiff_add_card_inter A (inN adj u)
    rw [inter_comm A,H.regular] at s
    have cols := cz (inN adj u)
    have active : 0 < (outN adj u ∩ A).card := (mem_filter.mp rr).2
    change 3+(inN adj u ∩ second adj y).card+(outN adj u ∩ A).card ≤
      (A \ inN adj u).card + ((outN adj u ∩ A).card-1)/3 at cost
    dsimp [p,h]
    change (A \ inN adj u).card + (inN adj u ∩ A).card = 11 at s
    omega
  have growth (eq : a = 0) : 3*p A-2*(h R+h N) ≤ 1 := by
    have row := hA.mp eq
    have minR (v : V) (hv : v ∈ A) : 2 ≤ (outN adj v ∩ A).card := by
      rw [row_nine H y top.columns v hv]; omega
    have low := CH.CompromiseTenLocal.local_degree_bound adj H.loopless H.noDigon H.noTri H.small
      A 2 (by decide) minR u row (row_A_le_ten H y u row)
    have totals := row_split adj H.noDigon y u row
    rw [H.regular] at totals
    have cols := cz (outN adj u)
    have eleven : A.card = 11 := H.regular y
    have room := minR u row
    change (outN adj u ∩ A).card + (outN adj u ∩ second adj y).card = 11 at totals
    dsimp [p,h]; omega
  have pos (eq : a = 1) : 1 ≤ h A := by
    have uret : 0 < uu adj y u := (mem_filter.mp (hR.mp eq)).2
    change (1 : ℤ) ≤ ((outN adj u ∩ A).card : ℤ)
    exact_mod_cast (show 1 ≤ (outN adj u ∩ A).card from uret)
  have combined := combined_bound w R.card a small (h A) (h R) (h N) (h P) (p A) (p R) (p N) (p P)
    out inc ret growth pos
  let f := fun v => effect w a (shade adj y v) (mode adj u v)
  have block (S : Finset V) (c : Nat) (mono : ∀ v ∈ S, shade adj y v = c) :
      (∑ v ∈ S, f v) = (S.card : ℤ)*colourRate w c + h S*headRate w a c + p S*parentRate w a c := by
    rw [← block_effect adj H.noDigon w a c u S]
    exact sum_congr rfl (fun v hv => by dsimp [f]; rw [mono v hv])
  change constant R.card a w + (∑ v ∈ B, f v) ≤ 0
  rw [← part,sum_union d3,sum_union d2,sum_union d1,block A 0 ca,block R 1 cr,block N 2 cn,block P 3 cp]
  have nP : P.card = 12 := top.indegree
  have nA : A.card = 11 := H.regular y
  have nr := card_union_of_disjoint dr
  rw [zj,top.columns] at nr
  have nN : (N.card : ℤ) = 9-(R.card : ℤ) := by omega
  rw [nA,nP,nN]
  push_cast
  linarith only [combined]

end CH.CompromiseEleven.Flags
