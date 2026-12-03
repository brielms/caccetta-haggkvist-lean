import checkpoints.triangle_arbitrary_20261202.extremal.OppositeCut

namespace CH.TriangleExtremal.RankClass
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open LeanCH.BR.BypassRepair
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Vertices in F have the same number of heads in S, and have at most k
nonneighbours there. -/
structure Fibre (A : V → V → Prop) [DecidableRel A] (S F : Finset V) (j k : ℕ) : Prop where
  sub : F⊆S
  rank : ∀ u∈F, (outN A u∩S).card=j
  missing : ∀ u∈F, (neutral A u∩S).card≤k

variable {S F : Finset V} {j k : ℕ}
variable (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
include di tri

/-- Every head in the rank class must see all but k of the root's other
heads there. -/
theorem head_floor_local (sub : F⊆S) {u v : V} (hv : v∈outN A u∩F)
    (rank : (outN A u∩S).card≤(outN A v∩S).card) (holes : (neutral A u∩S).card≤k) :
    (outN A u∩F).card-k≤(outN A v∩(outN A u∩F)).card := by
  let B := outN A u∩F
  have uv := (mem_outN ..).mp (mem_inter.mp hv).1
  have budget := rank_difference di tri S uv
  have subset : B\outN A v ⊆ (outN A u∩S)\(outN A v∩S) := by
    intro x hx
    obtain ⟨xb,no⟩ := mem_sdiff.mp hx
    obtain ⟨xu,xf⟩ := mem_inter.mp xb
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨xu,sub xf⟩,fun e => no (mem_inter.mp e).1⟩
  have bound := card_le_card subset
  have sum := card_sdiff_add_card_inter B (outN A v)
  rw [inter_comm B (outN A v)] at sum
  change B.card-k≤(outN A v∩B).card
  omega

theorem head_floor (h : Fibre A S F j k) {u v : V} (hu : u∈F) (hv : v∈outN A u∩F) :
    (outN A u∩F).card-k≤(outN A v∩(outN A u∩F)).card :=
  head_floor_local di tri h.sub hv ((h.rank u hu).trans (h.rank v (mem_inter.mp hv).2).symm).le (h.missing u hu)

theorem head_bound_local (sub : F⊆S) {u : V}
    (rank : ∀ v∈outN A u∩F, (outN A u∩S).card≤(outN A v∩S).card)
    (holes : (neutral A u∩S).card≤k) (live : (outN A u∩F).Nonempty) :
    (outN A u∩F).card<2*k := by
  let B := outN A u∩F
  have pos : 0<B.card := card_pos.mpr live
  have lower := sum_le_sum (s:=B) (fun v hv => head_floor_local di tri sub hv (rank v hv) holes)
  change (∑ _v∈B, (B.card-k))≤∑ v∈B,(outN A v∩B).card at lower
  simp only [sum_const,smul_eq_mul] at lower
  have upper := CH.CompromiseEleven.twice_internal_arcs di B
  have scaled : B.card*(2*(B.card-k))≤B.card*(B.card-1) := by
    nlinarith only [upper,Nat.mul_le_mul_left 2 lower]
  have := Nat.le_of_mul_le_mul_left scaled pos
  change B.card<2*k
  omega

theorem head_bound (h : Fibre A S F j k) {u : V} (hu : u∈F) (live : (outN A u∩F).Nonempty) :
    (outN A u∩F).card<2*k :=
  head_bound_local di tri h.sub (fun v hv =>
    ((h.rank u hu).trans (h.rank v (mem_inter.mp hv).2).symm).le) (h.missing u hu) live

/-- The only graph exclusion used in this sharpened bound is the rung at
the exact induced minimum m-k. -/
theorem head_bound_of_rung_local (sub : F⊆S) {u : V}
    (rank : ∀ v∈outN A u∩F, (outN A u∩S).card≤(outN A v∩S).card)
    (holes : (neutral A u∩S).card≤k)
    (large : k<(outN A u∩F).card) (lower : NoHost 3 ((outN A u∩F).card-k)) :
    2*(outN A u∩F).card<3*k := by
  let B := outN A u∩F
  change k<B.card at large
  change 2*B.card<3*k
  by_contra! wide
  obtain ⟨v,hv,light⟩ := LeanCH.BR.MaximumExclusion.light_on_induced A di tri lower B
    (card_pos.mp (by omega)) (by change B.card≤3*(B.card-k); omega)
  exact (head_floor_local di tri sub hv (rank v hv) holes).not_gt light

theorem head_bound_of_rung (h : Fibre A S F j k) {u : V} (hu : u∈F)
    (large : k<(outN A u∩F).card) (lower : NoHost 3 ((outN A u∩F).card-k)) :
    2*(outN A u∩F).card<3*k :=
  head_bound_of_rung_local di tri h.sub (fun v hv =>
    ((h.rank u hu).trans (h.rank v (mem_inter.mp hv).2).symm).le) (h.missing u hu) large lower

omit tri in
private theorem global_size (h : Fibre A S F j k) {m : ℕ}
    (out : ∀ u∈F, (outN A u∩F).card≤m) : F.card≤2*m+k+1 := by
  by_cases live : F.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp live]
  have split (u : V) (hu : u∈F) :
      F.card≤(outN A u∩F).card+(inN A u∩F).card+k+1 := by
    have p := StarSampling.root_parts (fun x e => di x x e e) di u F
    rw [ite_eq_left hu,inter_comm F (outN A u),inter_comm F (inN A u),inter_comm F (neutral A u)] at p
    have missing := (card_le_card (inter_subset_inter (Subset.refl (neutral A u)) h.sub)).trans (h.missing u hu)
    omega
  have summed := sum_le_sum (s:=F) split
  have rows := sum_le_sum (s:=F) out
  simp only [sum_const,smul_eq_mul,sum_add_distrib,mul_one] at summed rows
  rw [←double_count A F F] at summed
  exact Nat.le_of_mul_le_mul_left
    (show F.card*F.card≤F.card*(2*m+k+1) by nlinarith only [summed,rows]) (card_pos.mpr live)

/-- Every equal-rank class with a positive budget k of nonneighbours has
at most 5k-1 members. -/
theorem size_lt_five (h : Fibre A S F j k) (positive : 0<k) : F.card<5*k := by
  have out (u : V) (hu : u∈F) : (outN A u∩F).card≤2*k-1 := by
    by_cases live : (outN A u∩F).Nonempty
    · have := head_bound di tri h hu live; omega
    · simp [not_nonempty_iff_eq_empty.mp live]
  have := global_size di h out
  omega

/-- The exact row cap is floor((3k-1)/2). For even k the class size is
therefore at most 4k-1. -/
theorem size_of_rungs (h : Fibre A S F j k) (positive : 0<k)
    (lower : ∀ u∈F, k<(outN A u∩F).card → NoHost 3 ((outN A u∩F).card-k)) :
    F.card≤4*k ∧ (Even k → F.card<4*k) := by
  have out (u : V) (hu : u∈F) : (outN A u∩F).card≤(3*k-1)/2 := by
    by_cases large : k<(outN A u∩F).card
    · have := head_bound_of_rung di tri h hu large (lower u hu large); omega
    · omega
  have bound := global_size di h out
  refine ⟨by omega,?_⟩
  rintro ⟨t,eq⟩
  omega

omit di tri
open CH.TriangleExtremal.OppositePaths

/-- At any order, a directional path set forms an equal-rank class in
the complement of the opposite path set. The size of that opposite set
is deducted from each vertex's total neutral budget. -/
theorem rectangle_fibre {d K : ℕ} (g : RowReplacement.Regular A d) {u v : V}
    (budget : ∀ a∈via A u v, (neutral A a).card≤K) :
    Fibre A (univ\via A v u) (via A u v) d (K-(via A v u).card) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => ((RowReplacement.neutral_iff ..).mp
      (opposite_cross_neutral g ha e)).1 rfl⟩
  · intro a ha
    have sub : outN A a⊆univ\via A v u := fun b hb => mem_sdiff.mpr ⟨mem_univ _,fun e =>
      ((RowReplacement.neutral_iff ..).mp (opposite_cross_neutral g ha e)).2.2 ((mem_outN ..).mp hb)⟩
    rw [inter_eq_left.mpr sub,g.degree]
  · intro a ha
    have eq : neutral A a∩(univ\via A v u)=neutral A a\via A v u := by ext x; simp
    rw [eq]
    have sub : via A v u⊆neutral A a := fun _ h => opposite_cross_neutral g ha h
    have split := card_sdiff_add_card_eq_card sub
    have inc := budget a ha
    omega

theorem rectangle_of_neutral_cap {d K : ℕ} (g : RowReplacement.Regular A d) {u v : V}
    (budget : ∀ a∈via A u v, (neutral A a).card≤K) (room : (via A v u).card<K) :
    (via A u v).card<5*(K-(via A v u).card) :=
  size_lt_five g.digon g.triangle (rectangle_fibre g budget) (by omega)

/-- The hole count and indegree are measured at this particular
intermediate a. No indegree floor on the other members of its side is used. -/
theorem rectangle_row_of_rung {d : ℕ} (g : RowReplacement.Regular A d) {u v a : V}
    (ha : a∈via A u v) (positive : (via A v u).card<(neutral A a).card)
    (lower : (neutral A a).card-(via A v u).card<(outN A a∩via A u v).card →
      NoHost 3 ((outN A a∩via A u v).card-((neutral A a).card-(via A v u).card))) :
    2*(outN A a∩via A u v).card+3*(inN A a).card+3*(1+d+(via A v u).card)<3*Fintype.card V := by
  let P := via A u v
  let Q := via A v u
  let S := univ\Q
  let k := (neutral A a).card-Q.card
  have all := rectangle_fibre (u:=u) (v:=v) g (fun x _ => card_le_univ (neutral A x))
  have inside : Q⊆neutral A a := fun _ hb => opposite_cross_neutral g ha hb
  have eq : neutral A a∩S=neutral A a\Q := by ext x; simp [S]
  have size := card_sdiff_add_card_eq_card inside
  have holes : (neutral A a∩S).card≤k := by rw [eq]; dsimp [k]; omega
  have rank (b : V) (hb : b∈outN A a∩P) : (outN A a∩S).card≤(outN A b∩S).card :=
    ((all.rank a ha).trans (all.rank b (mem_inter.mp hb).2).symm).le
  have localBound : 2*(outN A a∩P).card<3*k := by
    by_cases large : k<(outN A a∩P).card
    · exact head_bound_of_rung_local g.digon g.triangle all.sub rank holes large (lower large)
    · dsimp only [k,Q,P] at *; omega
  obtain ⟨r,s⟩ := partition_sizes (fun x e => g.digon x x e e) g.digon a
  rw [g.degree] at r
  dsimp only [k,Q,P] at localBound
  omega

private theorem path_fibre {d : ℕ} (g : RowReplacement.Regular A d) (order : Fintype.card V+1=3*d)
    {u v : V} (mass : d+4+(joint A u v).card≤(via A u v).card+(via A v u).card)
    (floor : ∀ a∈via A u v, d≤(inN A a).card+2) :
    Fibre A (univ\via A v u) (via A u v) d ((via A u v).card-(joint A u v).card-4) := by
  have budget (a : V) (ha : a∈via A u v) : (neutral A a).card≤d := by
    obtain ⟨left,right⟩ := partition_sizes (fun x e => g.digon x x e e) g.digon a
    rw [g.degree] at left
    have := floor a ha
    omega
  have F := rectangle_fibre g budget
  exact ⟨F.sub,F.rank,fun a ha => by have := F.missing a ha; omega⟩

/-- A common-parent-sensitive lower bound on either side of a heavy
rectangle, with a d-2 indegree floor just on that side. -/
theorem rectangle_size {d : ℕ} (g : RowReplacement.Regular A d) (order : Fintype.card V+1=3*d)
    {u v : V} (mass : d+4+(joint A u v).card≤(via A u v).card+(via A v u).card)
    (floor : ∀ a∈via A u v, d≤(inN A a).card+2) :
    5*(joint A u v).card+21≤4*(via A u v).card := by
  have six := six_on_floor_side g order mass floor
  have bound := size_lt_five g.digon g.triangle (path_fibre g order mass floor) (by omega)
  omega

/-- Only lower triangle rungs through c+3 are needed for the sharper
rectangle inequality, where c counts the common parents of the two roots. -/
theorem rectangle_size_of_rungs {d : ℕ} (g : RowReplacement.Regular A d) (order : Fintype.card V+1=3*d)
    {u v : V} (mass : d+4+(joint A u v).card≤(via A u v).card+(via A v u).card)
    (floor : ∀ a∈via A u v, d≤(inN A a).card+2)
    (lower : ∀ r, 0<r → r≤(joint A u v).card+3 → NoHost 3 r) :
    4*(joint A u v).card+16≤3*(via A u v).card := by
  let P := via A u v
  have six := six_on_floor_side g order mass floor
  have available (a : V) (ha : a∈P) : (outN A a∩P).card<P.card := by
    have sub : outN A a∩P⊆P.erase a := fun x hx => mem_erase.mpr
      ⟨by rintro rfl; have e := (mem_outN ..).mp (mem_inter.mp hx).1; exact g.digon _ _ e e,(mem_inter.mp hx).2⟩
    have b := card_le_card sub
    rw [card_erase_of_mem ha] at b
    have pos := card_pos.mpr (show P.Nonempty from ⟨a,ha⟩)
    omega
  have bound := size_of_rungs g.digon g.triangle (path_fibre g order mass floor) (by omega) (by
    intro a ha large
    have fits := available a ha
    change (outN A a∩via A u v).card<(via A u v).card at fits
    exact lower _ (by omega) (by omega))
  omega

end CH.TriangleExtremal.RankClass

/-- info: 'CH.TriangleExtremal.RankClass.rectangle_size_of_rungs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleExtremal.RankClass.rectangle_size_of_rungs

/-- info: 'CH.TriangleExtremal.RankClass.rectangle_row_of_rung' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleExtremal.RankClass.rectangle_row_of_rung
