import checkpoints.compromise_generic_20261201.cg_TagSamples

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

/-- If a vertex compares to an entire class, each internal arc from it strictly
decreases the number of heads in that class. Only the first vertex needs this property. -/
theorem rank_drop (di : ∀ u v, A u v → ¬A v u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    {S : Finset V} {u v : V} (rel : ∀ x∈S, x≠u → A u x ∨ A x u) (hv : v∈S) (uv : A u v) :
    (outN A v∩S).card<(outN A u∩S).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨vx,xs⟩:=mem_inter.mp hx
    have arc := (mem_outN ..).mp vx
    have xu : x≠u := by rintro rfl; exact di _ _ uv arc
    exact mem_inter.mpr ⟨(mem_outN ..).mpr ((rel x xs xu).resolve_right (tri _ _ _ uv arc)),xs⟩
  · intro eq
    have mem : v∈outN A u∩S := mem_inter.mpr ⟨(mem_outN ..).mpr uv,hv⟩
    rw [←eq] at mem
    have loop := (mem_outN ..).mp (mem_inter.mp mem).1
    exact di v v loop loop

theorem ranks_injective (di : ∀ u v, A u v → ¬A v u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    {S R : Finset V} (sub : R⊆S) (rel : ∀ u∈R, ∀ x∈S, x≠u → A u x ∨ A x u) :
    (R : Set V).InjOn (fun u => (outN A u∩S).card) := by
  intro u hu v hv eq
  change (outN A u∩S).card=(outN A v∩S).card at eq
  by_contra different
  rcases rel u hu v (sub hv) (Ne.symm different) with uv|vu
  · have lt := rank_drop di tri (rel u hu) (sub hv) uv; omega
  · have lt := rank_drop di tri (rel v hv) (sub hu) vu; omega

/-- Count the vertices whose internal outdegrees lie in any specified set of ranks. -/
theorem count_ranks (di : ∀ u v, A u v → ¬A v u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    {S R : Finset V} (sub : R⊆S) (rel : ∀ u∈R, ∀ x∈S, x≠u → A u x ∨ A x u) (K : Finset ℕ) :
    (R.filter fun u => (outN A u∩S).card∈K).card≤K.card := by
  apply card_le_card_of_injOn (fun u => (outN A u∩S).card) (fun _ h => (mem_filter.mp h).2)
  exact (ranks_injective di tri sub rel).mono (filter_subset _ _)

theorem Context.row_comparable (H : Context A s y) (narrow : s.z<s.d) {u v : V}
    (hu : u∈outN A y) (full : (inN A u).card=s.h) (hv : v∈outN A y) (vu : v≠u) : A u v ∨ A v u := by
  have bound := row_overlap H.reg hu hv
  rw [H.full,H.order] at bound
  unfold Frame.pop at bound
  exact comparable_of_shared vu.symm (H.zero u full) (card_pos.mp (by omega))

theorem Context.row_rank_floor (H : Context A s y) (narrow : s.z<s.d) {u : V}
    (hu : u∈outN A y) (full : (inN A u).card=s.h) : 3*(s.d-s.z)+1≤(outN A u∩outN A y).card := by
  let S := outN A y
  let k := StarSampling.actual A y u
  have ne : u≠y := by rintro rfl; exact H.loop _ ((mem_outN ..).mp hu)
  have both : (outN A u∩S)∪(inN A u∩S)=S.erase u := by
    ext x
    simp only [mem_union,mem_inter,mem_erase,mem_inN,mem_outN]
    constructor
    · rintro (⟨a,xs⟩|⟨a,xs⟩) <;> exact ⟨by rintro rfl; exact H.loop _ a,xs⟩
    · rintro ⟨xu,xs⟩; exact (H.row_comparable narrow hu full xs xu).imp (fun h => ⟨h,xs⟩) (fun h => ⟨h,xs⟩)
  have dis : Disjoint (outN A u∩S) (inN A u∩S) := disjoint_left.mpr fun _ a b =>
    H.reg.digon _ _ ((mem_outN ..).mp (mem_inter.mp a).1) ((mem_inN ..).mp (mem_inter.mp b).1)
  have eq := congrArg card both
  rw [card_union_of_disjoint dis,card_erase_of_mem hu,H.reg.degree] at eq
  have one := (tag_row (s:=s) u).mpr ((mem_outN ..).mp hu)
  have bb := (H.budget_counts ne ne ne).1
  have on : active s (triple (tagCol A s y) (CH.CompromiseEleven.Flags.mode A) u u u) 0=true := by
    simp [active,triple,one,narrow]
  have bound := bb on
  change 3*(k.inA+k.inZ)+2*k.outA+(if group (tagCol A s y u)=2 then 1 else 4)≤3*s.z at bound
  change k.outA+k.inA=s.d-1 at eq
  change 3*(s.d-s.z)+1≤k.outA
  simp [one] at bound; omega

theorem Context.rich_heads (H : Context A s y) (narrow : s.z<s.d) :
    ((outN A y).filter (fun u => (inN A u).card=s.h)).card≤s.d-(3*(s.d-s.z)+1) := by
  let S := outN A y
  let R := S.filter (fun u => (inN A u).card=s.h)
  let K := Ico (3*(s.d-s.z)+1) s.d
  have sub : R⊆S := filter_subset _ _
  have lower (u : V) (hu : u∈R) := H.row_rank_floor narrow (sub hu) (mem_filter.mp hu).2
  have upper (u : V) (hu : u∈R) : (outN A u∩S).card<s.d := by
    have within : outN A u∩S ⊆ S.erase u := fun x hx => mem_erase.mpr
      ⟨by rintro rfl; exact H.loop _ ((mem_outN ..).mp (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have bound := card_le_card within
    have pos := card_pos.mpr ⟨u,sub hu⟩
    rw [card_erase_of_mem (sub hu)] at bound
    have size : S.card=s.d := H.reg.degree y
    omega
  have bound := count_ranks H.reg.digon H.reg.triangle sub
    (fun _ hu _ hx ne => H.row_comparable narrow (sub hu) (mem_filter.mp hu).2 hx ne) K
  have ok : R.filter (fun u => (outN A u∩S).card∈K)=R :=
    filter_eq_self.mpr (fun u hu => mem_Ico.mpr ⟨lower u hu,upper u hu⟩)
  rw [ok,Nat.card_Ico] at bound
  exact bound

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.rich_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.rich_heads