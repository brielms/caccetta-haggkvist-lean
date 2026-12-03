import checkpoints.compromise_generic_20261201.cg_RootColours

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Regular (A : V → V → Prop) [DecidableRel A] (d : ℕ) : Prop where
  digon : ∀ u v, A u v → ¬A v u
  triangle : ∀ u v w, A u v → A v w → ¬A w u
  degree : ∀ u, (outN A u).card=d

def replace (A : V → V → Prop) (x b t u v : V) : Prop :=
  if u=x then v=t ∨ (v≠b ∧ A u v) else A u v

instance (A : V → V → Prop) [DecidableRel A] (x b t : V) : DecidableRel (replace A x b t) :=
  fun u v => inferInstanceAs (Decidable (if u=x then v=t ∨ (v≠b ∧ A u v) else A u v))

variable {A : V → V → Prop} [DecidableRel A] {d h : ℕ}

theorem regular_replace (g : Regular A d) {x b t : V} (old : A x b) (fresh : ¬A x t)
    (distinct : x≠t) (back : ¬A t x) (short : ∀ m, A t m → ¬A m x) :
    Regular (replace A x b t) d := by
  have sub (u v : V) (e : replace A x b t u v) : A u v ∨ (u=x ∧ v=t) := by
    unfold replace at e; split at e <;> grind
  refine ⟨?_,?_,?_⟩
  · intro u v uv vu
    have := sub u v uv
    have := sub v u vu
    grind [g.digon]
  · intro u v w uv vw wu
    have := sub u v uv
    have := sub v w vw
    have := sub w u wu
    grind [g.triangle]
  · intro u
    by_cases ux : u=x
    · subst u
      have row : outN (replace A x b t) x=insert t ((outN A x).erase b) := by
        ext v; simp [replace]
      have absent : t∉(outN A x).erase b := fun hit => fresh ((mem_outN ..).mp (mem_of_mem_erase hit))
      rw [row,card_insert_of_notMem absent,card_erase_of_mem ((mem_outN ..).mpr old)]
      have positive := card_pos.mpr (show (outN A x).Nonempty from ⟨b,(mem_outN ..).mpr old⟩)
      have := g.degree x
      omega
    · have row : outN (replace A x b t) u=outN A u := by ext v; simp [replace,ux]
      rw [row,g.degree]

theorem gain (x b t : V) (fresh : ¬A x t) :
    (inN (replace A x b t) t).card=(inN A t).card+1 := by
  have e : inN (replace A x b t) t=insert x (inN A t) := by
    ext u; by_cases ux : u=x <;> simp [replace,ux]
  rw [e,card_insert_of_notMem (by simpa using fresh)]

theorem neutral_iff (y x : V) :
    x∈neutral A y ↔ x≠y ∧ ¬A x y ∧ ¬A y x := by simp [neutral,available,and_assoc]

/-- A universal upper bound on indegrees forces every neutral vertex to be
two steps downstream of a vertex attaining that bound. -/
theorem reach_of_ceiling (g : Regular A d) (pos : 0<d)
    (ceiling : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d → ∀ y, (inN E y).card≤h)
    {y x : V} (full : (inN A y).card=h) (outside : x∈neutral A y) :
    ∃ m, A y m ∧ A m x := by
  classical
  obtain ⟨xy,absent,back⟩ := (neutral_iff ..).mp outside
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<(outN A x).card by rw [g.degree]; exact pos)
  by_contra! short
  have keep := regular_replace g ((mem_outN ..).mp hb) absent xy back short
  have limit := ceiling _ keep y
  rw [gain _ _ _ absent,full] at limit
  omega

/-- If every regular orientation has zero returns at indegree h, every head
of such a root reaches each neutral vertex in at most two steps. -/
theorem reach_of_zero (g : Regular A d) (pos : 0<d)
    (zero : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d →
      ∀ y, (inN E y).card=h → mark E y true=∅)
    {y a x : V} (full : (inN A y).card=h) (head : A y a) (outside : x∈neutral A y) :
    A a x ∨ ∃ m, A a m ∧ A m x := by
  classical
  obtain ⟨xy,noXY,noYX⟩ := (neutral_iff ..).mp outside
  have ay : a≠y := by rintro rfl; exact g.digon _ _ head head
  have xa : x≠a := by rintro rfl; exact noYX head
  have not_return {E : V → V → Prop} [DecidableRel E] (clean : Regular E d)
      (size : (inN E y).card=h) (non : x∈neutral E y) (ya : E y a) : ¬E x a := by
    intro hit
    have member : x∈mark E y true := mem_filter.mpr ⟨non,Or.inr ⟨a,mem_inter.mpr
      ⟨(mem_outN ..).mpr hit,(mem_outN ..).mpr ya⟩⟩⟩
    rw [zero _ clean y size] at member
    exact notMem_empty _ member
  have absent := not_return g full outside head
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<(outN A x).card by rw [g.degree]; exact pos)
  by_contra! missing
  let E := replace A x b a
  have clean : Regular E d := regular_replace g ((mem_outN ..).mp hb) absent xa missing.1 missing.2
  have incoming : inN E y=inN A y := by ext u; by_cases ux : u=x <;> simp [E,replace,ux,ay.symm,noXY]
  have non : x∈neutral E y := (neutral_iff ..).mpr ⟨xy,by simp [E,replace,ay.symm,noXY],
    by simpa [E,replace,xy.symm] using noYX⟩
  exact not_return clean (by rw [incoming,full]) non (by simpa [E,replace,xy.symm] using head)
    (by simp [E,replace])

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.reach_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.reach_of_zero
