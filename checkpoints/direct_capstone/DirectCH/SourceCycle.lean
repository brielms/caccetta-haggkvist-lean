import checkpoints.direct_capstone.DirectCH.DonorCover

/-! # Eliminating cycles of sources in outgoing neighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Donor
open UnitLoads TiedNeighborhoods SeymourCuts
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {u x : V}

/-- At u, the successor x points to every other successor. -/
def Leads (D : V → V → Prop) (u x : V) : Prop :=
  D u x ∧ ∀ j, D u j → j ≠ x → D x j

def Closed (D : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∃ x ∈ S, Leads D u x

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma Leads.unique (hf : IsQFree D 3) (h : Leads D u x) {y : V} (k : Leads D u y) :
    x = y := by
  by_contra! ne
  exact asym hf (h.2 _ k.1 ne.symm) (k.2 _ h.1 ne)

variable [Nonempty V]

/-- An outside target splits a proper closed set. The vertices
pointing to that target form a strictly smaller closed set. -/
theorem Closed.spans (c : Closed D S) (ne : S.Nonempty) (F : ShiftFirst D 3) :
    S = univ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_contra miss
    have large : 2 ≤ S.card := by
      obtain ⟨a,ha⟩ := ne
      obtain ⟨b,hb,h⟩ := c a ha
      exact one_lt_card.mpr ⟨a,ha,b,hb,distinct F.free h.1⟩
    have small : S.card < Fintype.card V := by
      rw [← card_univ]
      exact card_lt_card (ssubset_iff_of_subset (subset_univ _) |>.mpr
        (by by_contra! no; exact miss (eq_univ_of_forall fun i => no i (mem_univ i))))
    obtain ⟨i,hi,a,ha,b,hb,no,hit⟩ := F.reverse.split_heads S large small
    let T := S.filter fun u => D u i
    have sub : T ⊂ S := ⟨filter_subset _ _,fun le => no (mem_filter.mp (le ha)).2⟩
    have good : Closed D T := by
      intro u hu
      obtain ⟨us,ui⟩ := mem_filter.mp hu
      obtain ⟨x,xs,h⟩ := c u us
      exact ⟨x,mem_filter.mpr ⟨xs,h.2 i ui (fun eq => hi (eq.symm ▸ xs))⟩,h⟩
    have full := ih T sub good ⟨b,mem_filter.mpr ⟨hb,hit⟩⟩
    exact hi (sub.1 (by rw [full]; exact mem_univ _))

/-- Two nonadjacent successors would have a proper, nonempty,
closed set of common predecessors. -/
lemma Closed.clique (c : Closed D univ) (F : ShiftFirst D 3) (i : V) :
    Clique D (outN D i) := by
  intro a ha b hb ne
  by_contra! bad
  let T := inN D a ∩ inN D b
  have keep : Closed D T := by
    intro u hu
    obtain ⟨ua,ub⟩ := mem_inter.mp hu
    obtain ⟨x,_,h⟩ := c u (mem_univ _)
    have xa : x ≠ a := by
      rintro rfl
      exact bad.1 (h.2 _ (mem_inN.mp ub) ne.symm)
    have xb : x ≠ b := by
      rintro rfl
      exact bad.2 (h.2 _ (mem_inN.mp ua) ne)
    exact ⟨x,mem_inter.mpr ⟨mem_inN.mpr (h.2 _ (mem_inN.mp ua) xa.symm),
      mem_inN.mpr (h.2 _ (mem_inN.mp ub) xb.symm)⟩,h⟩
  have full := keep.spans ⟨i,mem_inter.mpr ⟨mem_inN.mpr (mem_outN.mp ha),
    mem_inN.mpr (mem_outN.mp hb)⟩⟩ F
  exact no_self F.free a (mem_inN.mp (mem_inter.mp (show a ∈ T by rw [full]; simp)).1)

/-- Positive equalization forces at least one new successor at the
next vertex, replacing the one lost. -/
lemma Leads.degree (h : Leads D u x) (F : ShiftFirst D 3) :
    (outN D u).card ≤ (outN D x).card := by
  obtain ⟨w,pw,b,eq⟩ := Ranked.first_flat F
  have fresh : ¬outN D x ⊆ outN D u := by
    intro sub
    have add : insert x (outN D x) ⊆ outN D u := insert_subset (mem_outN.mpr h.1) sub
    have le := sum_le_sum_of_subset_of_nonneg add (fun j _ _ => (pw j).le)
    rw [sum_insert (by simp [mem_outN,no_self F.free])] at le
    linarith only [le,pw x,pw u,eq u,eq x]
  have strict : (outN D u).erase x ⊂ outN D x := by
    refine ⟨fun j hj => mem_outN.mpr (h.2 _ (mem_outN.mp (mem_erase.mp hj).2)
      (mem_erase.mp hj).1),fun rev => fresh (rev.trans (erase_subset _ _))⟩
  have lt := card_lt_card strict
  rw [card_erase_of_mem (mem_outN.mpr h.1)] at lt
  omega

lemma Closed.regular (c : Closed D univ) (F : ShiftFirst D 3) :
    ∃ r, ∀ i, (outN D i).card = r := by
  obtain ⟨a,_,best⟩ := exists_max_image univ (fun i => (outN D i).card) univ_nonempty
  let T := univ.filter fun i => (outN D a).card ≤ (outN D i).card
  have keep : Closed D T := by
    intro i hi
    obtain ⟨x,hx,h⟩ := c i (mem_univ _)
    exact ⟨x,mem_filter.mpr ⟨hx,(mem_filter.mp hi).2.trans (h.degree F)⟩,h⟩
  have full := keep.spans ⟨a,mem_filter.mpr ⟨mem_univ a,le_rfl⟩⟩ F
  exact ⟨_,fun i => le_antisymm (best i (mem_univ _))
    (mem_filter.mp (show i ∈ T by rw [full]; simp)).2⟩

lemma high (F : ShiftFirst D 3) : ∃ i, Fintype.card V ≤ 3 * (outN D i).card := by
  by_contra! no
  have bad := F.signed_nonneg (fun _ => -1) (fun i => by
    rw [shiftMat_load]
    simp only [sum_const,nsmul_eq_mul,card_univ,Nat.cast_ofNat]
    have h : 1 + 3 * ((outN D i).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (show 1 + 3 * (outN D i).card ≤ Fintype.card V by have := no i; omega)
    linarith only [h]) (Classical.arbitrary V)
  norm_num at bad

/-- No nonempty set can keep choosing a source internally.
The spanning case is excluded by a sink in each outgoing tournament. -/
theorem no_closed (F : ShiftFirst D 3) (ne : S.Nonempty) (c : Closed D S) : False := by
  rw [c.spans ne F] at c
  obtain ⟨r,reg⟩ := c.regular F
  obtain ⟨a,hi⟩ := high F
  rw [reg] at hi
  obtain ⟨i,back⟩ := high F.reverse
  change Fintype.card V ≤ 3 * (inN D i).card at back
  have cl : Clique (revAdj D) (outN D i) :=
    fun _ hj _ hk ne => (c.clique F i hj hk ne).symm
  obtain ⟨j,ij⟩ := F.has_exit i
  obtain ⟨b,hb,last⟩ := cl.source F.reverse.free ⟨j,mem_outN.mpr ij⟩
  have ib := mem_outN.mp hb
  have sub : outN D b ⊆ holes D i := by
    intro k hk
    have bk := mem_outN.mp hk
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,isQFree_no_tri le_rfl F.free ib bk⟩
    · rintro rfl
      exact asym F.free ib bk
    intro ik
    exact asym F.free bk (last k (mem_outN.mpr ik) (distinct F.free bk))
  have le := card_le_card sub
  rw [reg] at le
  have mass := SeymourCuts.mass F.free (fun _ => 1) i
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,reg] at mass
  have n : (inN D i).card + r + (holes D i).card + 1 = Fintype.card V := by
    exact_mod_cast mass
  omega

end Donor

end
end LeanCH.DirectCapstone.SquareLift
