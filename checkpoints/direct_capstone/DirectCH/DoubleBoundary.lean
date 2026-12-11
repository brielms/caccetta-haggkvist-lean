import checkpoints.direct_capstone.DirectCH.SharpTwo
import checkpoints.direct_capstone.DirectCH.ChainCharge
import checkpoints.direct_capstone.DirectCH.ForkShape
import checkpoints.direct_capstone.DirectCH.ForkUnique
import checkpoints.direct_capstone.DirectCH.ForkSaving
import checkpoints.direct_capstone.DirectCH.ForkThree

/-! # Fractional copositivity through twice the girth

Singleton rows form chains. A branch following k singleton rows has
at most k + 2 successors unless the entire layer count is tight.
Positive tight chains force two disjoint shortest cycles. At length
zero, each tight row selects a different chain saving at least one
unit. The resulting total bound contradicts the critical balances.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset CycleExterior
noncomputable section

namespace PurePSDCriticalObstruction
variable {q m : ℕ} (P : PurePSDCriticalObstruction q m)

/-- Maximality supplies a short return for each absent edge. -/
lemma short_complete : ShortReturnComplete P.adj q := by
  obtain ⟨E, sub, free, complete⟩ := exists_shortReturnComplete P.adj P.hfree
  have eq : E = P.adj := by
    funext u v
    apply propext
    refine ⟨fun e => ?_, sub u v⟩
    by_contra hn
    have ne : u ≠ v := by
      intro h
      subst v
      exact isQFree_irrefl (by have := P.hq; omega) free u e
    apply P.hmax u v ne hn
    apply isQFree_mono _ free
    rintro i j (h | ⟨rfl, rfl⟩)
    · exact sub i j h
    exact e
  rwa [eq] at complete

include P in
/-- No maximal pure critical obstruction has order 2q + 2. -/
theorem no_double (hm : m = 2 * q + 2) : False := by
  classical
  let _ := P.decAdj
  have hq := P.hq
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  have rev (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj z x ∧ ¬ P.adj z y := by
    by_contra! h
    exact P.not_inN_subset hne (fun _ hz => mem_inN.mpr (h _ (mem_inN.mp hz)))
  have ret (x y : Fin m) (h : P.adj x y) : hasWalk P.adj q y x := by
    obtain ⟨u, hux, _, hyu, _⟩ := P.exists_chordless_q_add_one_cycle_of_arc h
    have w := hasWalk_append hyu (show hasWalk P.adj 1 u x from ⟨x, hux, rfl⟩)
    rwa [show q - 1 + 1 = q by omega] at w
  have incoming (y : Fin m) : ∃ x, P.adj x y := by
    obtain ⟨x, hx⟩ := P.inN_nonempty y
    exact ⟨x, mem_inN.mp hx⟩
  have out (x : Fin m) : ∃ y, P.adj x y := by
    obtain ⟨y, hy⟩ := P.outN_nonempty x
    exact ⟨y, mem_outN.mp hy⟩
  choose f edge using out
  let L := univ.filter fun i => (outN P.adj i).card ≤ 1
  have mem (i : Fin m) : i ∈ L ↔ (outN P.adj i).card ≤ 1 := by simp [L]
  have row (i : Fin m) (hi : i ∈ L) (j : Fin m) : P.adj i j ↔ f i = j := by
    constructor
    · intro h
      exact card_le_one.mp ((mem i).mp hi) _ (mem_outN.mpr (edge i)) _ (mem_outN.mpr h)
    · rintro rfl; exact edge i
  have col (i : Fin m) (hi : i ∈ L) (j : Fin m) (h : P.adj j (f i)) : j = i := by
    by_contra ne
    obtain ⟨z, hiz, hjz⟩ := sep i j (Ne.symm ne)
    exact hjz (((row i hi z).mp hiz) ▸ h)
  have small : L.card < q := by
    obtain ⟨_, _, _, _, hl, _⟩ := P.exists_tight_chain hm
    exact hl
  have pred {s : Fin m} (hs : s ∉ L.image f) (a : Fin m) (ha : P.adj a s) : a ∉ L :=
    fun hl => hs (mem_image.mpr ⟨a, hl, (row a hl s).mp ha⟩)
  have shape (x s k) (hs : s ∉ L.image f) (hk : k ≤ L.card)
      (path : hasWalk (fun a b => b ∈ L ∧ P.adj b a) k x s)
      (big : k + 3 ≤ (outN P.adj x).card) : k = 0 ∧ Cubic P.adj q x := by
    obtain ⟨deg, width, all⟩ := tight_chain P.hfree (by simpa using hm) sep rev ret incoming
      L mem f row col (hk.trans small.le) hs path big
    obtain ⟨bound, last, _⟩ := tight_length hq P.hfree sep ret L mem (hk.trans_lt small)
      (pred hs) path deg width all
    by_cases pos : 0 < k
    · obtain ⟨C, E, hc, he, apart⟩ := P.disjoint_cycles_of_positive_tight hm pos bound
        last (pred hs) path deg width all
      exact (P.no_disjoint_cycles hm C E hc he apart).elim
    have eq : k = 0 := by omega
    subst k
    have eq' : x = s := path
    subst s
    exact ⟨rfl, hq, P.hfree, P.short_complete, sep, rev, P.no_disjoint_cycles hm, deg,
      last, width, all⟩
  have cap (x s k) (hs : s ∉ L.image f) (hk : k ≤ L.card)
      (path : hasWalk (fun a b => b ∈ L ∧ P.adj b a) k x s) :
      (outN P.adj x).card ≤ k + 2 + (if k = 0 then 1 else 0) := by
    by_cases big : k + 3 ≤ (outN P.adj x).card
    · obtain ⟨zero, cb⟩ := shape x s k hs hk path big
      rw [cb.deg, zero]
      decide
    omega
  let R := fun x j => ∃ h t A B b p u v, Ends P.adj q x h t j A B b p u v
  have inj (x y j) (fx : R x j) (fy : R y j) : x = y := by
    obtain ⟨_, _, _, _, _, _, _, _, F⟩ := fx
    obtain ⟨_, _, _, _, _, _, _, _, G⟩ := fy
    by_cases three : q = 3
    · exact (P.no_ends_three three hm F).elim
    exact Ends.unique (by omega) F G
  have cost : L.card < ∑ i, ((outN P.adj i).card - 2) := by
    have : m + L.card ≤ 2 * q + 1 + ∑ i, ((outN P.adj i).card - 2) := P.edge_excess_bound.1
    omega
  apply cost.not_ge
  refine charge_chains P.hfree L mem f row col small.le cap R inj ?_
  intro x hs deg
  have cb := (shape x x 0 hs (Nat.zero_le _) rfl deg.ge).2
  obtain ⟨h, t, j, A, B, b, H⟩ := cb.fork
  obtain ⟨p, u, v, F⟩ := H.ends
  by_cases three : q = 3
  · exact (P.no_ends_three three hm F).elim
  obtain ⟨z, n, save⟩ := F.saving (by omega) L mem f col
  exact ⟨j, z, n, ⟨h, t, A, B, b, p, u, v, F⟩, save⟩

end PurePSDCriticalObstruction

/-- Full fractional box inequality through order 2q + 2 at every cutoff. -/
theorem mSubFracCopos_le_twice_add_two {q m : ℕ} (hq : 3 ≤ q) (hm : 2 ≤ m)
    (bound : m ≤ 2 * q + 2) : MSubFracCopos q m := by
  by_cases le : m ≤ 2 * q + 1
  · exact mSubFracCopos_le_twice_add_one hq hm le
  by_contra fail
  obtain ⟨P⟩ := maximal_core_of_first_failure hq hm
    (fun k hk hkm => mSubFracCopos_le_twice_add_one hq hk (by omega)) fail
  exact P.no_double (by omega)

theorem degreeProduct_le_twice_add_two {V : Type*} [Fintype V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q)
    (hm : 2 ≤ Fintype.card V) (bound : Fintype.card V ≤ 2 * q + 2) :
    DegreeProduct D q :=
  DegreeProduct.of_frac (by omega) hm (mSubFracCopos_le_twice_add_two hq hm bound) hf

/-- The one-sided inequality for arbitrary positive weights on every
nonempty support through twice the girth. -/
theorem weighted_vertex_le_twice_add_two {V : Type*} [Fintype V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q)
    (bound : Fintype.card V ≤ 2 * q + 2) (w : V → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ i, w i + (q : ℝ) * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  by_cases hm : 2 ≤ Fintype.card V
  · obtain ⟨i, hi⟩ := DegreeProduct.outward (by omega) hm
      (mSubFracCopos_le_twice_add_two hq hm bound) hf w w hw hw le_rfl
    exact ⟨i, by linarith⟩
  exact weighted_vertex_le_twice_add_one hq hf (by omega) w hw

end
end LeanCH.DirectCapstone
