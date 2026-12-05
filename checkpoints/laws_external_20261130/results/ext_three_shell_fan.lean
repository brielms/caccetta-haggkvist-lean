import checkpoints.laws_external_20261130.results.ext_boundary_fan
import LeanCH.BR.BRq3BallAll
import LeanCH.BR.BR45Base

/-! A2: a fan in the wide third shell of the measured diagonal profiles. -/
namespace LeanCH.BR.ExtThreeShellFan
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtBoundaryFan

/-- High rows cannot fit under the indegree cap supplied by the small-degree ball theorem. -/
theorem low_row_of_ball {D : CH.Digraph} {U H : Finset ℕ} {d q r c : ℕ}
    (hq : 1 ≤ q) (free : QFree D U q) (growth : Ball q d)
    (sub : H ⊆ U) (high : ∀ h ∈ H, r ≤ (outN D U h).card)
    (cap : U.card ≤ d * (q - 1) + 1 + c) (excess : U.card * c < H.card * r) :
    ∃ p ∈ U, (outN D U p).card < d := by
  classical
  by_contra! low
  have incoming : ∀ z ∈ U, (BR45.inN D U z).card ≤ c := by
    intro z hz
    have incl : BR45.inN D U z ⊆ U \ ball D U z (q-1) := by
      intro y hy
      obtain ⟨hyU,hyz⟩ := BR45.mem_inN.mp hy
      exact mem_sdiff.mpr ⟨hyU, fun b => no_back_arc free hz b (by omega) hyz⟩
    have le := card_le_card incl
    rw [card_sdiff_of_subset ball_subset] at le
    have := BR45.ball_of_min growth free low z hz
    omega
  have ha : H.card*r ≤ ∑ h ∈ H, (outN D U h).card := by
    calc
      H.card*r = ∑ _h ∈ H, r := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ _ := sum_le_sum high
  have hb : ∑ h ∈ H, (outN D U h).card ≤ ∑ h ∈ U, (outN D U h).card :=
    sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have hc : ∑ z ∈ U, (BR45.inN D U z).card ≤ U.card*c := by
    calc
      _ ≤ ∑ _z ∈ U, c := sum_le_sum incoming
      _ = U.card*c := sum_const_nat (fun _ _ => rfl)
  have eq : ∑ h ∈ U, (outN D U h).card = ∑ z ∈ U, (BR45.inN D U z).card :=
    Compose.ThinRigid.sum_out_eq_sum_in D U
  omega

/-- For two high shells of total size at least 2r, a punctured prefix of size
at most 3r+3 already forces a row with at most two internal heads. -/
theorem low_two_of_three_shells {D : CH.Digraph} {U H : Finset ℕ} {q r : ℕ}
    (hr : 9 ≤ r) (rq : r ≤ q) (free : QFree D U q)
    (sub : H ⊆ U) (high : ∀ h ∈ H, r ≤ (outN D U h).card)
    (hsize : 2 * r ≤ H.card) (usize : U.card ≤ 3 * r + 3) :
    ∃ p ∈ U, (outN D U p).card ≤ 2 := by
  have hsq := Nat.mul_le_mul_right r hr
  have hprod := Nat.mul_le_mul_right r hsize
  have hlarge : U.card*5 < H.card*r := by nlinarith
  obtain ⟨p,hp,small⟩ := low_row_of_ball (d := 3) (c := 5) (by omega) free
    (BRq3.ball_all q (by omega)) sub high (by omega) hlarge
  exact ⟨p,hp,by omega⟩

/-- Specializes the low-row count to actual BFS layers and discharges the fan condition
on all third shells of the indicated size, including r+2 and r+3. -/
theorem third_shell_fan {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (hr : 9 ≤ r) (rq : r ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (lower : 2 * r ≤ (bfs D V u 1).card + (bfs D V u 2).card)
    (upper : (bfs D V u 1).card + (bfs D V u 2).card + (bfs D V u 3).card ≤ 3 * r + 3)
    (dip : (bfs D V u 4).card + 2 ≤ r) :
    ∃ p ∈ bfs D V u 3, bfs D V u 4 ⊆ outN D V p ∧ (bfs D V u 4).card + 2 = r := by
  classical
  let L := bfs D V u
  let H := L 1 ∪ L 2
  let U := H ∪ L 3
  have incl : U ⊆ V := union_subset (union_subset (bfs_sub hu 1) (bfs_sub hu 2)) (bfs_sub hu 3)
  have h12 : H.card = (L 1).card + (L 2).card :=
    card_union_of_disjoint (bfs_disj 1 2 (by decide))
  have h123 : U.card = H.card + (L 3).card :=
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨bfs_disj 1 3 (by decide),bfs_disj 2 3 (by decide)⟩)
  have place {i v x : ℕ} (i1 : 1 ≤ i) (i3 : i ≤ 3) (vi : v ∈ L i) (hx : x ∈ outN D V v) :
      ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ x ∈ L j := by
    obtain ⟨j,ji,xj⟩ := bfs_step free hu i i1 (by omega) v vi x hx
    refine ⟨j,?_,ji,xj⟩
    by_contra! zero
    have ej : j=0 := by omega
    subst j
    have eq := BRq3.walk_zero (bfs_depth 0 x xj)
    have w := bfs_depth i v vi
    rw [eq] at w
    exact free x (i+1) (by omega) (by omega) (w.snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
  have inU {j x : ℕ} (h1 : 1 ≤ j) (h3 : j ≤ 3) (xj : x ∈ L j) : x ∈ U := by
    have cases : j=1 ∨ j=2 ∨ j=3 := by omega
    rcases cases with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ xj)
    · exact mem_union_left _ (mem_union_right _ xj)
    · exact mem_union_right _ xj
  have high : ∀ h ∈ H, r ≤ (outN D U h).card := by
    intro h hh
    refine (deg h (incl (mem_union_left _ hh))).trans (card_le_card ?_)
    intro x hx
    have pick : ∃ i, 1 ≤ i ∧ i ≤ 2 ∧ h ∈ L i := by
      rcases mem_union.mp hh with h1 | h2
      · exact ⟨1,by decide,by decide,h1⟩
      · exact ⟨2,by decide,by decide,h2⟩
    obtain ⟨i,i1,i2,hi⟩ := pick
    obtain ⟨j,j1,ji,xj⟩ := place i1 (by omega) hi hx
    exact mem_outN.mpr ⟨inU j1 (by omega) xj,(mem_outN.mp hx).2⟩
  change 2*r ≤ (L 1).card + (L 2).card at lower
  change (L 1).card + (L 2).card + (L 3).card ≤ 3*r+3 at upper
  obtain ⟨p,pu,plow⟩ := low_two_of_three_shells hr rq (free.mono_set incl)
    subset_union_left high (by omega) (by omega)
  have p3 : p ∈ L 3 := (mem_union.mp pu).resolve_left (fun h => by have := high p h; omega)
  have leak : outN D V p \ L 4 ⊆ outN D U p := by
    intro x hx
    obtain ⟨xm,x4⟩ := mem_sdiff.mp hx
    obtain ⟨j,j1,j4,xj⟩ := place (by decide : 1 ≤ 3) le_rfl p3 xm
    have j3 : j ≤ 3 := by
      by_contra! h
      have je : j=4 := by omega
      exact x4 (je ▸ xj)
    exact mem_outN.mpr ⟨inU j1 j3 xj,(mem_outN.mp xm).2⟩
  have quota := deg p (incl pu)
  have leak2 := (card_le_card leak).trans plow
  have wf : (L 4).card+2 ≤ r := dip
  have size := card_le_card_sdiff_add_card (s := outN D V p) (t := L 4)
  exact ⟨p,p3,complete_of_small_leak quota wf leak2,show (L 4).card+2=r by omega⟩

#print axioms low_row_of_ball
#print axioms low_two_of_three_shells
#print axioms third_shell_fan
end LeanCH.BR.ExtThreeShellFan
