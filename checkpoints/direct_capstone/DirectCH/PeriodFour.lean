import checkpoints.direct_capstone.DirectCH.ResidualFlowCapstone

/-! # A regular family with four types of blocks -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PeriodFour
open Finset
open scoped Classical
noncomputable section

open ResidualFlow

variable {t : ℕ}

abbrev Slot (t : ℕ) := Fin (12 * t + 4)

def tag (x : Slot t) : Fin 4 := ⟨x.val % 4, by omega⟩

def width (i : Fin 4) : ℕ := if i = 0 then 8 else if i = 2 then 6 else 7

def inner (i : Fin 4) : ℕ := if i = 1 then 2 else if i = 3 then 0 else 1

lemma widths (i : Fin 4) : 3 * inner i < width i := by fin_cases i <;> decide

abbrev Vertex (t : ℕ) := Σ i : Slot t, Fin (width (tag i))

def dist (n a b : ℕ) : ℕ := if a ≤ b then b - a else n - a + b

def band (m : ℕ) (x y : Vertex t) : Prop :=
  if x.1 = y.1 then
    0 < dist (width (tag x.1)) x.2.val y.2.val ∧
      dist (width (tag x.1)) x.2.val y.2.val ≤ m * inner (tag x.1)
  else
    0 < dist (12 * t + 4) x.1.val y.1.val ∧
      dist (12 * t + 4) x.1.val y.1.val ≤ m * (4 * t + 1)

instance decBand (m : ℕ) : DecidableRel (band (t := t) m) :=
  fun _ _ => by unfold band; infer_instance

abbrev graph (t : ℕ) : Vertex t → Vertex t → Prop := band 1

private lemma compose {n a b c d : ℕ} (ha : a < n) (hb : b < n) (_hc : c < n)
    (small : 3 * d < n)
    (ab : 0 < dist n a b ∧ dist n a b ≤ d) (bc : 0 < dist n b c ∧ dist n b c ≤ d) :
    a ≠ c ∧ 0 < dist n a c ∧ dist n a c ≤ 2 * d := by
  unfold dist at *
  split_ifs at * <;> omega

private lemma no_back {n a b d : ℕ} (ha : a < n) (hb : b < n) (small : 3 * d < n)
    (ab : 0 < dist n a b ∧ dist n a b ≤ 2 * d)
    (ba : 0 < dist n b a ∧ dist n b a ≤ d) : False := by
  unfold dist at *
  split_ifs at * <;> omega

lemma wider {x y : Vertex t} (h : graph t x y) : band 2 x y := by
  unfold graph band at h
  unfold band
  split_ifs at * <;> omega

lemma two {x y z : Vertex t} (h : graph t x y) (g : graph t y z) : band 2 x z := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  rcases z with ⟨k,c⟩
  simp only [graph,band,one_mul] at *
  by_cases ij : i = j
  · subst j
    by_cases ik : i = k
    · subst k
      simp only [ite_true] at *
      exact (compose a.isLt b.isLt c.isLt (widths _) h g).2
    simp only [ite_eq_right ik] at g ⊢
    omega
  by_cases jk : j = k
  · subst k
    simp only [ite_eq_right ij] at h ⊢
    omega
  simp only [ite_eq_right ij,ite_eq_right jk] at h g
  have path := compose i.isLt j.isLt k.isLt (d := 4 * t + 1) (by omega) h g
  rw [ite_eq_right (show i ≠ k from fun e => path.1 (congrArg Fin.val e))]
  exact path.2

lemma no_return {x y : Vertex t} (h : band 2 x y) (g : graph t y x) : False := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  simp only [graph,band,one_mul] at h g
  by_cases ij : i = j
  · subst j
    simp only [ite_true] at h g
    exact no_back a.isLt b.isLt (widths _) h g
  rw [ite_eq_right ij] at h
  rw [ite_eq_right (Ne.symm ij)] at g
  exact no_back i.isLt j.isLt (d := 4 * t + 1) (by omega) h g

theorem free (t : ℕ) : IsQFree (graph t) 3 := by
  intro k lo hi x bad
  interval_cases k
  · obtain ⟨_,h,rfl⟩ := bad
    exact no_return (wider h) h
  · obtain ⟨_,h,_,g,rfl⟩ := bad
    exact no_return (wider h) g
  · obtain ⟨_,h,_,g,_,f,rfl⟩ := bad
    exact no_return (two h g) f

lemma second_bound (x : Vertex t) :
    (outN (graph t) x).card + (ResidualFlow.secondOutN (graph t) x).card ≤
      (outN (band 2) x).card := by
  have dis : Disjoint (outN (graph t) x) (ResidualFlow.secondOutN (graph t) x) :=
    disjoint_left.mpr fun _ h k => (ResidualFlow.mem_secondOutN.mp k).2.1 (mem_outN.mp h)
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact mem_outN.mpr (wider (mem_outN.mp h))
  obtain ⟨_,_,y,xy,yz⟩ := ResidualFlow.mem_secondOutN.mp h
  exact mem_outN.mpr (two xy yz)

private lemma midway {n a b d : ℕ} (ha : a < n) (hb : b < n) (hd : 3 * d < n)
    (greater : d < dist n a b) (small : dist n a b ≤ 2 * d) :
    ∃ c : Fin n, (0 < dist n a c.val ∧ dist n a c.val ≤ d) ∧
      (0 < dist n c.val b ∧ dist n c.val b ≤ d) := by
  refine ⟨⟨if a + d < n then a + d else a + d - n, by split <;> omega⟩,?_⟩
  dsimp [dist] at *
  split_ifs at * <;> omega

private lemma fill {x z : Vertex t} (two_steps : band 2 x z) (miss : ¬ graph t x z) :
    ∃ y, graph t x y ∧ graph t y z := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := z
  by_cases ij : i = j
  · subst j
    simp only [graph, band, ite_true, one_mul] at two_steps miss
    obtain ⟨c,ac,cb⟩ := midway a.isLt b.isLt (widths (tag i)) (by omega) two_steps.2
    exact ⟨⟨i,c⟩,by simpa [graph,band] using ac,by simpa [graph,band] using cb⟩
  simp only [graph,band,ite_eq_right ij,one_mul] at two_steps miss
  obtain ⟨k,ik,kj⟩ := midway i.isLt j.isLt (d := 4 * t + 1) (by omega)
    (by omega) two_steps.2
  have ne : i ≠ k := by intro eq; subst k; simp [dist] at ik
  have ne' : k ≠ j := by intro eq; subst k; simp [dist] at kj
  let c : Fin (width (tag k)) := ⟨0,lt_of_le_of_lt (Nat.zero_le _) (widths _)⟩
  exact ⟨⟨k,c⟩,by simpa [graph,band,ne] using ik,by simpa [graph,band,ne'] using kj⟩

lemma second_exact (x : Vertex t) :
    (outN (graph t) x).card + (ResidualFlow.secondOutN (graph t) x).card =
      (outN (band 2) x).card := by
  refine le_antisymm (second_bound x) ?_
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  have near := mem_outN.mp hz
  by_cases xz : graph t x z
  · exact mem_union_left _ (mem_outN.mpr xz)
  have ne : z ≠ x := by intro eq; subst z; simp [band,dist] at near
  exact mem_union_right _ (ResidualFlow.mem_secondOutN.mpr ⟨ne,xz,fill near xz⟩)

end
end LeanCH.DirectCapstone.PeriodFour
