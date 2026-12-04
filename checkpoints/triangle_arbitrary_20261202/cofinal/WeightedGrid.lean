import checkpoints.compromise_generic_20261201.cg_InductiveRungs
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace LeanCH.BR.WeightedGrid
open Finset BRq2 BRq3 CofinalDegrees

private def encode (p : Σ _ : ℕ, ℕ) := Nat.pair p.1 p.2

private theorem injective_encode : Function.Injective encode := by
  rintro ⟨v,i⟩ ⟨u,j⟩ eq
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp eq
  rfl

/-- Encode one fibre of size w(i) for every label in S. Zero sizes are allowed. -/
def copies (w : ℕ → ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S.sigma (fun i => range (w i))).image encode

theorem copies_mem {w : ℕ → ℕ} {S : Finset ℕ} {v i : ℕ} :
    Nat.pair v i∈copies w S ↔ v∈S ∧ i<w v := by
  constructor
  · intro h
    obtain ⟨⟨u,j⟩,mem,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp e
    exact ⟨(mem_sigma.mp mem).1,mem_range.mp (mem_sigma.mp mem).2⟩
  · rintro ⟨hv,hi⟩
    exact mem_image.mpr ⟨⟨v,i⟩,mem_sigma.mpr ⟨hv,mem_range.mpr hi⟩,rfl⟩

theorem copies_card (w : ℕ → ℕ) (S : Finset ℕ) : (copies w S).card=∑i∈S,w i := by
  rw [copies,card_image_of_injective _ injective_encode,card_sigma]
  simp

private def block (x : ℕ) := (Nat.unpair x).1
private def phase (x : ℕ) := (Nat.unpair x).2

private theorem decode {w : ℕ → ℕ} {S : Finset ℕ} {x : ℕ} (hx : x∈copies w S) :
    block x∈S ∧ phase x<w (block x) := by
  obtain ⟨⟨v,i⟩,mem,rfl⟩ := mem_image.mp hx
  simpa [block,phase,encode] using
    And.intro (mem_sigma.mp mem).1 (mem_range.mp (mem_sigma.mp mem).2)

private def steps (m s i : ℕ) := (Icc 1 s).image (fun j => (i+j)%m)

private theorem steps_card {m s : ℕ} (small : s<m) (i : ℕ) : (steps m s i).card=s := by
  rw [steps,card_image_iff.mpr]
  · simp
  · intro a ha b hb eq
    have h : Nat.ModEq m (i+a) (i+b) := eq
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((mem_Icc.mp ha).2.trans_lt small),
      Nat.mod_eq_of_lt ((mem_Icc.mp hb).2.trans_lt small)] using h.add_left_cancel' i

/-- Replace vertex i by a circulant of order w(i) and step bound (w(i)−1)/q. -/
def graph (D : CH.Digraph) (w : ℕ → ℕ) (q : ℕ) : CH.Digraph := fun x y =>
  if block x=block y then
    decide (phase y∈steps (w (block x)) ((w (block x)-1)/q) (phase x))
  else D (block x) (block y)

theorem free {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (safe : QFree D V q) (w : ℕ → ℕ) :
    QFree (graph D w q) (copies w V) q := by
  refine qfree_of_quotient_blocks block (fun _ hx => (decode hx).1) ?_ safe ?_
  · intro x y _ edge
    by_cases same : block x=block y
    · exact Or.inl same
    · exact Or.inr (by simpa only [graph,ite_eq_right same] using edge)
  · intro i
    by_cases pos : 0<w i
    · have width : q*((w i-1)/q)<w i :=
        (Nat.mul_div_le (w i-1) q |>.trans_lt (by omega : w i-1<w i))
      apply qfree_of_bounded_modular_steps width phase
      intro x hx y hy edge
      have sx := (mem_filter.mp hx).2
      have sy := (mem_filter.mp hy).2
      have inside : phase y∈steps (w i) ((w i-1)/q) (phase x) := by
        simpa only [graph,sx,sy,ite_true,decide_eq_true_eq] using edge
      obtain ⟨j,hj,eq⟩ := mem_image.mp inside
      have py : phase y<w i := sy ▸ (decode (mem_filter.mp hy).1).2
      refine ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,?_⟩
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt py] using eq
    · intro a l hp _ walk
      cases l with
      | zero => omega
      | succ l =>
        have ha := mem_filter.mp (walk.unsnoc).choose_spec.2.1
        have py := (decode ha.1).2
        rw [ha.2] at py
        omega

theorem degree {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (qp : 0<q) (safe : QFree D V q)
    (w : ℕ → ℕ) {x : ℕ} (hx : x∈copies w V) :
    (∑u∈outN D V (block x),w u)+(w (block x)-1)/q ≤
      (outN (graph D w q) (copies w V) x).card := by
  let i := block x
  let s := (w i-1)/q
  let H := outN D V i
  let T := steps (w i) s (phase x)
  let inside := T.image (Nat.pair i)
  have hi : i∈V := (decode hx).1
  have pos : 0<w i := Nat.zero_lt_of_lt (decode hx).2
  have small : s<w i := (Nat.div_le_self _ _).trans_lt (by omega)
  have width (b : ℕ) (hb : b∈T) : b<w i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact Nat.mod_lt _ pos
  have notIn : i∉H := fun h => loopfree safe qp hi (mem_outN.mp h).2
  have dis : Disjoint (copies w H) inside := by
    apply disjoint_left.mpr
    intro b hb hb'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb'
    exact notIn (copies_mem.mp hb).1
  have ic : inside.card=s := by
    rw [card_image_of_injective _ (fun _ _ h => (Nat.pair_eq_pair.mp h).2)]
    exact steps_card small _
  have sub : copies w H ∪ inside ⊆ outN (graph D w q) (copies w V) x := by
    intro b hb
    rcases mem_union.mp hb with ho | hin
    · obtain ⟨⟨v,j⟩,mem,rfl⟩ := mem_image.mp ho
      obtain ⟨hh,hj⟩ := mem_sigma.mp mem
      have ne : i≠v := fun eq => notIn (eq ▸ hh)
      refine mem_outN.mpr ⟨copies_mem.mpr ⟨outN_subset hh,mem_range.mp hj⟩,?_⟩
      have hb : block (encode ⟨v,j⟩)=v := by simp [block,encode]
      have neq : block x ≠ v := ne
      simp only [graph,hb,ite_eq_right neq]
      exact (mem_outN.mp hh).2
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hin
      refine mem_outN.mpr ⟨copies_mem.mpr ⟨hi,width j hj⟩,?_⟩
      simpa [graph,block,phase,i,T,s] using hj
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,copies_card,ic] at count
  exact count

/-- A verified rung bounds every positive integer weighting of total q*d,
including weightings on carriers of arbitrary order with zero-weight vertices. -/
theorem weighted_row_of_rung {D : CH.Digraph} {V : Finset ℕ} {q d : ℕ} (qp : 0<q)
    (dp : 0<d) (rung : Rung q d) (safe : QFree D V q)
    (w : ℕ → ℕ) (total : ∑v∈V,w v=q*d) :
    ∃v∈V, 0<w v ∧ w v+q*(∑u∈outN D V v,w u)≤q*d := by
  classical
  by_contra! strict
  let U := copies w V
  have size : U.card=q*d := (copies_card w V).trans total
  have live : U.Nonempty := card_pos.mp (size.symm ▸ Nat.mul_pos qp dp)
  apply MaximumExclusion.noHost_of_rung qp rung (graph D w q) U live size.le (free safe w)
  intro x hx
  apply le_trans _ (degree qp safe w hx)
  let i := block x
  let s := (w i-1)/q
  let h := ∑u∈outN D V i,w u
  have pos : 0<w i := Nat.zero_lt_of_lt (decode hx).2
  have large : q*d<w i+q*h := strict i (decode hx).1 pos
  have rem := Nat.mod_lt (w i-1) qp
  have split : (w i-1)%q+q*s=w i-1 := Nat.mod_add_div _ _
  change d≤h+s
  by_contra! low
  have upper := Nat.mul_le_mul_left q (Nat.succ_le_of_lt low)
  rw [Nat.mul_succ,Nat.mul_add] at upper
  omega

end LeanCH.BR.WeightedGrid

/-- info: 'LeanCH.BR.WeightedGrid.weighted_row_of_rung' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.WeightedGrid.weighted_row_of_rung
