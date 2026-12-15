import checkpoints.direct_capstone.DirectCH.FocusTail
import checkpoints.direct_capstone.DirectCH.FocusScalar

/-! # Expansion of every set with the mass of one outgoing row -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Focus
open Finset Separation Adaptive
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {S C G : Finset V} {i j k : V} {u f b θ : ℝ}


/-- Only the mass of the set and the containment of its external exits
are used. It need not be a neighborhood of a vertex. -/
structure Pool (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (S C : Finset V) : Prop where
  one : mass w S = 1
  dis : Disjoint S C
  ext : ∀ j ∈ S, outN D j \ S ⊆ C

private lemma order_lo [Nonempty V] (F : Uniform D w) :
    3 - (∑ i, w i) ≤ 83 / 1000 := by
  obtain ⟨j,_,le⟩ := Cost.child_row F.free F.nn beta_pos.le beta_lt beta_cubic
    univ univ_nonempty
  rw [inter_univ] at le
  have reg := F.reg j
  unfold mass at reg
  unfold beta at le
  linarith only [le,reg,F.nn j]

private lemma interior (P : Pool D w S C) (F : Uniform D w)
    (hj : j ∈ S) :
    1 - mass w C + mass w (C \ outN D j) ≤ mass w (outN D j ∩ S) := by
  have sub : outN D j \ S ⊆ C ∩ outN D j :=
    fun _ h => mem_inter.mpr ⟨P.ext j hj h,(mem_sdiff.mp h).1⟩
  have le := sum_le_sum_of_subset_of_nonneg sub (f := w) (fun i _ _ => F.nn i)
  have reg := F.reg j
  unfold mass at reg ⊢
  linarith only [le,reg,sum_inter_add_sum_sdiff (outN D j) S w,
    sum_inter_add_sum_sdiff C (outN D j) w]

private lemma floor_out (P : Pool D w S C) (F : Uniform D w) :
    c ≤ mass w C := by
  have ne : S.Nonempty := by
    by_contra h
    have := P.one
    simp [mass,not_nonempty_iff_eq_empty.mp h] at this
  obtain ⟨j,hj,hi⟩ := Cost.child_row F.free F.nn beta_pos.le beta_lt beta_cubic S ne
  have nn : 0 ≤ mass w (C \ outN D j) := sum_nonneg fun k _ => F.nn k
  change mass w (outN D j ∩ S) ≤ beta * (mass w S - w j) at hi
  rw [P.one] at hi
  unfold c
  linarith only [interior P F hj,nn,hi,mul_nonneg beta_pos.le (F.nn j)]

private lemma miss_cost (P : Pool D w S C) (F : Uniform D w)
    {v : ℝ} (out : mass w C ≤ 1 - base v) :
    (∑ k ∈ C, w k * missed D w S k) ≤ loss v := by
  let z (j : V) := mass w (C \ outN D j)
  have zn (j : V) : 0 ≤ z j := sum_nonneg fun k _ => F.nn _
  have bound := subset_surplus F.free S (fun j _ => F.positive j)
    (fun j _ => zn j) (f := base v) (fun j hj => by
      change base v + z j ≤ mass w (outN D j ∩ S)
      unfold z
      linarith only [out,interior P F hj])
  have s : (∑ i ∈ S, w i) = 1 := P.one
  rw [s] at bound
  unfold missed mass
  rw [Trap.reverse_missing]
  apply le_trans _ (bound.trans _)
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg (F.nn j) (by norm_num))) (F.nn j)
  have h := (floor_out P F).trans out
  unfold factor loss
  unfold c beta at h ⊢
  linarith only [h]

/-- Remove just the exterior vertices missing more than f units
of incoming mass from S. -/
theorem pool_zone (P : Pool D w S C) (F : Uniform D w)
    {v : ℝ} (out : mass w C ≤ 1 - base v) :
    ∃ G, Zone D w S C G (base v) ∧
      (∑ k ∈ G, w k * missed D w S k) + base v * mass w (C \ G) ≤ loss v := by
  let H := fun k => missed D w S k
  let Z := C.filter fun k => H k ≤ base v
  have floor (j) (hj : j ∈ S) : base v ≤ mass w (outN D j ∩ S) := by
    have nn : 0 ≤ mass w (C \ outN D j) := sum_nonneg fun k _ => F.nn _
    linarith only [nn,out,interior P F hj]
  refine ⟨Z,⟨P.dis,P.ext,floor,filter_subset _ _,?_⟩,?_⟩
  · intro k hk j hj edge
    have sub : insert j (outN D j ∩ S) ⊆ S \ inN D k := by
      intro l hl
      rcases mem_insert.mp hl with eq | a
      · subst l
        exact mem_sdiff.mpr ⟨hj,fun r =>
          isQFree_asym (by decide) F.free edge (mem_inN.mp r)⟩
      exact mem_sdiff.mpr ⟨(mem_inter.mp a).2,fun r =>
        isQFree_no_tri le_rfl F.free edge (mem_outN.mp (mem_inter.mp a).1) (mem_inN.mp r)⟩
    have le := sum_le_sum_of_subset_of_nonneg sub (f := w) (fun l _ _ => F.nn l)
    rw [sum_insert (fun a => isQFree_irrefl (by decide) F.free j
      (mem_outN.mp (mem_inter.mp a).1))] at le
    have b := (mem_filter.mp hk).2
    have low := floor j hj
    unfold H missed mass at b
    unfold mass at low
    linarith only [b,le,low,F.positive j]
  have m := miss_cost P F out
  have eq := sum_sdiff (f := fun k => w k * H k) (show Z ⊆ C from filter_subset _ _)
  have le : base v * mass w (C \ Z) ≤ ∑ k ∈ C \ Z, w k * H k := by
    unfold mass
    rw [mul_comm, sum_mul]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (le_of_not_ge ?_) (F.nn k)
    exact fun a => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,a⟩)
  unfold H at eq le
  linarith only [eq,le,m]

/-- A common bound for all sets, linear in the order after clearing
the unit-row normalization. -/
theorem Pool.expansion [Nonempty V] (P : Pool D w S C) (F : Uniform D w)
    (order : (∑ i, w i) ≤ 3) :
    1 - base (3 - ∑ i, w i) < mass w C := by
  by_contra! small
  let v := 3 - ∑ i, w i
  have lo : 0 ≤ v := sub_nonneg.mpr order
  have hi : v ≤ 83/1000 := order_lo F
  obtain ⟨fp,lc,cg,bt⟩ := constants lo hi
  obtain ⟨G,B,paid⟩ := pool_zone P F small
  let x := mass w (C \ G)
  let g := mass w G
  let M := ∑ k ∈ G, w k * missed D w S k
  have mn : 0 ≤ M := sum_nonneg fun k _ => mul_nonneg (F.nn k) (sum_nonneg fun l _ => F.nn l)
  have xn : 0 ≤ x := sum_nonneg fun k _ => F.nn _
  change M + base v * x ≤ loss v at paid
  have xc : x ≤ cut v := le_of_mul_le_mul_left (by linarith only [paid,mn,lc]) fp
  have eq : x + g = mass w C := sum_sdiff B.sub
  have ge : c - x ≤ g := by linarith only [eq,floor_out P F]
  have gp : 0 < g := by linarith only [xc,cg,ge]
  let r := base v - c * x
  have rp : 0 ≤ r := bt.le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left xc c_pos.le) _)
  have bound := B.total F gp rp le_rfl
  rw [P.one] at bound
  have total : (∑ i, w i) = 3-v := by unfold v; ring
  have value : (1+c)*1 + c*(1 - ∑ i, w i) = bias v := by
    rw [total]; unfold bias c; ring
  rw [value,total] at bound
  change 2*r * (13 / 25 * g * (bias v + c^2*g) - (1+c) * M) ≤
    error (3-v) * (13 / 25 * g) at bound
  have comp := mul_le_mul_of_nonneg_left
    (show M ≤ loss v - base v * x by linarith only [paid])
    (mul_nonneg rp (show 0 ≤ 1+c by linarith only [c_pos]))
  have pos := diff_pos lo hi xn xc ge
  unfold diff at pos
  unfold r at bound comp
  linarith only [bound,comp,pos]

end
end LeanCH.DirectCapstone.PathPrune.Focus
