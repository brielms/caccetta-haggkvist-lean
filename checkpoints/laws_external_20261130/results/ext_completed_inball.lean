import checkpoints.laws_external_20261130.results.ext_floor_depth
import LeanCH.BR.BRDeficiencyEmbedding

namespace LeanCH.BR.ExtCompletedInball
open Finset BRq2 BRq3 ExtTightDipAndWindow

/-- A ball in the old induced graph maps into the corresponding ball in the
completion. Only walks whose vertices survived the original deletion lift. -/
private theorem lift_walk {D F : CH.Digraph} {W U : Finset ℕ} {e : ℕ → ℕ}
    (mem : ∀ x ∈ W, e x ∈ U) (arc : ∀ x y, F (e x) (e y) = D x y)
    {x y n : ℕ} (w : Walk D W x y n) : Walk F U (e x) (e y) n := by
  induction w with
  | refl => exact .refl _
  | step vy xy _ ih => exact .step (mem _ vy) ((arc _ _).trans xy) ih

/-- The in-ball includes z. Its size plus the completed out-ball floor, with
the common center counted once, is bounded by the exact completion order. -/
theorem completed_inball_cut {D : CH.Digraph} {W : Finset ℕ} {z q d a b : ℕ}
    (free : QFree D W q) (pos : ∀ x ∈ W, 1 ≤ (outN D W x).card) (zw : z ∈ W)
    (d2 : 2 ≤ d) (dq : d ≤ q) (window : 2 * d - 5 ≤ q)
    (sum : a + b ≤ q) (radius : a ≤ q - d + 2) :
    (inBall D W z b).card + d*a ≤ W.card + ∑ x ∈ W, (d-(outN D W x).card) := by
  classical
  obtain ⟨F,U,e,hf,reg,sz,inj,mem,arc⟩ :=
    BRsGen.exists_deficiency_completion_embedding (d := d) free pos
  have incoming : (inBall D W z b).image e ⊆ inBall F U (e z) b := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨xw,reach⟩ := mem_filter.mp hx
    obtain ⟨_,n,nd,w⟩ := mem_ball.mp (of_decide_eq_true reach)
    have good : e z ∈ ball F U (e x) b := mem_ball.mpr ⟨mem _ zw,n,nd,lift_walk mem arc w⟩
    exact mem_filter.mpr ⟨mem _ xw,by simp [good]⟩
  have old := card_le_card incoming
  rw [card_image_of_injective _ inj] at old
  have depth : a ≤ ExtFloorDepth.depth q d d := by
    apply le_min (by omega)
    have same : q-d ≤ d*(q-d)/d :=
      (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr (Nat.mul_comm _ _).le
    omega
  have square : 2*d-1 ≤ d*d := (Nat.sub_le _ _).trans (Nat.mul_le_mul_right d d2)
  have growth := ExtFloorDepth.floor_to_depth (u := e z) hf (mem _ zw) reg d2 le_rfl dq window square depth
  have balls := single_vertex_two_balls (i := a) (j := b) hf sum (mem _ zw)
  rw [ball_card_bfs (mem _ zw),sz] at balls
  omega

#print axioms completed_inball_cut
end LeanCH.BR.ExtCompletedInball
