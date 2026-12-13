import checkpoints.direct_capstone.DirectCH.RectangleGame

/-! # Passing a cover of profitable rectangles to a smaller return-free graph -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Rectify
open Finset UnitLoads
noncomputable section

variable {I V : Type} {S T : I → Finset V} {D : V → V → Prop} {q : ℕ}

/-- Consecutive rectangles share a vertex in the indicated roles. -/
def nextBox (S T : I → Finset V) (i j : I) := ∃ v ∈ T i, v ∈ S j

/-- A positive walk has one endpoint that works for every source
of the first rectangle. -/
theorem follow (edge : ∀ i, ∀ a ∈ S i, ∀ b ∈ T i, D a b)
    {i j : I} {k : ℕ} (path : hasWalk (nextBox S T) (k + 1) i j) :
    ∃ v ∈ S j, ∀ u ∈ S i, hasWalk D (k + 1) u v := by
  induction k generalizing i with
  | zero =>
    obtain ⟨l, ⟨v, hv, h⟩, eq⟩ := path
    exact ⟨v, (show l = j from eq) ▸ h, fun u hu => ⟨v, edge i u hu v hv, rfl⟩⟩
  | succ k ih =>
    obtain ⟨l, ⟨v, hv, h⟩, rest⟩ := path
    obtain ⟨b, hb, go⟩ := ih rest
    exact ⟨b, hb, fun u hu => ⟨v, edge i u hu v hv, go v h⟩⟩

theorem next_free (hf : IsQFree D q) (edge : ∀ i, ∀ a ∈ S i, ∀ b ∈ T i, D a b) :
    IsQFree (nextBox S T) q := by
  intro k lo hi i path
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨v, hv, go⟩ := follow edge path
    exact hf _ lo hi v (go v hv)

variable [Fintype I] [Fintype V] [DecidableEq V]

/-- A price on the reversed graph of the rectangles pays each
vertex as a rectangle there. Summing against the original vertex
weights contradicts simultaneous strict gains. -/
theorem transpose_cover [DecidableEq I] (hit : ∀ v, ∃ i, v ∈ S i)
    (x : V → ℝ) (nn : ∀ v, 0 ≤ x v)
    (win : ∀ i, (∑ v, x v) < (∑ v ∈ S i, x v) + (q : ℝ) * ∑ v ∈ T i, x v) :
    ¬Pack (revAdj (nextBox S T)) q := by
  intro P
  let A (v : V) := univ.filter fun i => v ∈ S i
  let B (v : V) := univ.filter fun i => v ∈ T i
  have ne (v) : (A v).Nonempty := by
    obtain ⟨i, h⟩ := hit v
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  apply P.blocks A B ne (fun v i hi j hj =>
    ⟨v, (mem_filter.mp hj).2, (mem_filter.mp hi).2⟩) x nn
  intro i
  have good : 0 < ∑ v, gain q (S i) (T i) v * x v := by
    rw [total_gain, sub_pos]; exact win i
  simpa only [gain, A, B, mem_filter, mem_univ, true_and, mul_comm (x _)] using good

omit [Fintype V] in
/-- Any violation on uncovered vertices can be discarded. The source
sets remain nonempty and the original coefficients still work. -/
theorem restrict_cover (U : Finset V) (incl : ∀ i, S i ⊆ U)
    (ne : ∀ i, (S i).Nonempty) (edge : ∀ i, ∀ a ∈ S i, ∀ b ∈ T i, D a b)
    (p : I → ℝ) (pn : ∀ i, 0 < p i)
    (bad : ∀ v, 0 < ∑ i, p i * gain q (S i) (T i) v) :
    ¬Pack (fun i j : U => D i j) q := by
  intro P
  let A (i) := univ.filter fun v : U => v.val ∈ S i
  let B (i) := univ.filter fun v : U => v.val ∈ T i
  have h (i) : (A i).Nonempty := by
    obtain ⟨v, hv⟩ := ne i
    exact ⟨⟨v, incl i hv⟩, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  apply P.blocks A B h (fun i a ha b hb =>
    edge i a (mem_filter.mp ha).2 b (mem_filter.mp hb).2) p (fun i => (pn i).le)
  intro v
  simpa only [gain, A, B, mem_filter, mem_univ, true_and] using bad v

def Below (q n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W], Fintype.card W < n →
    ∀ G : W → W → Prop, IsQFree G q → Pack G q

omit [Fintype I] in
/-- In the absence of smaller failures, every strictly profitable
cover must consist of singletons. A source containing two vertices
would save one row in the cover. -/
theorem singles (low : Below q (Fintype.card V))
    (hf : IsQFree D q) (edge : ∀ i, ∀ a ∈ S i, ∀ b ∈ T i, D a b)
    (hit : ∀ v, ∃ i, v ∈ S i) (x : V → ℝ) (nn : ∀ v, 0 ≤ x v)
    (win : ∀ i, (∑ v, x v) < (∑ v ∈ S i, x v) + (q : ℝ) * ∑ v ∈ T i, x v)
    (i : I) (a : V) (ha : a ∈ S i) : S i = {a} := by
  classical
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨ha, fun b hb => ?_⟩
  by_contra neq
  choose f good using hit
  let g (v : V) := if v ∈ S i then i else f v
  have own (v : V) : v ∈ S (g v) := by
    unfold g
    split
    · assumption
    exact good v
  let L := univ.image g
  have hL (v) : g v ∈ L := mem_image_of_mem g (mem_univ v)
  let _ : Nonempty L := ⟨⟨g a, hL a⟩⟩
  have lt : Fintype.card L < Fintype.card V := by
    rw [Fintype.card_coe]
    change (univ.image g).card < (univ : Finset V).card
    refine card_image_le.lt_of_ne (fun eq => ?_)
    have inj := card_image_iff.mp eq
    exact neq (inj (mem_univ b) (mem_univ a) (by simp [g, hb, ha]))
  let A (k : L) := S k.val
  let B (k : L) := T k.val
  have free : IsQFree (nextBox A B) q := next_free hf (fun k => edge k.val)
  exact transpose_cover (S := A) (T := B) (fun v => ⟨⟨g v, hL v⟩, own v⟩) x nn
    (fun k => win k.val) (low L lt _ (isQFree_revAdj free))

end
end LeanCH.DirectCapstone.Rectify
