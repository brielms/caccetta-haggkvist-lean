import checkpoints.r10_20261128.claude_LawS2
import checkpoints.laws_external_20261130.results.ext_layer_tail_bounds

namespace LeanCH.BR.ExtPaddedSuffix
open Finset BRq2 BRq3

private theorem walk_map {D F : CH.Digraph} {V W : Finset ℕ} {f : ℕ → ℕ}
    (mem : ∀ x ∈ V, f x ∈ W) (edge : ∀ x y, D x y = true → F (f x) (f y) = true)
    {v z n : ℕ} (w : Walk D V v z n) : Walk F W (f v) (f z) n := by
  induction w with
  | refl => exact .refl _
  | step hy arc _ ih => exact .step (mem _ hy) (edge _ _ arc) ih

/-- Restart the diagonal flat-prefix law with a deficient first shell.
Duplicate a vertex of the first shell until it has width r. Projection
preserves every walk, so duplication preserves q-freeness. Later flat
shells may have tails. The step assumption concerns the restarted layers. -/
theorem narrow_first_clean {D : CH.Digraph} {V : Finset ℕ} {P : ℕ → Finset ℕ}
    {g q r k : ℕ} (free : QFree D V q) (sub : ∀ i, P i ⊆ V) (r3 : 3 ≤ r)
    (rq : r ≤ q) (k2 : 2 ≤ k) (kr : k + 1 ≤ r) (first : (P 1).Nonempty)
    (size1 : (P 1).card ≤ r) (seed : ∀ v ∈ P 1, D g v = true)
    (depth : ∀ i, i ≤ k → ∀ v ∈ P i, Walk D V g v i)
    (flat : ∀ i, 2 ≤ i → i < k → (P i).card = r) (top : (P k).card ≤ r)
    (disj : Disjoint (P (k - 1)) (P k))
    (deg : ∀ i, 1 ≤ i → i < k → ∀ v ∈ P i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ P i, ∀ x ∈ outN D V v,
      ∃ j, j ≤ i + 1 ∧ x ∈ P j)
    (pred : ∀ v ∈ P k, ∃ y ∈ P (k - 1), D y v = true) :
    ∃ v ∈ P k, outN D V v ⊆ P (k+1) := by
  classical
  obtain ⟨s,sm⟩ := first
  let n := r-(P 1).card
  let e := fun x : ℕ => x+n
  let f := fun x : ℕ => if x < n then s else x-n
  have fe (x : ℕ) : f (e x)=x := by dsimp [f,e]; split <;> omega
  have inj : Function.Injective e := fun x y h => by dsimp [e] at h; omega
  let lift := fun (A : Finset ℕ) => A.image e
  let R := fun i => if i=1 then lift (P i) ∪ range n else lift (P i)
  let W := lift V ∪ range n
  let F : CH.Digraph := fun x y => D (f x) (f y)
  have extV {x} (xv : x ∈ V) : e x ∈ W := mem_union_left _ (mem_image_of_mem _ xv)
  have projV {x} (xw : x ∈ W) : f x ∈ V := by
    rcases mem_union.mp xw with old | new
    · obtain ⟨y,yv,rfl⟩ := mem_image.mp old
      simpa only [fe] using yv
    · simpa [f,mem_range.mp new] using sub 1 sm
  have extR {i x} (hx : x ∈ P i) : e x ∈ R i := by
    dsimp [R]; split
    · exact mem_union_left _ (mem_image_of_mem _ hx)
    · exact mem_image_of_mem _ hx
  have projR {i x} (hx : x ∈ R i) : f x ∈ P i := by
    dsimp [R] at hx
    split at hx
    · rename_i eq
      rcases mem_union.mp hx with old | new
      · obtain ⟨y,yL,rfl⟩ := mem_image.mp old; simpa only [fe] using yL
      · simpa [f,mem_range.mp new,eq] using sm
    · obtain ⟨y,yL,rfl⟩ := mem_image.mp hx; simpa only [fe] using yL
  have separate (A : Finset ℕ) : Disjoint (lift A) (range n) := by
    apply disjoint_left.mpr
    intro x hx hn
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hn
    dsimp [e] at this
    omega
  have eedge (x y : ℕ) (arc : D x y=true) : F (e x) (e y)=true := by simpa [F,fe] using arc
  obtain ⟨z,zk,clean⟩ := ClaudeLawS2.cv_diag_full R (D := F) (V := W) (u := e g)
    (q := q) (r := r) (by
      intro x len a b w
      exact free (f x) len a b (walk_map (fun _ h => projV h) (fun _ _ h => h) w))
    (by
      intro i x xr
      dsimp [R] at xr
      split at xr
      · rcases mem_union.mp xr with old | new
        · obtain ⟨y,yl,rfl⟩ := mem_image.mp old; exact extV (sub i yl)
        · exact mem_union_right _ new
      · obtain ⟨y,yl,rfl⟩ := mem_image.mp xr; exact extV (sub i yl))
    r3 rq k2 kr (by
      intro i ik x xr
      have old {y} (yl : y ∈ P i) : Walk F W (e g) (e y) i :=
        walk_map (fun _ h => extV h) eedge (depth i ik y yl)
      dsimp [R] at xr
      split at xr
      · rename_i eq
        rcases mem_union.mp xr with h | h
        · obtain ⟨y,yl,rfl⟩ := mem_image.mp h; exact old yl
        · subst i
          exact .step (mem_union_right _ h) (by simpa [F,fe,f,mem_range.mp h] using seed s sm) (.refl _)
      · obtain ⟨y,yl,rfl⟩ := mem_image.mp xr; exact old yl)
    (by
      intro i i1 ik
      dsimp [R]; split
      · rename_i eq; subst i
        rw [card_union_of_disjoint (separate _),card_range,show (lift (P 1)).card=(P 1).card from card_image_of_injective _ inj]
        dsimp [n]; omega
      · exact (card_image_of_injective _ inj).trans (flat i (by omega) ik))
    (by simpa [R,show k ≠ 1 by omega,lift,card_image_of_injective _ inj] using top)
    (by
      apply disjoint_left.mpr
      intro x xa xb
      exact disjoint_left.mp disj (projR xa) (projR xb))
    (by
      intro i i1 ik x xr
      have inc : lift (outN D V (f x)) ⊆ outN F W x := by
        intro y hy
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
        exact mem_outN.mpr ⟨extV (mem_outN.mp ha).1,by simpa [F,fe] using (mem_outN.mp ha).2⟩
      have c := card_le_card inc
      change ((outN D V (f x)).image e).card ≤ _ at c
      rw [card_image_of_injective _ inj] at c
      exact (deg i i1 ik _ (projR xr)).trans c)
    (by
      intro i i1 ik v vr x xo
      obtain ⟨xw,arc⟩ := mem_outN.mp xo
      rcases mem_union.mp xw with old | new
      · obtain ⟨a,av,rfl⟩ := mem_image.mp old
        obtain ⟨j,hj,aj⟩ := step i i1 ik _ (projR vr) a
          (mem_outN.mpr ⟨av,by simpa [F,fe] using arc⟩)
        exact ⟨j,hj,extR aj⟩
      · exact ⟨1,by omega,by simp [R,new]⟩)
    (by
      intro x xr
      have old : x ∈ lift (P k) := by simpa [R,show k ≠ 1 by omega] using xr
      obtain ⟨a,ak,rfl⟩ := mem_image.mp old
      obtain ⟨p,pm,pa⟩ := pred a ak
      exact ⟨e p,extR pm,eedge _ _ pa⟩)
  refine ⟨f z,projR zk,?_⟩
  intro x hx
  have lifted : e x ∈ outN F W z := mem_outN.mpr
    ⟨extV (mem_outN.mp hx).1,by simpa [F,fe] using (mem_outN.mp hx).2⟩
  simpa only [fe] using projR (clean lifted)

#print axioms narrow_first_clean
end LeanCH.BR.ExtPaddedSuffix
