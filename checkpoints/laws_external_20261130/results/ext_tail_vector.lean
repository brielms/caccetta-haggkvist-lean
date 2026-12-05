import checkpoints.r10_20261128.claude_LawS10m
import checkpoints.laws_external_20261130.results.ext_tail_completion

namespace LeanCH.BR.ExtTailVector
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction ClaudeLawS6

/-- Among the tested smaller degrees and all retained sizes, take the tightest
upper bound produced by deficiency completion. The fallback is the layer width. -/
def closureCap (q r earlier prev width : ℕ) (degrees : Finset ℕ) : ℕ :=
  let pairs := ((Icc 1 width) ×ˢ degrees).filter fun p =>
    let t := r+p.1-width
    1 ≤ t ∧ earlier + prev*(1+(p.2-t)) + p.1*p.2 ≤ q*p.2
  (insert width (pairs.image fun p => p.1-1)).min' (insert_nonempty _ _)

/-- Retain any prescribed number of vertices that can walk to a back exit.
Choosing the exit side of the walk first keeps a head for each retained row. -/
private theorem select_exits {D : CH.Digraph} {T P : Finset ℕ}
    (exit : ∀ v ∈ T, ∃ c n, Walk D T v c n ∧ ∃ x ∈ P, D c x = true)
    (h : ℕ) (limit : h ≤ T.card) :
    ∃ S ⊆ T, S.card=h ∧ ∀ v ∈ S, ∃ x ∈ P ∪ S, D v x = true := by
  classical
  induction h with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ h ih =>
    obtain ⟨S,st,sc,live⟩ := ih (by omega)
    have more : (T \ S).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset st,sc]
      omega
    obtain ⟨v,hv⟩ := more
    obtain ⟨c,n,w,x,xp,cx⟩ := exit v (mem_sdiff.mp hv).1
    have cross : ∃ y ∈ T \ S, ∃ z ∈ P ∪ S, D y z = true := by
      by_contra! ban
      have stay : ∀ {a b l}, Walk D T a b l → a ∈ T \ S → b ∈ T \ S := by
        intro a b l walk
        induction walk with
        | refl => exact id
        | step bt edge _ ih =>
          intro am
          exact ih (mem_sdiff.mpr ⟨bt,fun bs => ban _ am _ (mem_union_right _ bs) edge⟩)
      exact ban _ (stay w hv) x (mem_union_left _ xp) cx
    obtain ⟨y,hy,z,hz,yz⟩ := cross
    have grow : P ∪ S ⊆ P ∪ insert y S :=
      union_subset subset_union_left ((subset_insert _ _).trans subset_union_right)
    refine ⟨insert y S,insert_subset (mem_sdiff.mp hy).1 st,by simp [(mem_sdiff.mp hy).2,sc],?_⟩
    intro v vm
    rcases mem_insert.mp vm with rfl | vs
    · exact ⟨z,grow hz,yz⟩
    obtain ⟨w,hw,vw⟩ := live v vs
    exact ⟨w,grow hw,vw⟩

/-- The tail closure used by the coordinator's coupled far-set bounds. Its
cardinality at each BFS layer is bounded directly by the profile and the
chosen set of smaller-degree CH theorems. -/
theorem bfs_closure_cap {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ} {degrees : Finset ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k + 3 ≤ q)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (valid : ∀ d ∈ degrees, 1 ≤ d ∧ d < r ∧ CHdegAt q d) :
    (Tl D V (bfs D V u) (k+2)).card ≤ closureCap q r (puncture D V u k).card
      (bfs D V u (k+1)).card (bfs D V u (k+2)).card degrees := by
  classical
  let L := bfs D V u
  let T := Tl D V L (k+2)
  let P := puncture D V u (k+1)
  have ts : T ⊆ L (k+2) := Tl_sub
  have exit : ∀ v ∈ T, ∃ c n, Walk D T v c n ∧ ∃ x ∈ P, D c x = true := by
    intro v hv
    obtain ⟨_,c,cl,n,w,back⟩ := mem_Tl.mp hv
    obtain ⟨x,hx,bad⟩ := not_subset.mp back
    have cp : c ∈ puncture D V u (k+2) := by
      rw [puncture_succ]; exact mem_union_right _ cl
    have place := puncture_step free hu kq cp hx
    rw [puncture_succ (k := k+2),puncture_succ (k := k+1)] at place
    have before := (mem_union.mp place).resolve_right (fun xf => bad (mem_union_right _ xf))
    have xp : x ∈ P := (mem_union.mp before).resolve_right (fun xc => bad (mem_union_left _ xc))
    exact ⟨c,n,walk_Tl w cl back,x,xp,(mem_outN.mp hx).2⟩
  unfold closureCap
  apply le_min'
  intro bound mem
  rcases mem_insert.mp mem with eq | other
  · rw [eq]; exact card_le_card ts
  obtain ⟨⟨h,d⟩,member,rfl⟩ := mem_image.mp other
  obtain ⟨pair,ht,bill⟩ := mem_filter.mp member
  obtain ⟨hw,dd⟩ := mem_product.mp pair
  obtain ⟨h1,_⟩ := mem_Icc.mp hw
  obtain ⟨d1,dr,ch⟩ := valid d dd
  change T.card ≤ h-1
  by_contra! tooMany
  obtain ⟨S,st,sc,heads⟩ := select_exits exit h (by omega)
  have lower := ExtTailCompletion.bfs_tail_quota (S := S) (t := r+h-(L (k+2)).card)
    free hu (by omega : k+2 ≤ q) d1 dr.le deg ch ht (by
      change r+h-(L (k+2)).card+(L (k+2)).card ≤ r+S.card
      change 1 ≤ r+h-(L (k+2)).card at ht
      omega) (card_pos.mp (by omega : 0<S.card)) (st.trans ts) heads
  rw [sc] at lower
  exact (Nat.not_lt_of_ge bill) lower

/-- All smaller CH degrees available from the capstone window (including degree one). -/
def certifiedDegrees (q r : ℕ) : Finset ℕ :=
  (Icc 1 (r-1)).filter fun d => d = 1 ∨ 2*d-5 ≤ q

/-- Unconditional profile function for a raw BFS layer. -/
theorem certified_closure_cap {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k + 3 ≤ q) (rq : r ≤ q)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    (Tl D V (bfs D V u) (k+2)).card ≤ closureCap q r (puncture D V u k).card
      (bfs D V u (k+1)).card (bfs D V u (k+2)).card (certifiedDegrees q r) := by
  apply bfs_closure_cap free hu kq deg
  intro d hd
  obtain ⟨m,win⟩ := mem_filter.mp hd
  obtain ⟨lo,hi⟩ := mem_Icc.mp m
  refine ⟨lo,by omega,?_⟩
  rcases win with rfl | win
  · exact base_one
  by_cases one : d=1
  · simpa [one] using (base_one (q := q))
  exact ExtCapstoneDegree.capstone_degree (by omega) (by omega) win

#print axioms bfs_closure_cap
#print axioms certified_closure_cap
end LeanCH.BR.ExtTailVector
