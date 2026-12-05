import checkpoints.laws_external_20261130.results.ext_flat_top_tail
import LeanCH.BR.BRTwoBallEquality
import LeanCH.BR.BRNearBoundaryRows

namespace LeanCH.BR.ExtD3Dominance
open Finset BRq2 BRq3 ExtTightDipAndWindow ShapeClimbRoot

def ExactGrowth (D : CH.Digraph) (V : Finset ℕ) (q r : ℕ) : Prop :=
  ∀ v ∈ V, ∀ i ≤ q, (ball D V v i).card = 1+i*r

abbrev rev (D : CH.Digraph) : CH.Digraph := fun x y => D y x

def SinkRows (D : CH.Digraph) (V : Finset ℕ) : Prop :=
  ∀ v ∈ V, ∃ s ∈ outN D V v, ∀ x ∈ outN D V v, D s x ≠ true

def DominatingRows (D : CH.Digraph) (V : Finset ℕ) : Prop :=
  ∀ v ∈ V, ∃ s ∈ outN D V v, ∀ x ∈ outN D V v, x ≠ s → D s x=true

private theorem reverse_ball {D : CH.Digraph} {V : Finset ℕ} {v k : ℕ} (hv : v ∈ V) :
    ball (rev D) V v k = reverseBall D V v k := by
  ext x
  change x ∈ ball (rev D) V v k ↔ x ∈ V.filter (fun y => v ∈ ball D V y k)
  rw [mem_filter]
  constructor
  · intro hx
    obtain ⟨xv,n,nk,w⟩ := mem_ball.mp hx
    exact ⟨xv,mem_ball.mpr ⟨hv,n,nk,w.reverse_of_mem hv⟩⟩
  · rintro ⟨xv,hx⟩
    obtain ⟨_,n,nk,w⟩ := mem_ball.mp hx
    exact mem_ball.mpr ⟨xv,n,nk,w.reverse_of_mem xv⟩

theorem ExactGrowth.reverse {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (gr : ExactGrowth D V q r) (free : QFree D V q) (order : V.card = q * r+1) :
    ExactGrowth (rev D) V q r := by
  intro v hv i iq
  rw [reverse_ball hv]
  apply (two_balls_boundary_cards (i := q-i) (j := i) free (by omega)
    (fun w hw => (gr w hw (q-i) (by omega)).ge) (fun w hw => (gr w hw i iq).ge) _ v hv).2.2
  have eq := congrArg (fun j : ℕ => j*r) (show q-i+i=q by omega)
  rw [Nat.add_mul] at eq
  omega

theorem first {D : CH.Digraph} {V : Finset ℕ} {v q : ℕ}
    (free : QFree D V q) (q1 : 1 ≤ q) (hv : v ∈ V) :
    bfs D V v 1 = outN D V v := by
  ext x
  rw [bfs_pos (by decide),mem_layer]
  constructor
  · intro ⟨m,no⟩
    rcases (mem_ball_one hv).mp m with rfl | ok
    · exact (no (self_mem_ball hv)).elim
    exact ok
  · intro m
    refine ⟨(mem_ball_one hv).mpr (Or.inr m),?_⟩
    intro earlier
    obtain ⟨_,n,n0,road⟩ := mem_ball.mp earlier
    have e : n=0 := by omega
    subst n
    cases road
    exact free _ 1 (by decide) q1 (.step hv (mem_outN.mp m).2 (.refl _))

theorem width {D : CH.Digraph} {V : Finset ℕ} {q r v i : ℕ}
    (gr : ExactGrowth D V q r) (hv : v ∈ V) (i1 : 1 ≤ i) (iq : i ≤ q) :
    (bfs D V v i).card = r := by
  rw [bfs_pos (by omega)]
  change (ball D V v i \ ball D V v (i-1)).card = r
  rw [card_sdiff_of_subset (ball_mono_radius (by omega)),gr v hv i iq,gr v hv (i-1) (by omega)]
  have eq := congrArg (fun j : ℕ => j*r) (show i-1+1=i by omega)
  simp only [Nat.add_mul,Nat.one_mul] at eq
  omega

theorem far {D : CH.Digraph} {V : Finset ℕ} {q r v : ℕ}
    (gr : ExactGrowth D V q r) (free : QFree D V q) (order : V.card = q * r+1) (q1 : 1 ≤ q) (hv : v ∈ V) :
    bfs D V v q = outN (rev D) V v := by
  have full : ball D V v q = V := eq_of_subset_of_card_le ball_subset (by rw [gr v hv q le_rfl,order]; omega)
  have eq := congrArg (fun i : ℕ => i*r) (show q-1+1=q by omega)
  simp only [Nat.add_mul,Nat.one_mul] at eq
  have part := two_balls_boundary_complement (i := q-1) (j := 1) free (by omega)
    (fun x hx => (gr x hx (q-1) (by omega)).ge) (fun x hx => (gr x hx 1 q1).ge) (by omega) hv
  ext x
  rw [bfs_pos (by omega),mem_layer,full,mem_outN]
  constructor
  · rintro ⟨xv,miss⟩
    have xb : x ∈ reverseBall D V v 1 := part.symm ▸ mem_union_left _ (mem_sdiff.mpr ⟨xv,miss⟩)
    have got := (mem_ball_one xv).mp (mem_filter.mp xb).2
    rcases got with rfl | edge
    · exact (miss (self_mem_ball hv)).elim
    exact ⟨xv,(mem_outN.mp edge).2⟩
  · rintro ⟨xv,edge⟩
    exact ⟨xv,fun xm => no_back_arc free hv xm (by omega) edge⟩

theorem sink_rows_of_small {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (gr : ExactGrowth D V q r) (free : QFree D V q) (r1 : 1 ≤ r) (rq : r ≤ q) : SinkRows D V := by
  intro v hv
  have w := width gr hv (i := 1) le_rfl (by omega)
  rw [first free (by omega) hv] at w
  exact exists_sink (free.mono_set (fun _ hx => (mem_outN.mp hx).1)) (card_pos.mp (by omega)) (by omega)

theorem shift {D : CH.Digraph} {V : Finset ℕ} {q r v s : ℕ}
    (gr : ExactGrowth D V q r) (free : QFree D V q) (q2 : 2 ≤ q)
    (hv : v ∈ V) (sv : s ∈ outN D V v) (sink : ∀ x ∈ outN D V v, D s x ≠ true) :
    ∀ i, 1 ≤ i → i+1 ≤ q → bfs D V v (i+1)=bfs D V s i := by
  have hs := (mem_outN.mp sv).1
  have vs := (mem_outN.mp sv).2
  have sn : s ∈ bfs D V v 1 := (first free (by omega) hv).symm ▸ sv
  intro i i1
  induction i,i1 using Nat.le_induction with
  | base =>
    intro _
    have inc : outN D V s ⊆ bfs D V v 2 := by
      intro x xo
      obtain ⟨j,j2,xj⟩ := bfs_step free hv 1 le_rfl (by omega) s sn x xo
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
      · rw [bfs_zero,mem_singleton] at xj
        subst x
        exact (free v 2 (by decide) q2 (.step hs vs (.step hv (mem_outN.mp xo).2 (.refl _)))).elim
      · rw [first free (by omega) hv] at xj
        exact (sink x xj (mem_outN.mp xo).2).elim
      exact xj
    have n := width gr hs (i := 1) le_rfl (by omega)
    rw [first free (by omega) hs] at n ⊢
    exact (eq_of_subset_of_card_le inc (by rw [width gr hv (by decide) q2,n])).symm
  | succ i i1 ih =>
    intro iq
    apply eq_of_subset_of_card_le _ (by rw [width gr hs (by omega) (by omega),width gr hv (by omega) iq])
    intro x xm
    obtain ⟨p,pm,edge⟩ := ExtFlatTopTail.bfs_parent hv (by omega) xm
    rw [ih (by omega)] at pm
    rw [bfs_pos (by omega),mem_layer]
    have xv := bfs_sub hv _ xm
    refine ⟨mem_ball.mpr ⟨xv,i+1,le_rfl,(bfs_depth i p pm).snoc xv edge⟩,?_⟩
    intro short
    obtain ⟨_,t,lim,path⟩ := mem_ball.mp short
    have too : x ∈ ball D V v (i+1) := mem_ball.mpr ⟨xv,t+1,by omega,.step hs vs path⟩
    rw [bfs_pos (by omega),mem_layer] at xm
    exact xm.2 too

private theorem ball_layer {D : CH.Digraph} {V : Finset ℕ} {v x n : ℕ} (xm : x ∈ ball D V v n) :
    x=v ∨ ∃ i, 1 ≤ i ∧ i ≤ n ∧ x ∈ bfs D V v i := by
  induction n with
  | zero =>
    obtain ⟨_,t,h,p⟩ := mem_ball.mp xm
    have e : t=0 := by omega
    subst t
    cases p
    exact Or.inl rfl
  | succ n ih =>
    by_cases prev : x ∈ ball D V v n
    · rcases ih prev with eq | ⟨i,i1,in',xi⟩
      · exact Or.inl eq
      exact Or.inr ⟨i,i1,by omega,xi⟩
    right
    exact ⟨n+1,by omega,le_rfl,by rw [bfs_pos (by omega),mem_layer]; exact ⟨xm,prev⟩⟩

/-- Choose a sink in a first shell. All its nonzero shells up to q−1
coincide with the next shells of the original root. -/
theorem incoming_of_sink_rows {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (gr : ExactGrowth D V q r) (free : QFree D V q) (order : V.card = q * r+1)
    (q2 : 2 ≤ q) (sinks : SinkRows D V) : DominatingRows (rev D) V := by
  have rep : ∀ i, 1 ≤ i → i ≤ q → ∀ v ∈ V, ∃ y ∈ V, bfs D V v i=outN D V y := by
    intro i i1
    induction i,i1 using Nat.le_induction with
    | base => exact fun _ v hv => ⟨v,hv,first free (by omega) hv⟩
    | succ i i1 ih =>
      intro iq v hv
      obtain ⟨s,sv,dead⟩ := sinks v hv
      obtain ⟨y,yv,eq⟩ := ih (by omega) s (mem_outN.mp sv).1
      exact ⟨y,yv,(shift gr free q2 hv sv dead i i1 iq).trans eq⟩
  intro v hv
  obtain ⟨y,yv,eq⟩ := rep q (by omega) le_rfl v hv
  rw [far gr free order (by omega) hv] at eq
  rw [eq]
  obtain ⟨s,sy,dead⟩ := sinks y yv
  refine ⟨s,sy,?_⟩
  intro x xy ne
  have xs : x ∈ bfs D V s q := by
    rw [bfs_pos (by omega),mem_layer]
    have full : ball D V s q = V := eq_of_subset_of_card_le ball_subset (by
      rw [gr s (mem_outN.mp sy).1 q le_rfl,order]; omega)
    refine ⟨full.symm ▸ (mem_outN.mp xy).1,?_⟩
    intro earlier
    rcases ball_layer earlier with same | ⟨i,i1,iq,xi⟩
    · exact ne same
    rw [←shift gr free q2 yv sy dead i i1 (by omega)] at xi
    have xone : x ∈ bfs D V y 1 := (first free (by omega) yv).symm ▸ xy
    exact disjoint_left.mp (bfs_disj 1 (i+1) (by omega)) xone xi
  rw [far gr free order (by omega) (mem_outN.mp sy).1] at xs
  exact (mem_outN.mp xs).2

/-- At tight order, exact growth gives Law (D) on the full strip 1 ≤ r ≤ q. -/
theorem law_D_strip {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (gr : ExactGrowth D V q r) (free : QFree D V q) (order : V.card = q * r+1)
    (q2 : 2 ≤ q) (r1 : 1 ≤ r) (rq : r ≤ q) : DominatingRows D V ∧ DominatingRows (rev D) V := by
  have back := gr.reverse free order
  exact ⟨incoming_of_sink_rows (D := rev D) back free.reverse order q2 (sink_rows_of_small back free.reverse r1 rq),
    incoming_of_sink_rows gr free order q2 (sink_rows_of_small gr free r1 rq)⟩

#print axioms ExactGrowth.reverse
#print axioms incoming_of_sink_rows
#print axioms law_D_strip
end LeanCH.BR.ExtD3Dominance
