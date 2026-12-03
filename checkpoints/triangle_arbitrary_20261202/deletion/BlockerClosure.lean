import checkpoints.triangle_arbitrary_20261202.deletion.ParentSetBudget

namespace LeanCH.BR.TriangleDeletion.BlockerClosure
open Finset BRq2 BRq3 BR45 ParentSetBudget

/-- Each new vertex is still present and sends more than k edges to the
vertices already removed. The order of addition is part of the proof. -/
inductive Follows (D : CH.Digraph) (k : ℕ) (seed : Finset ℕ) : Finset ℕ → Prop
  | start : Follows D k seed seed
  | add {T x} (prev : Follows D k seed T) (new : x ∉ T)
      (hits : k < (outN D T x).card) : Follows D k seed (insert x T)

private theorem mono_row {D : CH.Digraph} {A B : Finset ℕ} (inc : A ⊆ B) (x : ℕ) :
    (outN D A x).card ≤ (outN D B x).card :=
  card_le_card (fun _ h => mem_outN.mpr ⟨inc (mem_outN.mp h).1,(mem_outN.mp h).2⟩)

/-- All newly adjoined blockers already pay their own row within the prefix. -/
theorem prefix_rows {D k S T} (path : Follows D k S T) : S ⊆ T ∧
    ∀ x ∈ T \ S, k+1 ≤ (outN D T x).card := by
  induction path with
  | start => exact ⟨Subset.rfl,fun _ hx => False.elim ((mem_sdiff.mp hx).2 (mem_sdiff.mp hx).1)⟩
  | @add T a prev new hits ih =>
    refine ⟨ih.1.trans (subset_insert _ _),?_⟩
    intro x hx
    obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp xt with rfl | old
    · exact hits.trans_le (mono_row (subset_insert _ _) _)
    · exact (ih.2 _ (mem_sdiff.mpr ⟨old,xs⟩)).trans (mono_row (subset_insert _ _) _)

/-- Expensive successors are exactly second-round blockers: count the heads
in the old deletion and the heads in its short surviving rows together. -/
theorem second_round {D : CH.Digraph} {W S : Finset ℕ} {z r k : ℕ}
    (reg : OutEq r D W) (sub : S ⊆ W) (kr : k ≤ r) :
    let U := W \ S
    let J := shortRows D U (r-k)
    expensive D U J z (r-k) = (outN D U z).filter (fun y => k < (outN D (S ∪ J) y).card) := by
  classical
  let U := W \ S
  let J := shortRows D U (r-k)
  have parts : Disjoint S U := disjoint_sdiff
  have ju : J ⊆ U := filter_subset _ _
  have row (y : ℕ) : outN D U y ∩ J = outN D J y := by
    ext b
    simp only [mem_inter,mem_outN]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ju h.1,h.2⟩,h.1⟩⟩
  ext y
  change y ∈ (outN D U z).filter _ ↔ y ∈ (outN D U z).filter _
  simp only [mem_filter]
  refine and_congr_right fun hy => ?_
  have yw := (mem_sdiff.mp (mem_outN.mp hy).1).1
  have old := card_outN_union (D:=D) parts y
  rw [union_sdiff_of_subset sub,reg y yw] at old
  have add := card_outN_union (D:=D) (parts.mono_right ju) y
  change (outN D U y).card < r-k+(outN D U y ∩ J).card ↔ k < (outN D (S ∪ J) y).card
  rw [row]
  omega

/-- Follow actual blockers up to a requested prefix size, or extract a dense
proper induced subgraph from the surviving vertices as soon as growth stops. -/
theorem follow_or_dense {D : CH.Digraph} {W S : Finset ℕ} {q r k m : ℕ}
    (rows : ∀ x ∈ W, r ≤ (outN D W x).card) (order : W.card ≤ q*r)
    (sub : S ⊆ W) (seedSize : q*k ≤ S.card) (start : S.card ≤ m) (goal : m ≤ W.card) :
    (∃ T ⊆ W, Follows D k S T ∧ T.card=m) ∨
    (∃ T ⊆ W, Follows D k S T ∧ T.card<m ∧ (W \ T).Nonempty ∧
      (W \ T).card ≤ q*(r-k) ∧ ∀ x ∈ W \ T, r-k ≤ (outN D (W \ T) x).card) := by
  classical
  let rec extend (T : Finset ℕ) (inside : T ⊆ W) (path : Follows D k S T) (bound : T.card ≤ m) :
      (∃ V ⊆ W, Follows D k S V ∧ V.card=m) ∨
      (∃ V ⊆ W, Follows D k S V ∧ V.card<m ∧ (W \ V).Nonempty ∧
        (W \ V).card ≤ q*(r-k) ∧ ∀ x ∈ W \ V, r-k ≤ (outN D (W \ V) x).card) := by
    by_cases full : T.card=m
    · exact Or.inl ⟨T,inside,path,full⟩
    by_cases active : ∃ x ∈ W \ T, k < (outN D T x).card
    · obtain ⟨x,hx,hit⟩ := active
      have size := card_insert_of_notMem (mem_sdiff.mp hx).2
      exact extend (insert x T) (insert_subset (mem_sdiff.mp hx).1 inside)
        (.add path (mem_sdiff.mp hx).2 hit) (by omega)
    · have cnt := card_sdiff_add_card_eq_card inside
      have many := seedSize.trans (card_le_card (prefix_rows path).1)
      have arith : (W \ T).card ≤ q*(r-k) := by
        rw [Nat.mul_sub]
        omega
      refine Or.inr ⟨T,inside,path,by omega,card_pos.mp (by omega),arith,?_⟩
      intro x hx
      have cap : (outN D T x).card ≤ k := by by_contra! h; exact active ⟨x,hx,h⟩
      have split := card_outN_union (D:=D) (show Disjoint T (W \ T) from disjoint_sdiff) x
      rw [union_sdiff_of_subset inside] at split
      have floor := rows x (mem_sdiff.mp hx).1
      omega
  termination_by m-T.card
  decreasing_by rw [card_insert_of_notMem (mem_sdiff.mp hx).2]; omega
  exact extend S sub .start start

/-- Start by removing the common predecessor a as well as a bank B of its
heads. At a prefix of size q(k+1), the newly added blockers and a all meet
the internal degree k+1. Failure to find a dense side singles out a vertex
of the original bank. Its escaping heads miss a and every parent of a. -/
theorem predecessor_escape {D : CH.Digraph} {W B : Finset ℕ} {a q r k : ℕ}
    (positive : 0 < k) (free : QFree D W 3) (rows : ∀ x ∈ W, r ≤ (outN D W x).card)
    (av : a ∈ W) (heads : B ⊆ outN D W a) (paid : k < B.card)
    (order : W.card ≤ q*r) (mass : q*k ≤ (insert a B).card)
    (fit : (insert a B).card ≤ q*(k+1)) (proper : q*(k+1) < W.card) (kr : k+1 < r) :
    (∃ A ⊆ W, A.Nonempty ∧ A.card < W.card ∧ ∃ d, 0 < d ∧ d < r ∧ A.card ≤ q*d ∧
      ∀ x ∈ A, d ≤ (outN D A x).card) ∨
    (∃ T ⊆ W, Follows D k (insert a B) T ∧ T.card=q*(k+1) ∧
      ∃ b ∈ B, (outN D T b).card ≤ k ∧
        r-k ≤ (outN D (W \ (T ∪ inN D W a)) b).card) := by
  classical
  have subB : B ⊆ W := heads.trans outN_subset
  have sub : insert a B ⊆ W := insert_subset av subB
  obtain full | stopped := follow_or_dense rows order sub mass fit proper.le
  · obtain ⟨T,tw,path,size⟩ := full
    obtain ⟨seed,others⟩ := prefix_rows path
    have seedB : B ⊆ T := (subset_insert _ _).trans seed
    have largeA : k+1 ≤ (outN D T a).card := paid.trans_le (card_le_card fun y hy =>
      mem_outN.mpr ⟨seedB hy,(mem_outN.mp (heads hy)).2⟩)
    by_cases all : ∀ x ∈ T, k+1 ≤ (outN D T x).card
    · exact Or.inl ⟨T,tw,⟨a,seed (mem_insert_self ..)⟩,by omega,k+1,by omega,kr,size.le,all⟩
    right
    push Not at all
    obtain ⟨b,bt,small⟩ := all
    have bb : b ∈ B := by
      by_contra off
      by_cases ba : b=a
      · subst b; omega
      · have h := others b (mem_sdiff.mpr ⟨bt,fun m => (mem_insert.mp m).elim ba off⟩)
        omega
    have split := card_outN_union (D:=D) (show Disjoint T (W \ T) from disjoint_sdiff) b
    rw [union_sdiff_of_subset tw] at split
    have base := rows b (subB bb)
    have same : outN D (W \ T) b ⊆ outN D (W \ (T ∪ inN D W a)) b := by
      intro p hp
      obtain ⟨pu,bp⟩ := mem_outN.mp hp
      refine mem_outN.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp pu).1,fun pt =>
        (mem_union.mp pt).elim (mem_sdiff.mp pu).2 (fun pa => ?_)⟩,bp⟩
      exact free a 3 (by decide) (by decide) (.step (subB bb) (mem_outN.mp (heads bb)).2
        (.step (mem_sdiff.mp pu).1 bp (.step av (mem_inN.mp pa).2 (.refl _))))
    have h := card_le_card same
    exact ⟨T,tw,path,size,b,bb,by omega,by omega⟩
  · obtain ⟨T,tw,path,_,live,bound,deg⟩ := stopped
    have incl := (prefix_rows path).1
    have size := card_sdiff_add_card_eq_card tw
    have tp := card_pos.mpr (show T.Nonempty from ⟨a,incl (mem_insert_self ..)⟩)
    exact Or.inl ⟨W \ T,sdiff_subset,live,by omega,r-k,by omega,by omega,bound,deg⟩

/-- A condition supplying the initial common predecessor at a prescribed root.
Only its parents need the indegree floor h. At a minimum-indegree root one
can use its own indegree for h. -/
theorem seed_at_root {D : CH.Digraph} {W : Finset ℕ} {z h b : ℕ}
    (free : QFree D W 3) (zv : z ∈ W)
    (floor : ∀ p ∈ inN D W z, h ≤ (inN D W p).card) :
    let P := inN D W z
    let F := W.filter (fun x => x ≠ z ∧ D x z≠true ∧ D z x≠true)
    P.card*P.card+2*(F.card*b) < 2*(P.card*h)+P.card →
    ∃ x ∈ F, ∃ B ⊆ outN D W x, B ⊆ P ∧ B.card=b+1 := by
  classical
  intro P F amount
  have pw : P ⊆ W := fun _ hp => (mem_inN.mp hp).1
  have split (p) (hp : p∈P) :
      (inN D W p).card ≤ (inN D P p).card + (inN D F p).card := by
    apply (card_le_card (t:=inN D P p ∪ inN D F p) ?_).trans (card_union_le ..)
    intro x hx
    obtain ⟨xw,xp⟩ := mem_inN.mp hx
    by_cases member : x∈P
    · exact mem_union_left _ (mem_inN.mpr ⟨member,xp⟩)
    · have xz : D x z≠true := fun e => member (mem_inN.mpr ⟨xw,e⟩)
      have ne : x≠z := fun eq => digonfree free (by decide) (pw hp) zv (mem_inN.mp hp).2 (eq ▸ xp)
      have zx : D z x≠true := fun e => free z 3 (by decide) (by decide)
        (.step xw e (.step (pw hp) xp (.step zv (mem_inN.mp hp).2 (.refl _))))
      exact mem_union_right _ (mem_inN.mpr ⟨mem_filter.mpr ⟨xw,ne,xz,zx⟩,xp⟩)
  have sumRows (A : Finset ℕ) : (∑ p ∈ P, (inN D A p).card) = ∑ x ∈ A, (outN D P x).card := by
    simp only [inN,outN,card_filter]
    exact sum_comm
  have internal := SupplierFat54.arc_count (free.mono_set pw) (by decide : 2≤3)
  have total := sum_le_sum (fun p hp => (floor p hp).trans (split p hp))
  rw [sum_add_distrib,sumRows P,sumRows F,sum_const,smul_eq_mul] at total
  change P.card*h ≤ (∑ x ∈ P, (outN D P x).card) + ∑ x ∈ F, (outN D P x).card at total
  have rich : ∃ x ∈ F, b < (outN D P x).card := by
    by_contra! all
    have cap := sum_le_sum all
    rw [sum_const,smul_eq_mul] at cap
    omega
  obtain ⟨x,xf,high⟩ := rich
  obtain ⟨B,sub,sz⟩ := exists_subset_card_eq high
  refine ⟨x,xf,B,?_,sub.trans outN_subset,sz⟩
  exact sub.trans (fun _ hp => mem_outN.mpr ⟨pw (mem_outN.mp hp).1,(mem_outN.mp hp).2⟩)

/-- Count two-edge paths out of a prescribed vertex. The number of neutral
endpoints controls how many paths share one endpoint. -/
theorem bank_at_root {D : CH.Digraph} {W : Finset ℕ} {r a b : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (budget : 2*((W.card-1-r)*b) < r*r+r) (aw : a ∈ W) :
    ∃ z ∈ W, z ≠ a ∧ D a z≠true ∧ D z a≠true ∧
      ∃ B ⊆ outN D W a, B ⊆ inN D W z ∧ B.card=b+1 := by
  classical
  let E : CH.Digraph := fun x y => D y x
  have safe : QFree E W 3 := by
    apply DotOriginalStarReturn.qfree_three_of_tests
    · intro x hx
      change D x x ≠ true
      exact loopfree free (by decide) hx
    · exact fun x hx y hy yx xy => digonfree free (by decide) hx hy xy yx
    · intro x hx y hy z hz yx zy xz
      exact free x 3 (by decide) (by decide) (.step hz xz (.step hy zy (.step hx yx (.refl _))))
  let H := inN E W a
  let F := W.filter (fun x => x ≠ a ∧ E x a≠true ∧ E a x≠true)
  have size : H.card=r := reg a aw
  have off : a ∉ H := fun h => loopfree free (by decide) aw (mem_inN.mp h).2
  have sub : insert a H ⊆ W := insert_subset aw (fun _ h => (mem_inN.mp h).1)
  have sep : F ⊆ W \ insert a H := by
    intro x hx
    obtain ⟨xw,ne,miss,_⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨xw,fun m => (mem_insert.mp m).elim ne (fun h => miss (mem_inN.mp h).2)⟩
  have cap := card_le_card sep
  have cnt := card_sdiff_add_card_eq_card sub
  rw [card_insert_of_notMem off,size] at cnt
  have step := seed_at_root (D:=E) (b:=b) safe aw (h:=r)
    (fun p hp => (reg p (mem_inN.mp hp).1).ge)
  have enough : H.card*H.card+2*(F.card*b)<2*(H.card*r)+H.card := by
    rw [size]
    have slots : F.card ≤ W.card-1-r := by omega
    have bound := Nat.mul_le_mul_right b slots
    omega
  obtain ⟨z,zf,B,into,fromA,two⟩ := step enough
  obtain ⟨zw,ne,az,za⟩ := mem_filter.mp zf
  exact ⟨z,zw,ne,az,za,B,fromA,into,two⟩

/-- At the triangle boundary every chosen vertex, including a minimum-
indegree vertex, is a common predecessor of two parents of a neutral target. -/
theorem two_heads_at_boundary {D : CH.Digraph} {W : Finset ℕ} {r a : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (three : 3 ≤ r)
    (order : W.card ≤ 3*r) (aw : a ∈ W) :
    ∃ z ∈ W, z ≠ a ∧ D a z≠true ∧ D z a≠true ∧
      ∃ B ⊆ outN D W a, B ⊆ inN D W z ∧ B.card=2 := by
  apply bank_at_root (b:=1) free reg _ aw
  rw [mul_one]
  have prod := Nat.mul_le_mul_right r three
  omega

end LeanCH.BR.TriangleDeletion.BlockerClosure

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerClosure.predecessor_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerClosure.predecessor_escape

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerClosure.seed_at_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerClosure.seed_at_root

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerClosure.two_heads_at_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerClosure.two_heads_at_boundary
