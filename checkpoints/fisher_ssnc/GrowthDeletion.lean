import checkpoints.fisher_ssnc.GrowthBalls

/-! Weighted arc deletion. The potential includes the boundary itself, so
adding a batch of deleted out-neighbors charges exactly the newly reached
vertices. This works at every radius and for real weights with zeros. -/

namespace LeanCH.Fisher.Growth
open OAI.SeymourSecondNeighborhood Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex strictly fails the weighted positive-ball inequality at radius n+1. -/
def Fails (A : V → V → Prop) (n : ℕ) (R : ℝ) (w : V → ℝ) : Prop :=
  ∀ u, mass w (ball A n (image A {u})) < R * mass w (image A {u})

def ArcLeast (A : V → V → Prop) (n : ℕ) (R : ℝ) (w : V → ℝ) : Prop :=
  ∀ B : V → V → Prop, (∀ i j, B i j → A i j) → Fails B n R w →
    (arcSet A).card ≤ (arcSet B).card

theorem minimal_subgraph {A : V → V → Prop} {n : ℕ} {R : ℝ} {w : V → ℝ}
    (bad : Fails A n R w) : ∃ B : V → V → Prop, (∀ i j, B i j → A i j) ∧
      Fails B n R w ∧ ArcLeast B n R w := by
  classical
  have ex : ∃ k : ℕ, ∃ B : V → V → Prop, (∀ i j, B i j → A i j) ∧
      Fails B n R w ∧ (arcSet B).card = k := ⟨_, A, fun _ _ h => h, bad, rfl⟩
  obtain ⟨B, sub, hb, size⟩ := Nat.find_spec ex
  refine ⟨B, sub, hb, fun C cb hc => ?_⟩
  rw [size]
  exact Nat.find_min' ex ⟨C, fun i j h => sub i j (cb i j h), hc, rfl⟩

/-- While a walk stays inside the set I, its next step either stays there or
enters T. The remaining steps lie in an ordinary ball about T. -/
private theorem cut_cover {A B : V → V → Prop} (ba : ∀ i j, B i j → A i j)
    {I T X : Finset V} (init : X ⊆ I ∪ T) (step : image B I ⊆ I ∪ T) (n : ℕ) :
    ball B n X ⊆ I ∪ ball A n T := by
  induction n with
  | zero => exact init
  | succ n ih =>
    intro y hy
    rcases Finset.mem_union.mp hy with old | next
    · exact Finset.union_subset_union_right (ball_step A n T) (ih old)
    · obtain ⟨z, hz, zy⟩ := mem_image.mp next
      rcases Finset.mem_union.mp (ih hz) with hI | hT
      · exact Finset.union_subset_union_right (start_mem A (n+1) T)
          (step (mem_image.mpr ⟨z,hI,zy⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (mem_image.mpr ⟨z,hT,ba z y zy⟩))

private theorem boundary_budget {A : V → V → Prop} {n : ℕ} {R : ℝ} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (bad : Fails A n R w) (least : ArcLeast A n R w)
    (S : Finset V) :
    image A S \ S = ∅ ∨
      mass w (ball A n (image A S \ S) \ (image A S ∩ S)) < R * mass w (image A S \ S) := by
  classical
  let E := image A S \ S
  let I := image A S ∩ S
  let P (T : Finset V) := ball A n T \ I
  let feasible := E.powerset.filter (fun T => T = ∅ ∨ mass w (P T) < R * mass w T)
  have empty : feasible.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Or.inl rfl⟩⟩
  obtain ⟨T, ht, maximal⟩ := Finset.exists_max_image feasible Finset.card empty
  obtain ⟨hpow, budget⟩ := Finset.mem_filter.mp ht
  have te : T ⊆ E := Finset.mem_powerset.mp hpow
  change E = ∅ ∨ mass w (P E) < R * mass w E
  by_cases eq : T = E
  · simpa only [← eq] using budget
  obtain ⟨z, ze, zt⟩ : ∃ z ∈ E, z ∉ T := by
    by_contra! h
    exact eq (Finset.Subset.antisymm te h)
  obtain ⟨a, ha, az⟩ := mem_image.mp (Finset.mem_sdiff.mp ze).1
  let B i j := A i j ∧ ¬ (i ∈ S ∧ j ∈ E \ T)
  have ba : ∀ i j, B i j → A i j := fun _ _ h => h.1
  have smaller : (arcSet B).card < (arcSet A).card := by
    apply Finset.card_lt_card
    refine ⟨arcSet_mono (fun {i j} => ba i j), fun rev => ?_⟩
    have keep : B a z := mem_arcSet.mp (rev ((mem_arcSet (p := (a,z))).mpr az))
    exact keep.2 ⟨ha, Finset.mem_sdiff.mpr ⟨ze,zt⟩⟩
  have good : ¬ Fails B n R w := fun h => (smaller.not_ge (least B ba h))
  simp only [Fails, not_forall, not_lt] at good
  obtain ⟨u, hu⟩ := good
  let F := image A {u}
  let F' := image B {u}
  have incl : F' ⊆ F := image_relation_mono ba _
  have grow := mass_mono hw (ball_mono ba incl n)
  have lost : ∃ x ∈ F, x ∉ F' := by
    by_contra! h
    have eqF : F = F' := Finset.Subset.antisymm h incl
    have hbad := bad u
    change R * mass w F' ≤ mass w (ball B n F') at hu
    change mass w (ball A n F) < R * mass w F at hbad
    rw [← eqF] at hu
    exact (not_lt_of_ge (hu.trans (by simpa [eqF] using grow))) hbad
  obtain ⟨x, hx, hx'⟩ := lost
  have cut {y} (hy : y ∈ F) (hy' : y ∉ F') : u ∈ S ∧ y ∈ E \ T := by
    by_contra hn
    apply hy'
    rw [show F' = firstNeighbors B u from image_singleton B u]
    exact mem_firstNeighbors.mpr ⟨mem_firstNeighbors.mp (image_singleton A u ▸ hy), hn⟩
  have us := (cut hx hx').1
  let Q := F \ F'
  have qe : Q ⊆ E \ T := fun _ h => (cut (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2).2
  have source : image B S ⊆ I ∪ T := by
    intro y hy
    obtain ⟨i,hi,hiy⟩ := mem_image.mp hy
    have ha' : y ∈ image A S := mem_image.mpr ⟨i,hi,hiy.1⟩
    by_cases ys : y ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha',ys⟩)
    · apply Finset.mem_union_right
      by_contra yt
      exact hiy.2 ⟨hi,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha',ys⟩,yt⟩⟩
  have cover := cut_cover ba ((image_mono B (Finset.singleton_subset_iff.mpr us)).trans source)
    ((image_mono B (Finset.inter_subset_right (s₁ := image A S) (s₂ := S))).trans source) n
  let loss := P (T ∪ Q) \ P T
  have loss_in : loss ⊆ ball A n F := by
    intro y hy
    obtain ⟨hyU,hyT⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyBall,hyI⟩ := Finset.mem_sdiff.mp hyU
    rw [ball_union] at hyBall
    rcases Finset.mem_union.mp hyBall with h | h
    · exact (hyT (Finset.mem_sdiff.mpr ⟨h,hyI⟩)).elim
    · exact ball_mono (fun _ _ a => a) Finset.sdiff_subset n h
  have dis : Disjoint loss (ball B n F') := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hyU,hyT⟩ := Finset.mem_sdiff.mp hy
    have hyI := (Finset.mem_sdiff.mp hyU).2
    rcases Finset.mem_union.mp (cover hy') with h | h
    · exact hyI h
    · exact hyT (Finset.mem_sdiff.mpr ⟨h,hyI⟩)
  have paid := mass_mono hw (Finset.union_subset loss_in (ball_mono ba incl n))
  change mass w (loss ∪ ball B n F') ≤ mass w (ball A n F) at paid
  rw [show mass w (loss ∪ ball B n F') = mass w loss + mass w (ball B n F') from
    Finset.sum_union dis] at paid
  have psub : P T ⊆ P (T ∪ Q) := by
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨ball_mono (fun _ _ h => h) Finset.subset_union_left n
      (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
  have loss_eq := mass_diff w psub
  have q_eq := mass_diff w incl
  have tq : Disjoint T Q := Finset.disjoint_left.mpr
    (fun _ ht' hq => (Finset.mem_sdiff.mp (qe hq)).2 ht')
  have unionMass : mass w (T ∪ Q) = mass w T + mass w Q := Finset.sum_union tq
  have new : T ∪ Q ∈ feasible := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.union_subset te
      (fun _ h => (Finset.mem_sdiff.mp (qe h)).1)), ?_⟩
    right
    rw [unionMass, mul_add]
    change mass w loss = mass w (P (T ∪ Q)) - mass w (P T) at loss_eq
    change mass w Q = mass w F - mass w F' at q_eq
    change R * mass w F' ≤ mass w (ball B n F') at hu
    have hb : mass w (ball A n F) < R * mass w F := bad u
    have prior : mass w (P T) ≤ R * mass w T := by
      rcases budget with rfl | lt
      · simp [P, ball_empty, mass]
      · exact lt.le
    linarith only [hu, hb, paid, prior, loss_eq, congrArg (R * ·) q_eq]
  have upper := maximal _ new
  rw [Finset.card_union_of_disjoint tq] at upper
  have pos := Finset.card_pos.mpr (show Q.Nonempty from ⟨x,Finset.mem_sdiff.mpr ⟨hx,hx'⟩⟩)
  omega

private theorem positive_cover (A : V → V → Prop) (S : Finset V) (n : ℕ) :
    ball A n (image A S) ⊆ (image A S ∩ S) ∪ ball A n (image A S \ S) := by
  let I := image A S ∩ S
  let E := image A S \ S
  have split : image A S ⊆ I ∪ E := by
    intro x hx
    by_cases hs : x ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hs⟩)
  exact cut_cover (fun i j (h : A i j) => h) split
    ((image_mono A (show I ⊆ S from Finset.inter_subset_right)).trans split) n

/-- In an arc-minimal weighted counterexample the mass reached from any set
outside itself is paid for by its external first boundary. -/
theorem ball_budget {A : V → V → Prop} {n : ℕ} {R : ℝ} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (bad : Fails A n R w) (least : ArcLeast A n R w) (S : Finset V) :
    mass w (ball A (n+1) S \ S) ≤ R * mass w (image A S \ S) := by
  let I := image A S ∩ S
  let E := image A S \ S
  have cover := positive_cover A S n
  have budget : mass w (ball A n E \ I) ≤ R * mass w E := by
    rcases boundary_budget hw bad least S with he | hs
    · change E = ∅ at he
      simp [he, ball_empty, mass]
    · exact hs.le
  apply (mass_mono hw ?_).trans budget
  intro x hx
  obtain ⟨hit, outside⟩ := Finset.mem_sdiff.mp hx
  rw [ball_split] at hit
  have pos := (Finset.mem_union.mp hit).resolve_left outside
  have notI : x ∉ I := fun h => outside (Finset.mem_inter.mp h).2
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (cover pos)).resolve_left notI, notI⟩

/-- The strict generalized subset deficit. A nonempty external boundary is
required for strictness. A closed set has zero on both sides. -/
theorem subset_deficit {A : V → V → Prop} {n : ℕ} {R : ℝ} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (bad : Fails A n R w) (least : ArcLeast A n R w) (S : Finset V)
    (boundary : (image A S \ S).Nonempty) :
    mass w (ball A n (image A S) \ image A S) < (R-1)*mass w (image A S \ S) := by
  let I := image A S ∩ S
  let E := image A S \ S
  let Q := ball A n (image A S) \ image A S
  have cover := positive_cover A S n
  have sub : Q ∪ E ⊆ ball A n E \ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨hit, miss⟩ := Finset.mem_sdiff.mp h
      have ni : x ∉ I := fun hi => miss (Finset.mem_inter.mp hi).1
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (cover hit)).resolve_left ni,ni⟩
    · exact Finset.mem_sdiff.mpr ⟨start_mem A n E h,
        fun hi => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hi).2⟩
  have dis : Disjoint Q E := Finset.disjoint_left.mpr
    (fun _ h e => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp e).1)
  have pay := mass_mono hw sub
  rw [show mass w (Q ∪ E) = mass w Q + mass w E from Finset.sum_union dis] at pay
  have budget := (boundary_budget hw bad least S).resolve_left boundary.ne_empty
  change mass w (ball A n E \ I) < R*mass w E at budget
  change mass w Q < (R-1)*mass w E
  linarith only [pay,budget]

end
end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.minimal_subgraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.minimal_subgraph

/-- info: 'LeanCH.Fisher.Growth.ball_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.ball_budget

/-- info: 'LeanCH.Fisher.Growth.subset_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.subset_deficit
