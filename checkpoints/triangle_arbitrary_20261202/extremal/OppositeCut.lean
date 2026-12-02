import checkpoints.triangle_arbitrary_20261202.extremal.OppositePaths
import checkpoints.compromise_generic_20261201.cg_RankHoles

namespace CH.TriangleExtremal.OppositePaths
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} [DecidableRel A] {d : ℕ}

def edgeWeight (A : V → V → Prop) [DecidableRel A] (a b : V) :=
  (inN A a).card+(outN A a∩outN A b).card

/-- A prescribed root's path score differs from its degree baseline by
the incoming minus outgoing flow of the transitive-triple weights. -/
theorem root_flow (g : RowReplacement.Regular A d) (y : V) :
    (∑ v∈neutral A y, ((via A y v).card+(via A v y).card))+(∑ a∈outN A y,edgeWeight A y a)=
      d*d+(inN A y).card+(∑ b∈inN A y,edgeWeight A b y)+∑ v∈neutral A y,(joint A y v).card := by
  let R := outN A y
  let I := inN A y
  let Z := neutral A y
  have rsize : R.card=d := g.degree y
  have fw (a : V) (ha : a∈R) : (R∩outN A a).card+(outN A a∩Z).card=d := by
    have h := StarSampling.split_inter (outN A a) (available A y) R (rows_available g.digon y)
    change (outN A a∩R).card+(outN A a∩Z).card=(outN A a∩available A y).card at h
    rwa [inter_comm (outN A a) R,inter_eq_left.mpr (row_heads_available g.digon g.triangle y ha),g.degree] at h
  have forward := sum_congr (s₁:=R) rfl fw
  simp only [sum_add_distrib,sum_const,smul_eq_mul,rsize] at forward
  have cn := double_count A R Z
  have reverse (b : V) (hb : b∈I) :
      (inN A b∩Z).card+(inN A b∩I).card=(inN A b).card := by
    have e := (mem_inN ..).mp hb
    have off : inN A b∩R=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro a h
      exact g.triangle _ _ _ e ((mem_outN ..).mp (mem_inter.mp h).2) ((mem_inN ..).mp (mem_inter.mp h).1))
    have ny : y∉inN A b := fun h => g.digon _ _ e ((mem_inN ..).mp h)
    have h := StarSampling.root_parts (fun x ex => g.digon x x ex ex) g.digon y (inN A b)
    change (inN A b∩R).card+(inN A b∩Z).card+(inN A b∩I).card+(if y∈inN A b then 1 else 0)=_ at h
    simpa [off,ny] using h
  have backwards := sum_congr (s₁:=I) rfl reverse
  simp only [sum_add_distrib] at backwards
  rw [←double_count A I I,←double_count A Z I] at backwards
  have common (b : V) (hb : b∈I) :
      (outN A b∩R).card+(outN A b∩Z).card+(outN A b∩I).card+1=d := by
    have h := StarSampling.root_parts (fun x ex => g.digon x x ex ex) g.digon y (outN A b)
    rwa [ite_eq_left ((mem_outN ..).mpr ((mem_inN ..).mp hb)),g.degree] at h
  have shared := sum_congr (s₁:=I) rfl common
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one] at shared
  have parents := double_count A I Z
  change (∑ v∈Z, ((R∩inN A v).card+(outN A v∩I).card))+
      (∑ a∈R, (I.card+(R∩outN A a).card))=
    d*d+I.card+(∑ b∈I,((inN A b).card+(outN A b∩R).card))+
      ∑ v∈Z,(I∩inN A v).card
  simp only [sum_add_distrib,sum_const,smul_eq_mul,rsize]
  simp_rw [inter_comm R (inN A _),inter_comm I (inN A _)]
  nlinarith only [cn,parents,forward,backwards,shared]

def cutOut (A : V → V → Prop) [DecidableRel A] (S : Finset V) :=
  ∑ x∈S, ∑ v∈outN A x\S,edgeWeight A x v

def cutIn (A : V → V → Prop) [DecidableRel A] (S : Finset V) :=
  ∑ x∈S, ∑ v∈inN A x\S,edgeWeight A v x

/-- The flow imbalance survives summation over any prescribed vertex class.
All arcs internal to that class cancel on its two sides. -/
theorem cut_flow (g : RowReplacement.Regular A d) (S : Finset V) :
    (∑ y∈S, ∑ v∈neutral A y, ((via A y v).card+(via A v y).card))+cutOut A S=
      S.card*(d*d)+(∑ y∈S,(inN A y).card)+cutIn A S+∑ y∈S, ∑ v∈neutral A y,(joint A y v).card := by
  have internal :
      (∑ x∈S, ∑ v∈outN A x∩S,edgeWeight A x v)=∑ v∈S, ∑ x∈inN A v∩S,edgeWeight A x v := by
    have out (x : V) : outN A x∩S=S.filter (A x) := by ext; simp [and_comm]
    have inc (v : V) : inN A v∩S=S.filter (fun x => A x v) := by ext; simp [and_comm]
    simp_rw [out,inc,sum_filter]
    exact sum_comm
  have splitO := sum_congr (s₁:=S) rfl (fun x _ => sum_inter_add_sum_sdiff (outN A x) S (edgeWeight A x))
  have splitI := sum_congr (s₁:=S) rfl (fun x _ => sum_inter_add_sum_sdiff (inN A x) S (fun v => edgeWeight A v x))
  rw [sum_add_distrib,internal] at splitO
  rw [sum_add_distrib] at splitI
  have h := sum_congr (s₁:=S) rfl (fun x _ => root_flow g x)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at h ⊢
  unfold cutIn cutOut
  omega

/-- At order 3d-1, a prescribed class with no heavy-pair root must
export a weighted surplus. The formula retains its actual indegree sum. -/
theorem heavy_in_set_or_cut (g : RowReplacement.Regular A d) (order : Fintype.card V+1=3*d)
    (S : Finset V) :
    (∃ u∈S, ∃ v∈neutral A u,d+4+(joint A u v).card≤(via A u v).card+(via A v u).card) ∨
    6*S.card+(d+4)*(∑ y∈S,(inN A y).card)+cutIn A S ≤ (d+4)*(S.card*d)+cutOut A S := by
  classical
  by_cases hit : ∃ u∈S, ∃ v∈neutral A u,d+4+(joint A u v).card≤(via A u v).card+(via A v u).card
  · exact Or.inl hit
  right
  push Not at hit
  have low (y : V) (hy : y∈S) :
      (∑ v∈neutral A y,((via A y v).card+(via A v y).card))≤
        (d+3)*(neutral A y).card+∑ v∈neutral A y,(joint A y v).card := by
    have h := sum_le_sum (s:=neutral A y) (fun v hv => show
      (via A y v).card+(via A v y).card≤(d+3)+(joint A y v).card by have := hit y hy v hv; omega)
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_comm (neutral A y).card,Nat.add_mul] using h
  have upper := sum_le_sum (s:=S) low
  rw [sum_add_distrib,←mul_sum] at upper
  have size (y : V) : (inN A y).card+(neutral A y).card+2=2*d := by
    obtain ⟨r,s⟩ := partition_sizes (fun x ex => g.digon x x ex ex) g.digon y
    rw [g.degree] at r; omega
  have counts := sum_congr (s₁:=S) rfl (fun y _ => size y)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at counts
  have scaled := congrArg (fun z => (d+3)*z) counts
  change (d+3)*((∑ y∈S,(inN A y).card)+(∑ y∈S,(neutral A y).card)+S.card*2)=
      (d+3)*(S.card*(2*d)) at scaled
  nlinarith only [cut_flow g S,upper,scaled]

/-- A member of the smaller intermediate set sees every opposite
intermediate as a strict second neighbour. Its own indegree accounts for
the remaining neutral labels at that same vertex. -/
theorem intermediate_slack (g : RowReplacement.Regular A d) (order : Fintype.card V+1=3*d)
    {u v a : V} (mass : d+4+(joint A u v).card≤(via A u v).card+(via A v u).card)
    (ha : a∈via A u v) :
    via A v u⊆second A a ∧
    (inN A a).card+(neutral A a\via A v u).card+(joint A u v).card+6≤d+(via A u v).card := by
  have sub : via A v u⊆neutral A a := fun _ hb => opposite_cross_neutral g ha hb
  have parts := partition_sizes (fun x ex => g.digon x x ex ex) g.digon a
  rw [g.degree] at parts
  have left := card_sdiff_add_card_eq_card sub
  refine ⟨?_,by omega⟩
  intro b hb
  obtain ⟨ba,_,no⟩ := (RowReplacement.neutral_iff ..).mp (sub hb)
  exact (mem_second ..).mpr ⟨ba,no,v,(mem_inN ..).mp (mem_inter.mp ha).2,
    (mem_outN ..).mp (mem_inter.mp hb).1⟩

/-- At the tight indegree floor d-2, attaining the smallest possible
side size forces identical full neutral sets throughout that side. -/
theorem identical_neutrals_at_minimum (g : RowReplacement.Regular A d)
    (order : Fintype.card V+1=3*d) {u v : V}
    (mass : d+4+(joint A u v).card≤(via A u v).card+(via A v u).card)
    (tight : (via A u v).card=4+(joint A u v).card)
    (floor : ∀ a∈via A u v, d≤(inN A a).card+2) :
    ∀ a∈via A u v, second A a=via A v u ∧ neutral A a=via A v u ∧ (inN A a).card+2=d := by
  intro a ha
  obtain ⟨seen,slack⟩ := intermediate_slack g order mass ha
  have lower := floor a ha
  have empty : neutral A a\via A v u=∅ := card_eq_zero.mp (by omega)
  have cover : neutral A a⊆via A v u := sdiff_eq_empty_iff_subset.mp empty
  have snd : second A a⊆neutral A a := by
    intro x hx
    obtain ⟨diff,no,m,am,mx⟩ := (mem_second ..).mp hx
    exact (RowReplacement.neutral_iff ..).mpr ⟨diff,g.triangle _ _ _ am mx,no⟩
  exact ⟨Subset.antisymm (snd.trans cover) seen,Subset.antisymm cover (seen.trans snd),by omega⟩

/-- A d-2 indegree floor on just one side rules out both of its two
smallest possible sizes. The old equal-rank four-vertex bound applies
inside the complement of the opposite side. -/
theorem six_on_floor_side (g : RowReplacement.Regular A d)
    (order : Fintype.card V+1=3*d) {u v : V}
    (mass : d+4+(joint A u v).card≤(via A u v).card+(via A v u).card)
    (floor : ∀ a∈via A u v, d≤(inN A a).card+2) :
    6+(joint A u v).card≤(via A u v).card := by
  let S := univ\via A v u
  have sub : via A u v⊆S := by
    intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
      ((RowReplacement.neutral_iff ..).mp (opposite_cross_neutral g ha h)).1 rfl⟩
  have rank (a : V) (ha : a∈via A u v) : (outN A a∩S).card=d := by
    have inc : outN A a⊆S := fun b hb => mem_sdiff.mpr ⟨mem_univ _,fun h =>
      ((RowReplacement.neutral_iff ..).mp (opposite_cross_neutral g ha h)).2.2 ((mem_outN ..).mp hb)⟩
    rw [inter_eq_left.mpr inc,g.degree]
  by_contra! small
  have one (a : V) (ha : a∈via A u v) : (neutral A a∩S).card≤1 := by
    have eq : neutral A a∩S=neutral A a\via A v u := by ext b; simp [S]
    rw [eq]
    have := (intermediate_slack g order mass ha).2
    have := floor a ha
    omega
  have four := rank_fibre_four g.digon g.triangle S (via A u v) sub one d rank
  have bound : (via A v u).card≤d := (card_le_card inter_subset_left).trans_eq (g.degree v)
  have tight : (via A u v).card=4+(joint A u v).card := by omega
  have equal := identical_neutrals_at_minimum g order mass tight floor
  have dom (a : V) (ha : a∈via A u v) (x : V) (hx : x∈S) (diff : x≠a) : A a x ∨ A x a := by
    by_contra! missing
    have h := (RowReplacement.neutral_iff a x).mpr ⟨diff,missing.2,missing.1⟩
    exact (mem_sdiff.mp hx).2 ((equal a ha).2.1 ▸ h)
  have forbid (a b : V) (ha : a∈via A u v) (hb : b∈via A u v) (ab : A a b) : False := by
    have drop := Tagged.rank_drop g.digon g.triangle (dom a ha) (sub hb) ab
    rw [rank a ha,rank b hb] at drop
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<(via A u v).card by omega)
  exact (dom a ha b (sub hb) ab.symm).elim (forbid a b ha hb) (forbid b a hb ha)

end CH.TriangleExtremal.OppositePaths

/-- info: 'CH.TriangleExtremal.OppositePaths.heavy_in_set_or_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleExtremal.OppositePaths.heavy_in_set_or_cut

/-- info: 'CH.TriangleExtremal.OppositePaths.six_on_floor_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleExtremal.OppositePaths.six_on_floor_side
