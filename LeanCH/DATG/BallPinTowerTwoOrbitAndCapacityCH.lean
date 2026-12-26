import LeanCH.DATG.ReverseGeodesicWidthAndQuiverCH
import LeanCH.DATG.NonAbelianCayleyHodgeTutte

/-! # Two-sided rooted cuts, homogeneous games and return potentials -/

open Finset

namespace DATG.Capstone

namespace BallPin

open MoserExcess
open scoped Classical
noncomputable section

variable {n q j k r s : ℕ} {D : OrientedDigraph n} {x : Fin n}
  {w : Fin n → ℝ} {A : Finset (Fin n)}

/-- Closed balls for the rooted-cut convention. The second index k stands
for a forbidden positive reverse ball of radius k+1. -/
def Pinned (D : OrientedDigraph n) (x : Fin n) (j k : ℕ) (A : Finset (Fin n)) :=
  intertwinerBall D x j ⊆ A ∧
  ∀ y ∈ A, y ∈ intertwinerBall (binaryReverse D) x (k+1) → y = x

def family (D : OrientedDigraph n) (x : Fin n) (j k : ℕ) :=
  univ.filter (Pinned D x j k)

def level (D : OrientedDigraph n) (w : Fin n → ℝ) (x : Fin n) (j k : ℕ) :=
  if h : (family D x j k).Nonempty then
    (family D x j k).inf' h (cost D w) else 0

private lemma mono (D : OrientedDigraph n) (x : Fin n) (h : j ≤ k) :
    intertwinerBall D x j ⊆ intertwinerBall D x k := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (fun _ ha => mem_union_left _ ha)

private lemma root (D : OrientedDigraph n) (x : Fin n) (k : ℕ) :
    x ∈ intertwinerBall D x k := mono D x (Nat.zero_le k) (by simp [intertwinerBall])

private lemma forward (D : OrientedDigraph n) {y : Fin n}
    (hy : y ∈ intertwinerBall D x j) : ∃ t ≤ j, D.hasWalk t x y := by
  induction j generalizing y with
  | zero => exact ⟨0,le_rfl,(mem_singleton.mp hy).symm⟩
  | succ j ih =>
    rcases mem_union.mp hy with h | h
    · obtain ⟨t,ht,a⟩ := ih h
      exact ⟨t,by omega,a⟩
    obtain ⟨u,hu,e⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,a⟩ := ih hu
    exact ⟨t+1,by omega,binaryWalkAppend a
      (show D.hasWalk 1 u y from ⟨y,(mem_filter.mp e).2,rfl⟩)⟩

private lemma backward (D : OrientedDigraph n) {y : Fin n}
    (hy : y ∈ intertwinerBall (binaryReverse D) x j) : ∃ t ≤ j, D.hasWalk t y x := by
  induction j generalizing y with
  | zero => exact ⟨0,le_rfl,mem_singleton.mp hy⟩
  | succ j ih =>
    rcases mem_union.mp hy with h | h
    · obtain ⟨t,ht,a⟩ := ih h
      exact ⟨t,by omega,a⟩
    obtain ⟨u,hu,e⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,a⟩ := ih hu
    exact ⟨t+1,by omega,u,(mem_filter.mp e).2,a⟩

theorem feasible (hf : ¬ D.hasDirectedCycleLe q) (h : j+k+1 ≤ q) (x : Fin n) :
    Pinned D x j k (intertwinerBall D x j) := by
  refine ⟨Subset.rfl,fun y hy h' => ?_⟩
  obtain ⟨a,ha,w₁⟩ := forward D hy
  obtain ⟨b,hb,w₂⟩ := backward D h'
  by_cases hz : a = 0
  · subst a; exact (show x = y from w₁).symm
  exact (hf ⟨a+b,by omega,by omega,x,binaryWalkAppend w₁ w₂⟩).elim

private lemma member : A ∈ family D x j k ↔ Pinned D x j k A := by simp [family]

theorem level_le (w : Fin n → ℝ) (ha : Pinned D x j k A) :
    level D w x j k ≤ cost D w A := by
  rw [level,dite_eq_left (show (family D x j k).Nonempty from ⟨A,member.mpr ha⟩)]
  exact inf'_le _ (member.mpr ha)

theorem attained (hf : ¬ D.hasDirectedCycleLe q) (h : j+k+1 ≤ q)
    (w : Fin n → ℝ) (x : Fin n) : ∃ A, Pinned D x j k A ∧ level D w x j k = cost D w A := by
  have he : (family D x j k).Nonempty := ⟨_,member.mpr (feasible hf h x)⟩
  rw [level,dite_eq_left he]
  obtain ⟨B,hB,e⟩ := exists_mem_eq_inf' he (cost D w)
  exact ⟨B,member.mp hB,e⟩

theorem level_mono (hf : ¬ D.hasDirectedCycleLe q) (h : r+s+1 ≤ q)
    (a : j ≤ r) (b : k ≤ s) (w : Fin n → ℝ) (x : Fin n) :
    level D w x j k ≤ level D w x r s := by
  obtain ⟨B,hB,e⟩ := attained hf h w x
  exact (level_le w (A := B) ⟨(mono D x a).trans hB.1,
    fun y hy hz => hB.2 y hy (mono _ _ (Nat.succ_le_succ b) hz)⟩).trans_eq e.symm

theorem supermodular (hf : ¬ D.hasDirectedCycleLe q) (h : r+s+1 ≤ q)
    (a : j ≤ r) (b : k ≤ s) (hw : ∀ y, 0 ≤ w y) (x : Fin n) :
    level D w x j s + level D w x r k ≤ level D w x j k + level D w x r s := by
  obtain ⟨B,hB,eB⟩ := attained hf (by omega : j+k+1 ≤ q) w x
  obtain ⟨C,hC,eC⟩ := attained hf h w x
  have hi : Pinned D x j s (B ∩ C) :=
    ⟨subset_inter hB.1 ((mono D x a).trans hC.1),fun y hy => hC.2 y (mem_inter.mp hy).2⟩
  have hu : Pinned D x r k (B ∪ C) := by
    refine ⟨hC.1.trans subset_union_right,fun y hy hz => ?_⟩
    rcases mem_union.mp hy with hy | hy
    · exact hB.2 _ hy hz
    exact hC.2 _ hy (mono _ _ (Nat.succ_le_succ b) hz)
  rw [eB,eC,add_comm (level D w x j s)]
  exact (add_le_add (level_le w hu) (level_le w hi)).trans (cost_submodular D hw B C)

def exterior (D : OrientedDigraph n) (x : Fin n) (A : Finset (Fin n)) :=
  insert x (expansion D A)ᶜ

private lemma grows (ha : Pinned D x j k A) :
    intertwinerBall D x (j+1) ⊆ expansion D A := by
  intro y hy
  rcases mem_union.mp hy with h | h
  · exact mem_union_left _ (ha.1 h)
  obtain ⟨z,hz,e⟩ := mem_biUnion.mp h
  exact mem_union_right _ (mem_biUnion.mpr ⟨z,ha.1 hz,e⟩)

theorem exterior_pinned (hf : ¬ D.hasDirectedCycleLe q) (hk : k+1 ≤ q) (ha : Pinned D x j k A) :
    Pinned (binaryReverse D) x k j (exterior D x A) := by
  constructor
  · intro y hy
    apply mem_insert.mpr
    by_cases e : y = x
    · exact Or.inl e
    right
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with h | h
    · exact e (ha.2 _ h (mem_union_left _ hy))
    obtain ⟨z,hz,ez⟩ := mem_biUnion.mp h
    have eq := ha.2 z hz (mem_union_right _ (mem_biUnion.mpr
      ⟨y,hy,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ez).2⟩⟩))
    subst z
    obtain ⟨t,ht,w⟩ := backward D hy
    exact hf ⟨t+1,by omega,by omega,x,y,(mem_filter.mp ez).2,w⟩
  · intro y hy hz
    exact (mem_insert.mp hy).resolve_right fun h => mem_compl.mp h (grows ha hz)

theorem boundary_reverse (ha : Pinned D x j k A) :
    boundary (binaryReverse D) (exterior D x A) ⊆ boundary D A := by
  intro y hy
  obtain ⟨he,hn⟩ := mem_sdiff.mp hy
  have e := not_or.mp (mt mem_insert.mpr hn)
  refine mem_sdiff.mpr ⟨of_not_not (fun h => e.2 (mem_compl.mpr h)),fun h => ?_⟩
  obtain ⟨z,hz,ez⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_left hn)
  have a : D.adj y z = true := (mem_filter.mp ez).2
  rcases mem_insert.mp hz with rfl | hx
  · exact e.1 (ha.2 y h (mem_union_right _ (mem_biUnion.mpr
      ⟨_,root _ _ _,mem_filter.mpr ⟨mem_univ _,a⟩⟩)))
  exact mem_compl.mp hx (mem_union_right _ (mem_biUnion.mpr
    ⟨y,h,mem_filter.mpr ⟨mem_univ _,a⟩⟩))

private lemma reverse_le (hf : ¬ D.hasDirectedCycleLe q) (h : j+k+1 ≤ q)
    (hw : ∀ y, 0 ≤ w y) (x : Fin n) :
    level (binaryReverse D) w x k j ≤ level D w x j k := by
  obtain ⟨B,hB,e⟩ := attained hf h w x
  rw [e]
  exact (level_le w (exterior_pinned hf (by omega) hB)).trans
    (sum_le_sum_of_subset_of_nonneg (boundary_reverse hB) (fun y _ _ => hw y))

theorem duality (hf : ¬ D.hasDirectedCycleLe q) (h : j+k+1 ≤ q)
    (hw : ∀ y, 0 ≤ w y) (x : Fin n) :
    level D w x j k = level (binaryReverse D) w x k j :=
  le_antisymm (reverse_le (binaryReverse_qfree hf) (by omega : k+j+1 ≤ q) hw x)
    (reverse_le hf h hw x)

private lemma corner_iff : Pinned D x 0 0 A ↔ Admissible D x A := by
  have e : intertwinerBall (binaryReverse D) x 1 = insert x (D.inNbrs x) := by
    simp [intertwinerBall,OrientedDigraph.inNbrs,OrientedDigraph.outNbrs,binaryReverse]
  unfold Pinned
  rw [e]
  simp only [intertwinerBall,singleton_subset_iff,Admissible,disjoint_left,mem_insert]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,fun y hy hy' => ?_⟩
    have eq := b y hy (Or.inr hy')
    subst y
    simp [OrientedDigraph.inNbrs,D.irrefl] at hy'
  · rintro ⟨a,b⟩
    exact ⟨a,fun y hy h => h.resolve_right (b hy)⟩

theorem corner (D : OrientedDigraph n) (w : Fin n → ℝ) (x : Fin n) :
    level D w x 0 0 = κ D w x := by
  have h : Pinned D x 0 0 (K D w x) := corner_iff.mpr (K_admissible _ _ _)
  refine le_antisymm (level_le w h) ?_
  rw [level,dite_eq_left (show (family D x 0 0).Nonempty from ⟨_,member.mpr h⟩)]
  exact le_inf' _ _ fun B hb => κ_min w (corner_iff.mp (member.mp hb))

theorem complement_duality (hw : ∀ y, 0 ≤ w y) (D : OrientedDigraph n) (x : Fin n) :
    κ D w x = κ (binaryReverse D) w x := by
  have hf : ¬ D.hasDirectedCycleLe 1 := by
    rintro ⟨a,ha,hb,y,hy⟩
    obtain rfl : a = 1 := by omega
    obtain ⟨z,e,t⟩ := hy
    change z = y at t
    subst z
    simp [D.irrefl] at e
  rw [← corner,← corner]
  exact duality hf le_rfl hw x

/-- The intersection of the two pins, with the root removed. -/
def position (D : OrientedDigraph n) (x : Fin n) (j k : ℕ) :=
  (intertwinerBall D x (j+1) ∩ intertwinerBall (binaryReverse D) x (k+1)).erase x

theorem position_forced (ha : Pinned D x j k A) :
    position D x j k ⊆ boundary D A := by
  intro y hy
  obtain ⟨ne,h⟩ := mem_erase.mp hy
  obtain ⟨a,b⟩ := mem_inter.mp h
  exact mem_sdiff.mpr ⟨grows ha a,fun h' => ne (ha.2 y h' b)⟩

private lemma position_cost (hf : ¬ D.hasDirectedCycleLe q) (h : j+k+1 ≤ q)
    (hw : ∀ y, 0 ≤ w y) (x : Fin n) :
    mass w (position D x j k) ≤ level D w x j k := by
  obtain ⟨B,hB,e⟩ := attained hf h w x
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (position_forced hB) fun y _ _ => hw y

def point (y z : Fin n) : ℝ := if z = y then 1 else 0

private lemma atomic (B : Finset (Fin n)) (y) :
    mass (point y) B = if y ∈ B then 1 else 0 := by simp [mass,point]

theorem level_point (hf : ¬ D.hasDirectedCycleLe q) (h : j+k+1 ≤ q) (x y : Fin n) :
    level D (point y) x j k = mass (point y) (position D x j k) := by
  have hp (z) : 0 ≤ point y z := by unfold point; split <;> simp
  refine le_antisymm ?_ (position_cost hf h hp x)
  have upper (E : OrientedDigraph n) (he : ¬ E.hasDirectedCycleLe q)
      (a b : ℕ) (hab : a+b+1 ≤ q) :
      level E (point y) x a b ≤ if y ∈ (intertwinerBall E x (a+1)).erase x then 1 else 0 := by
    have sub : boundary E (intertwinerBall E x a) ⊆ (intertwinerBall E x (a+1)).erase x := by
      intro z hz
      obtain ⟨u,v⟩ := mem_sdiff.mp hz
      exact mem_erase.mpr ⟨fun e => v (e.symm ▸ root _ _ _),u⟩
    rw [← atomic]
    exact (level_le _ (feasible he hab x)).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hp z))
  have a := upper D hf j k h
  have b := (duality hf h hp x).trans_le (upper _ (binaryReverse_qfree hf) k j (by omega))
  rw [atomic]
  simp only [position, mem_erase, mem_inter] at a b ⊢
  split_ifs at * <;> grind

/-- With last = true replace the final pin by the entire incoming row. -/
def count (q : ℕ) (last : Bool) := if last then q-2 else q-1

def test (D : OrientedDigraph n) (q : ℕ) (last : Bool) (w : Fin n → ℝ) (x : Fin n) :=
  (∑ i ∈ range (count q last), level D w x (i+1) (q-i-2)) +
    (if last then mass w (D.inNbrs x) else 0) - (q-1 : ℝ) * degreeMass D w x

def kernel (D : OrientedDigraph n) (q : ℕ) (last : Bool) (x y : Fin n) : ℝ :=
  (∑ i ∈ range (count q last), if y ∈ position D x (i+1) (q-i-2) then (1 : ℝ) else 0) +
    (if last then (if y ∈ D.inNbrs x then 1 else 0) else 0) -
      (q-1 : ℝ) * (if y ∈ D.outNbrs x then 1 else 0)

def average (D : OrientedDigraph n) (q : ℕ) (last : Bool) (p w : Fin n → ℝ) :=
  ∑ x, p x * test D q last w x

def column (D : OrientedDigraph n) (q : ℕ) (last : Bool) (p : Fin n → ℝ) (y : Fin n) :=
  ∑ x, p x * kernel D q last x y

variable {last : Bool} {p : Fin n → ℝ}

private lemma index_bound {i : ℕ} (hi : i ∈ range (count q last)) :
    i+1+(q-i-2)+1 ≤ q := by
  simp only [count,mem_range] at hi
  split at hi <;> omega

theorem average_point (hf : ¬ D.hasDirectedCycleLe q) (last : Bool) (p : Fin n → ℝ) (y) :
    average D q last p (point y) = column D q last p y := by
  refine sum_congr rfl fun x _ => congrArg (p x * ·) ?_
  unfold test kernel degreeMass
  rw [sum_congr rfl (fun i hi => (level_point hf (index_bound hi) x y).trans (atomic _ y)),
    atomic,atomic]

private lemma indicator_sum (w : Fin n → ℝ) (B : Finset (Fin n)) :
    (∑ y, w y * (if y ∈ B then 1 else 0)) = mass w B := by
  simp [mass,mul_ite]

theorem kernel_lower (hf : ¬ D.hasDirectedCycleLe q) (hw : ∀ y, 0 ≤ w y)
    (last : Bool) (x : Fin n) :
    ∑ y, w y * kernel D q last x y ≤ test D q last w x := by
  simp only [kernel, test, degreeMass, mul_sub, mul_add, sum_sub_distrib,
    sum_add_distrib, mul_sum]
  rw [sum_comm]
  have eq (c : ℝ) (B : Finset (Fin n)) :
      (∑ y, w y * (c * (if y ∈ B then 1 else 0))) = c * mass w B := by
    simp_rw [mul_left_comm (w _) c]
    rw [← mul_sum, indicator_sum]
  rw [eq]
  refine sub_le_sub ?_ le_rfl
  apply add_le_add
  · exact sum_le_sum fun i hi => (indicator_sum w _).trans_le
      (position_cost hf (index_bound hi) hw x)
  · cases last <;> simp [mass]

theorem average_lower (hf : ¬ D.hasDirectedCycleLe q) (hp : PathProbability p)
    (hw : ∀ y, 0 ≤ w y) (last : Bool) :
    ∑ y, w y * column D q last p y ≤ average D q last p w := by
  simp only [column,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  simp_rw [mul_left_comm (w _) (p x)]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (kernel_lower hf hw last x) (hp.1 x)

private lemma continuousLevel (D : OrientedDigraph n) (x : Fin n) (j k : ℕ) :
    Continuous (fun w => level D w x j k) := by
  by_cases h : (family D x j k).Nonempty
  · simp only [level,dite_eq_left h]
    apply Continuous.finset_inf'_apply (f := fun A w => cost D w A) h
    intro B _
    unfold cost mass
    fun_prop
  simp [level,h,continuous_const]

private lemma continuousAverage (D : OrientedDigraph n) (q : ℕ) (last : Bool)
    (p : Fin n → ℝ) : Continuous (average D q last p) := by
  unfold average test degreeMass mass
  cases last <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    apply continuous_finsetSum <;> intro x _ <;>
    apply Continuous.mul continuous_const <;> apply Continuous.sub <;>
    first | apply Continuous.add | fun_prop
  all_goals first | fun_prop | exact continuous_finsetSum _ fun i _ => continuousLevel _ _ _ _

/-- Finite version of (27), including strict positivity in the infimum.
Both sides use the same fixed row law. -/
theorem worst_cost (hf : ¬ D.hasDirectedCycleLe q) (hp : PathProbability p)
    (last : Bool) (hn : 0 < n) :
    sInf {t : ℝ | ∃ w, PathProbability w ∧ (∀ z, 0 < w z) ∧ average D q last p w = t} =
      univ.inf' (univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩) (column D q last p) := by
  let S := {t : ℝ | ∃ w, PathProbability w ∧ (∀ z, 0 < w z) ∧ average D q last p w = t}
  let ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨y,_,e⟩ := exists_mem_eq_inf' ne (column D q last p)
  rw [e]
  have lower : ∀ t ∈ S, column D q last p y ≤ t := by
    rintro _ ⟨w,hw,_,rfl⟩
    refine le_trans ?_ (average_lower hf hp hw.1 last)
    calc
      _ = ∑ z, w z * column D q last p y := by rw [← sum_mul,hw.2,one_mul]
      _ ≤ _ := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
        (e.symm.trans_le (inf'_le _ hz)) (hw.1 z)
  let mix (a : ℝ) (z : Fin n) := (1-a)*point y z + a/n
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have valid (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) 1) : average D q last p (mix a) ∈ S := by
    have m (z) : 0 < mix a z := by
      have hz : 0 ≤ point y z := by unfold point; split <;> simp
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) hz) (div_pos ha.1 pos)
    refine ⟨_,⟨fun z => (m z).le,?_⟩,m,rfl⟩
    simp only [mix,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_div_cancel₀ _ pos.ne']
    simp [point]
  apply le_antisymm
  · have cont : Continuous (fun a => average D q last p (mix a)) :=
      (continuousAverage D q last p).comp (by unfold mix; fun_prop)
    have cl : closure (Set.Ioc (0 : ℝ) 1) ⊆ {a | sInf S ≤ average D q last p (mix a)} :=
      closure_minimal (fun a ha => csInf_le ⟨_,lower⟩ (valid a ha))
        (isClosed_le continuous_const cont)
    rw [closure_Ioc zero_ne_one] at cl
    have hh : sInf S ≤ average D q last p (mix 0) := cl (Set.left_mem_Icc.mpr zero_le_one)
    rwa [show mix 0 = point y from by funext z; simp [mix], average_point hf] at hh
  exact le_csInf ⟨_,valid 1 ⟨zero_lt_one,le_rfl⟩⟩ lower

private lemma shells (hf : ¬ D.hasDirectedCycleLe q) (hr : r+1 ≤ q)
    (w : Fin n → ℝ) (x : Fin n) :
    w x + degreeMass D w x + ∑ i ∈ range r, level D w x (i+1) (q-i-2) ≤
      mass w (intertwinerBall D x (r+1)) := by
  induction r with
  | zero =>
    have a : x ∉ D.outNbrs x := by simp [OrientedDigraph.outNbrs,D.irrefl]
    simp [mass,degreeMass,intertwinerBall,sum_insert a]
  | succ r ih =>
    have e := level_le w (feasible hf (by omega : r+1+(q-r-2)+1 ≤ q) x)
    have eq : cost D w (intertwinerBall D x (r+1)) =
        mass w (intertwinerBall D x (r+1+1)) - mass w (intertwinerBall D x (r+1)) :=
      sum_sdiff_eq_sub (f := w) (show intertwinerBall D x (r+1) ⊆
        expansion D (intertwinerBall D x (r+1)) from subset_union_left)
    rw [sum_range_succ]
    linarith only [ih (by omega), e, eq]

theorem shell_budget (hf : ¬ D.hasDirectedCycleLe q) (hq : 2 ≤ q)
    (hw : ∀ y, 0 ≤ w y) (last : Bool) (x : Fin n) :
    binaryRowScore q D w x + test D q last w x ≤ ∑ y, w y := by
  let r := count q last
  have hr : r+1 ≤ q := by unfold r count; split <;> omega
  let T := intertwinerBall D x (r+1)
  have cap : mass w T + (if last then mass w (D.inNbrs x) else 0) ≤ ∑ y, w y := by
    cases last with
    | false =>
      rw [ite_eq_right (by decide : ¬ false = true), add_zero]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hw y)
    | true =>
      have d : Disjoint T (D.inNbrs x) := by
        refine disjoint_left.mpr fun y hy he => ?_
        obtain ⟨t,ht,u⟩ := forward D hy
        have hh : r = q - 2 := rfl
        exact hf ⟨t+1,by omega,by omega,x,binaryWalkAppend u
          (show D.hasWalk 1 y x from ⟨x,(mem_filter.mp he).2,rfl⟩)⟩
      simp only [ite_true,mass,← sum_union d]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hw y)
  have a := shells hf hr w x
  change w x + (q : ℝ)*degreeMass D w x + _ ≤ _
  unfold test
  unfold T r at cap
  unfold r at a
  linarith only [a,cap]

/-- The fixed column inequalities in (27) imply weighted CH. No action or
regularity of the graph, row law or input is assumed. -/
theorem weightedCH (hf : ¬ D.hasDirectedCycleLe q) (hq : 2 ≤ q)
    (hp : PathProbability p) (hc : ∀ y, 0 ≤ column D q last p y) : WeightedBinaryCH q D := by
  intro w hw
  obtain ⟨x,hx⟩ := binary_average_witness hp.1 hp.2 (binaryRowScore q D w)
  have lb : 0 ≤ average D q last p w :=
    (sum_nonneg fun y _ => mul_nonneg (hw y) (hc y)).trans (average_lower hf hp hw last)
  have ub : ∑ y, p y * (binaryRowScore q D w y + test D q last w y) ≤
      ∑ y, p y * (∑ z, w z) :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (shell_budget hf hq hw last y) (hp.1 y)
  simp only [mul_add,sum_add_distrib,← sum_mul,hp.2,one_mul] at ub
  unfold average at lb
  exact ⟨x,hx.trans (by linarith only [lb,ub])⟩

/-- At positive prices, the exterior is a minimizing cut with the very
same boundary. Taking the exterior again recovers the original shore. -/
theorem optimal_exterior (hf : ¬ D.hasDirectedCycleLe q) (h : j+k+1 ≤ q)
    (hw : ∀ y, 0 < w y) (ha : Pinned D x j k A) (he : level D w x j k = cost D w A) :
    let B := exterior D x A
    Pinned (binaryReverse D) x k j B ∧
    level (binaryReverse D) w x k j = cost (binaryReverse D) w B ∧
    boundary (binaryReverse D) B = boundary D A ∧ exterior (binaryReverse D) x B = A := by
  let B := exterior D x A
  have hb : Pinned (binaryReverse D) x k j B := exterior_pinned hf (by omega) ha
  have eq : level (binaryReverse D) w x k j = cost D w A :=
    (duality hf h (fun y => (hw y).le) x).symm.trans he
  have sub : boundary (binaryReverse D) B ⊆ boundary D A := boundary_reverse ha
  have c : cost (binaryReverse D) w B = cost D w A :=
    le_antisymm (sum_le_sum_of_subset_of_nonneg sub fun y _ _ => (hw y).le)
      (eq.symm.trans_le (level_le w hb))
  have d : boundary (binaryReverse D) B = boundary D A := by
    apply Subset.antisymm sub
    intro y hy
    by_contra ny
    have pos := sum_pos (s := boundary D A \ boundary (binaryReverse D) B)
      (fun i _ => hw i) ⟨y,mem_sdiff.mpr ⟨hy,ny⟩⟩
    rw [sum_sdiff_eq_sub sub] at pos
    exact pos.ne (sub_eq_zero.mpr c.symm).symm
  refine ⟨hb,eq.trans c.symm,d,?_⟩
  ext y
  by_cases e : y = x
  · subst y
    exact iff_of_true (mem_insert_self _ _) (ha.1 (root _ _ _))
  have union_eq (E : OrientedDigraph n) (T : Finset (Fin n)) :
      expansion E T = T ∪ boundary E T :=
    (union_sdiff_of_subset (show T ⊆ expansion E T from subset_union_left)).symm
  change y ∈ insert x (expansion (binaryReverse D) B)ᶜ ↔ y ∈ A
  rw [union_eq,d]
  have b : y ∈ B ↔ y ∉ expansion D A := by simp [B,exterior,e]
  have sub' : y ∈ A → y ∈ expansion D A := fun m => mem_union_left _ m
  simp only [mem_insert,e,false_or,mem_compl,mem_union,b,boundary,mem_sdiff]
  tauto

/-- Intersection and union preserve optimality as the lower pin grows
and the forbidden pin shrinks. This gives the nested extremal cuts. -/
theorem uncross (hw : ∀ y, 0 ≤ w y) {B : Finset (Fin n)}
    (a : j ≤ r) (b : s ≤ k) (ha : Pinned D x j k A) (hb : Pinned D x r s B)
    (e : level D w x j k = cost D w A) (f : level D w x r s = cost D w B) :
    (Pinned D x j k (A ∩ B) ∧ level D w x j k = cost D w (A ∩ B)) ∧
    (Pinned D x r s (A ∪ B) ∧ level D w x r s = cost D w (A ∪ B)) := by
  have hi : Pinned D x j k (A ∩ B) :=
    ⟨subset_inter ha.1 ((mono D x a).trans hb.1),fun y hy => ha.2 y (mem_inter.mp hy).1⟩
  have hu : Pinned D x r s (A ∪ B) := by
    refine ⟨hb.1.trans subset_union_right,fun y hy hz => ?_⟩
    rcases mem_union.mp hy with h | h
    · exact ha.2 _ h (mono _ _ (Nat.succ_le_succ b) hz)
    exact hb.2 _ h hz
  have m := cost_submodular D hw A B
  have i := level_le w hi
  have u := level_le w hu
  exact ⟨⟨hi,by linarith only [e,f,m,i,u]⟩,⟨hu,by linarith only [e,f,m,i,u]⟩⟩

/-- A forced position on the top diagonal represents actual paths of
the exact indicated lengths. -/
theorem exact_return (hf : ¬ D.hasDirectedCycleLe q) (h : j+k+1 = q)
    {y : Fin n} (hy : y ∈ position D x j k) :
    D.hasWalk (j+1) x y ∧ D.hasWalk (k+1) y x := by
  obtain ⟨ne,hm⟩ := mem_erase.mp hy
  obtain ⟨a,ha,p⟩ := forward D (mem_inter.mp hm).1
  obtain ⟨b,hb,r⟩ := backward D (mem_inter.mp hm).2
  have hp : a ≠ 0 := by rintro rfl; exact ne (show x = y from p).symm
  have l : ¬ a+b ≤ q := fun hl => hf ⟨a+b,by omega,hl,x,binaryWalkAppend p r⟩
  rw [show j+1 = a by omega,show k+1 = b by omega]
  exact ⟨p,r⟩

/-- Both extremal shores exist, even when some prices vanish. -/
theorem extrema (hf : ¬ D.hasDirectedCycleLe q) (h : j+k+1 ≤ q)
    (hw : ∀ y, 0 ≤ w y) (x : Fin n) :
    ∃ L U, (Pinned D x j k L ∧ level D w x j k = cost D w L) ∧
      (Pinned D x j k U ∧ level D w x j k = cost D w U) ∧
      ∀ B, Pinned D x j k B → level D w x j k = cost D w B → L ⊆ B ∧ B ⊆ U := by
  let F := (family D x j k).filter fun B => level D w x j k = cost D w B
  have mf (B) : B ∈ F ↔ Pinned D x j k B ∧ level D w x j k = cost D w B :=
    by simp only [F,mem_filter,member]
  obtain ⟨A,a,e⟩ := attained hf h w x
  have ne : F.Nonempty := ⟨A,(mf A).mpr ⟨a,e⟩⟩
  obtain ⟨L,l,minL⟩ := exists_min_image F card ne
  obtain ⟨U,u,maxU⟩ := exists_max_image F card ne
  obtain ⟨lp,le⟩ := (mf L).mp l
  obtain ⟨up,ue⟩ := (mf U).mp u
  refine ⟨L,U,⟨lp,le⟩,⟨up,ue⟩,fun B b f => ?_⟩
  have i := (uncross hw le_rfl le_rfl lp b le f).1
  have v := (uncross hw le_rfl le_rfl up b ue f).2
  have hL : L ∩ B = L := eq_of_subset_of_card_le inter_subset_left (minL _ ((mf _).mpr i))
  have hU : U = U ∪ B := eq_of_subset_of_card_le subset_union_left (maxU _ ((mf _).mpr v))
  constructor
  · exact (show L ⊆ L ∩ B from hL.symm.subset).trans inter_subset_right
  · exact (show B ⊆ U ∪ B from subset_union_right).trans hU.symm.subset

end
end BallPin
end DATG.Capstone

namespace DATG.Capstone

/-! ## Growth with two vertex orbits

Work on the group, keeping stabilizers out of every positive walk set.
The period argument only uses commutativity after projection of the two
cross masks. Internal masks can lie in any finite group. -/

namespace TwoOrbit

open scoped Classical
noncomputable section

variable {G : Type*} [Group G]
variable {n q : ℕ} {D : OrientedDigraph n}

/-- A graph action, with the multiplication convention acting on the left. -/
structure Action (G : Type*) [Group G] (D : OrientedDigraph n) where
  perm : G →* Equiv.Perm (Fin n)
  preserves : ∀ g i j, D.adj (perm g i) (perm g j) = D.adj i j

variable (σ : Action G D)

def mask [Fintype G] (x y : Fin n) : Finset G := univ.filter fun g => D.adj x (σ.perm g y) = true

def fixed [Fintype G] (x : Fin n) : Finset G := univ.filter fun g => σ.perm g x = x

private def cheap (x : Fin n) (t : ℕ) (U : Finset G) : Prop :=
  ∀ g ∈ U, ∃ k, 1 ≤ k ∧ k ≤ t ∧ D.hasWalk k x (σ.perm g x)

private def grow (U V : Finset G) := V ∪ mulFinset U V
private def joinPos (U V : Finset G) := U ∪ grow U V

private lemma prod_mem {U V : Finset G} {g : G} :
    g ∈ mulFinset U V ↔ ∃ u ∈ U, ∃ v ∈ V, u * v = g := by
  simp only [mulFinset, mem_biUnion, mem_image]

variable {σ} {x y : Fin n} {s t : ℕ} {U V : Finset G}

private lemma maskCheap [Fintype G] (σ : Action G D) (x : Fin n) : cheap σ x 1 (mask σ x x) := by
  intro g hg
  exact ⟨1, le_rfl, le_rfl, _, (mem_filter.mp hg).2, rfl⟩

private lemma concatenate {g h : G} (a : D.hasWalk s x (σ.perm g y))
    (b : D.hasWalk t y (σ.perm h x)) :
    D.hasWalk (s+t) x (σ.perm (g*h) x) := by
  rw [map_mul]
  exact binaryWalkAppend a (binaryWalkMap (D := D) (E := D) (σ.perm g)
    (fun i j e => (σ.preserves g i j).trans e) b)

private lemma crossCheap [Fintype G] (σ : Action G D) (x y : Fin n) :
    cheap σ x 2 (mulFinset (mask σ x y) (mask σ y x)) := by
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := prod_mem.mp hg
  exact ⟨2, by decide, le_rfl, concatenate (σ := σ) (y := y) (g := a) (h := b)
    (s := 1) (t := 1) ⟨_, (mem_filter.mp ha).2, rfl⟩ ⟨_, (mem_filter.mp hb).2, rfl⟩⟩

private lemma cheap.mono (a : cheap σ x s U) (h : s ≤ t) : cheap σ x t U := by
  intro g hg
  obtain ⟨i, hi, hle, hw⟩ := a g hg
  exact ⟨i, hi, hle.trans h, hw⟩

private lemma cheap.union (a : cheap σ x s U) (b : cheap σ x s V) : cheap σ x s (U ∪ V) := by
  intro g hg
  exact (mem_union.mp hg).elim (a g) (b g)

private lemma cheap.prod (a : cheap σ x s U) (b : cheap σ x t V) :
    cheap σ x (s+t) (mulFinset U V) := by
  intro g hg
  obtain ⟨u, hu, v, hv, rfl⟩ := prod_mem.mp hg
  obtain ⟨i, hi, his, hw⟩ := a u hu
  obtain ⟨j, hj, hjt, hw'⟩ := b v hv
  exact ⟨i+j, by omega, by omega, concatenate hw hw'⟩

private lemma cheap.join (a : cheap σ x s U) (b : cheap σ x t V) :
    cheap σ x (s+t) (joinPos U V) :=
  (a.mono (by omega)).union ((b.mono (by omega)).union (a.prod b))

private lemma cheap.misses (a : cheap σ x s U) (hf : ¬ D.hasDirectedCycleLe q) (hs : s ≤ q)
    (g : G) (hg : g ∈ U) : σ.perm g x ≠ x := by
  obtain ⟨i, hi, his, hw⟩ := a g hg
  intro e
  rw [e] at hw
  exact hf ⟨_, hi, his.trans hs, x, hw⟩

private lemma cheap.fit [Fintype G] (a : cheap σ x s U) (hf : ¬ D.hasDirectedCycleLe q) (hs : s ≤ q) :
    (fixed σ x).card + U.card ≤ Fintype.card G := by
  have hd : Disjoint (fixed σ x) U :=
    disjoint_left.mpr fun g hg hu => a.misses hf hs g hu (mem_filter.mp hg).2
  rw [← card_union_of_disjoint hd]
  exact card_le_univ _

private lemma cheap.excludes (a : cheap σ x s U) (hf : ¬ D.hasDirectedCycleLe q) (hs : s ≤ q) :
    1 ∉ U := fun h => a.misses hf hs _ h (by simp)

private lemma expansion (a : cheap σ x s U) (b : cheap σ x t V)
    (hf : ¬ D.hasDirectedCycleLe q) (hs : s+t ≤ q) :
    U.card + V.card ≤ (joinPos U V).card := by
  have hu := a.excludes hf (by omega)
  have hv := b.excludes hf (by omega)
  have hp := (a.prod b).excludes hf hs
  have h := kemperman_wehn_unique_rep (insert 1 U) (insert 1 V)
    (insert_nonempty _ _) (insert_nonempty _ _) 1 (by
      refine ⟨(1,1), by simp, ?_⟩
      rintro ⟨u,v⟩ ⟨hu',hv',e⟩
      change u * v = 1 at e
      rcases mem_insert.mp hu' with h|h
      · change u = 1 at h
        subst u
        simp_all only [one_mul]
      rcases mem_insert.mp hv' with k|k
      · change v = 1 at k
        subst v
        simp_all only [mul_one]
      exact (hp (prod_mem.mpr ⟨u,h,v,k,e⟩)).elim)
  have sub : mulFinset (insert 1 U) (insert 1 V) ⊆ insert 1 (joinPos U V) := by
    intro g hg
    obtain ⟨u, h, v, k, rfl⟩ := prod_mem.mp hg
    rcases mem_insert.mp h with rfl | h <;> rcases mem_insert.mp k with rfl | k
    · simp
    · simp [joinPos, grow, k]
    · simp [joinPos, grow, h]
    · exact mem_insert_of_mem (mem_union_right _ (mem_union_right _
        (prod_mem.mpr ⟨_, h, _, k, rfl⟩)))
  rw [card_insert_of_notMem hu, card_insert_of_notMem hv] at h
  have h' := card_le_card sub
  have h'' := card_insert_le 1 (joinPos U V)
  omega

private def layers (U : Finset G) : ℕ → Finset G
  | 0 => ∅
  | k+1 => joinPos U (layers U k)

private lemma layerCheap (a : cheap σ x s U) (k : ℕ) : cheap σ x (k*s) (layers U k) := by
  induction k with
  | zero => simp [layers, cheap]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, layers]
    exact a.join ih

private lemma layerGrowth (a : cheap σ x s U) (hf : ¬ D.hasDirectedCycleLe q)
    (k : ℕ) (hk : k*s ≤ q) : k*U.card ≤ (layers U k).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at hk ⊢
    rw [layers]
    have h := expansion a (layerCheap a k) hf (by omega)
    specialize ih (by omega)
    omega

private def turns (A B : Finset G) := joinPos A A ∪ B

private lemma gain {A B J : Finset G} (a : cheap σ x 1 A)
    (j : cheap σ x t J) (b : B ⊆ J) (ht : 1 ≤ t)
    (hf : ¬ D.hasDirectedCycleLe q) (hle : 1+t ≤ q) :
    2*A.card + B.card + 2*J.card ≤ (turns A B).card + 2*(grow A J).card := by
  have h₁ := expansion a j hf hle
  unfold joinPos at h₁
  have h₂ := expansion a ((a.mono ht).union j) hf hle
  have h₃ := card_union_add_card_inter A (grow A J)
  have h₄ := card_union_add_card_inter A J
  have h₅ : (A ∩ J).card ≤ (A ∩ grow A J).card :=
    card_le_card (inter_subset_inter (Subset.refl _) (subset_union_left))
  have h₆ : (joinPos A (A ∪ J)).card ≤ (turns A B ∪ grow A J).card := by
    apply card_le_card
    intro g hg
    simp only [turns, joinPos, grow, mem_union, prod_mem] at hg ⊢
    grind
  have h₇ : B.card ≤ (turns A B ∩ grow A J).card :=
    card_le_card fun _ h => mem_inter.mpr ⟨mem_union_right _ h, mem_union_left _ (b h)⟩
  have h₈ := card_union_add_card_inter (turns A B) (grow A J)
  omega

private def prepend (A B : Finset G) : ℕ → Finset G
  | 0 => B
  | k+1 => grow A (prepend A B k)

private lemma prependCheap (a : cheap σ x 1 U) (b : cheap σ x 2 V) (k : ℕ) :
    cheap σ x (k+2) (prepend U V k) := by
  induction k with
  | zero => exact b
  | succ k ih =>
    rw [prepend]
    exact (ih.mono (by omega)).union ((a.prod ih).mono (by omega))

private lemma prependSub (U V : Finset G) (k : ℕ) : V ⊆ prepend U V k := by
  induction k with
  | zero => exact Subset.refl _
  | succ k ih => exact ih.trans subset_union_left

private lemma budget [Fintype G] (hf : ¬D.hasDirectedCycleLe q) (a : cheap σ x 1 U)
    (b : cheap σ x 2 V) {r : ℕ} (hr : 2*r ≤ q) :
    (fixed σ x).card + r*(turns U V).card + (q-2*r)*U.card ≤ Fintype.card G := by
  have turn : cheap σ x 2 (turns U V) := (a.join a).union b
  have ha := layerCheap a (q-2*r)
  have hb := layerCheap turn r
  have he := expansion hb ha hf (by omega)
  have hc := (hb.join ha).fit hf (by omega)
  have h1 := layerGrowth a hf (q-2*r) (by omega)
  have h2 := layerGrowth turn hf r (by omega)
  omega

private lemma diagonal [Fintype G] (σ : Action G D) (hf : ¬D.hasDirectedCycleLe q) (x : Fin n) :
    (fixed σ x).card + q*(mask σ x x).card ≤ Fintype.card G := by
  have ha := maskCheap σ x
  exact (Nat.add_le_add_left (layerGrowth ha hf q (by omega)) _).trans
    ((layerCheap ha q).fit hf (by omega))

private def period (H : Subgroup G) (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ h ∈ H, a*h ∈ A

private def size [Fintype G] (H : Subgroup G) := (univ.filter fun g => g ∈ H).card

variable {H : Subgroup G}

private lemma size_pos [Fintype G] (H : Subgroup G) : 0 < size H :=
  card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, H.one_mem⟩⟩

private lemma period.dvd [Fintype G] (h : period H U) : size H ∣ U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · simp
    let C := (univ.filter fun g => g ∈ H).image (u * ·)
    have hc : C.card = size H := card_image_of_injective _ (mul_right_injective u)
    have sub : C ⊆ U := by
      intro x hx
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
      exact h u hu g (mem_filter.mp hg).2
    have hc' : (U \ C).card + C.card = U.card := by
      rw [card_sdiff_of_subset sub, Nat.sub_add_cancel (card_le_card sub)]
    have lt : U \ C ⊂ U := by
      refine ⟨sdiff_subset, fun hh => ?_⟩
      have := card_le_card hh
      have := size_pos H
      omega
    have hp : period H (U \ C) := by
      intro a ha b hb
      obtain ⟨hau, hac⟩ := mem_sdiff.mp ha
      refine mem_sdiff.mpr ⟨h _ hau _ hb, ?_⟩
      intro hh
      obtain ⟨c,hc,e⟩ := mem_image.mp hh
      exact hac (mem_image.mpr ⟨c*b⁻¹, mem_filter.mpr
        ⟨mem_univ _, H.mul_mem (mem_filter.mp hc).2 (H.inv_mem hb)⟩,
        by rw [← mul_assoc, e, mul_inv_cancel_right]⟩)
    exact hc' ▸ dvd_add (ih _ lt hp) (dvd_of_eq hc.symm)

private lemma period.room [Fintype G] (h : period H U) (hu : 1 ∉ U) :
    U.card + size H ≤ Fintype.card G := by
  let C := univ.filter fun g => g ∈ H
  have hd : Disjoint U C := by
    apply disjoint_left.mpr
    intro g hg hc
    exact hu (by simpa using h _ hg _ (H.inv_mem (mem_filter.mp hc).2))
  change U.card + C.card ≤ _
  rw [← card_union_of_disjoint hd]
  exact card_le_univ _

private lemma period.growRight (h : period H V) (U : Finset G) : period H (grow U V) := by
  intro g hg a ha
  rcases mem_union.mp hg with hv | hp
  · exact mem_union_left _ (h _ hv _ ha)
  obtain ⟨u,hu,v,hv,rfl⟩ := prod_mem.mp hp
  exact mem_union_right _ (prod_mem.mpr ⟨u,hu,v*a,h v hv a ha,(mul_assoc _ _ _).symm⟩)

private lemma period.pre (h : period H V) (U : Finset G) (k : ℕ) :
    period H (prepend U V k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.growRight _

private lemma period.tower (h : period H U) (k : ℕ) : period H (layers U k) := by
  induction k with
  | zero => simp [layers, period]
  | succ k ih =>
    intro a ha b hb
    rcases mem_union.mp ha with h'|h'
    · exact mem_union_left _ (h _ h' _ hb)
    · exact mem_union_right _ (ih.growRight U _ h' _ hb)

private lemma layerSub (U : Finset G) {k : ℕ} (h : 0 < k) : U ⊆ layers U k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact subset_union_left

/-! Pulling the period of a sumset back through a finite Abelian quotient. -/

variable [Fintype G] {T : Type*} [AddCommGroup T] {f : G → T}

private def liftSet (f : G → T) (Z : Finset T) := univ.filter fun g => f g ∈ Z

private lemma liftCard (hf : Function.Surjective f) (hm : ∀ g h, f (g*h) = f g + f h)
    (Z : Finset T) :
    (liftSet f Z).card = Z.card * (univ.filter fun g => f g = 0).card := by
  unfold liftSet
  rw [← sum_card_fiberwise_eq_card_filter univ Z f, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨u, rfl⟩ := hf z
  symm
  refine card_bij (fun a _ => u * a) ?_ (fun _ _ _ _ e => mul_left_cancel e) ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, by rw [hm, (mem_filter.mp ha).2,add_zero]⟩
  · intro a ha
    refine ⟨u⁻¹ * a,mem_filter.mpr ⟨mem_univ _,?_⟩, mul_inv_cancel_left _ _⟩
    apply add_left_cancel (a := f u)
    rw [← hm, mul_inv_cancel_left, (mem_filter.mp ha).2, add_zero]

private lemma factorPeriod [Fintype T] {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hf : Function.Surjective f) (hm : ∀ g h, f (g*h) = f g + f h)
    (fy : ∀ a ∈ Y, ∀ b, f b = f a → b ∈ Y) :
    ∃ H : Subgroup G, period H (mulFinset X Y) ∧
      ∃ d, size H ∣ d ∧ min X.card Y.card ≤ d ∧
      2*d ≤ (mulFinset X Y).card + size H ∧
      X.card + Y.card ≤ (mulFinset X Y).card + size H := by
  let S := addFinset (X.image f) (Y.image f)
  let K := addStab S
  have ho : f 1 = 0 := by
    have e := hm 1 1
    rw [one_mul] at e
    exact add_left_cancel (show f 1 + f 1 = f 1 + 0 by rw [← e, add_zero])
  let H : Subgroup G :=
    { carrier := {g | f g ∈ K}
      one_mem' := by
        change f 1 ∈ K
        rw [ho]
        exact K.zero_mem
      mul_mem' := by
        intro x y hx hy
        change f (x*y) ∈ K
        rw [hm]
        exact K.add_mem hx hy
      inv_mem' := by
        intro x hx
        change f x⁻¹ ∈ K
        have hi : f x⁻¹ = -f x := eq_neg_of_add_eq_zero_left (by rw [← hm, inv_mul_cancel, ho])
        rw [hi]
        exact K.neg_mem hx }
  have hs : mulFinset X Y = liftSet f S := by
    ext g
    simp only [prod_mem, liftSet, mem_filter, mem_univ, true_and, S, mem_addFinset, mem_image]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,(hm a b).symm⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,e⟩
      refine ⟨a,ha,a⁻¹*g,fy b hb _ ?_, mul_inv_cancel_left _ _⟩
      apply add_left_cancel (a := f a)
      rw [← hm, mul_inv_cancel_left, e]
  have hp : period H (mulFinset X Y) := by
    rw [hs]
    intro g hg h hh
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hm]
    have hk : f h ∈ addStab S := hh
    exact (hk (f g + f h)).mpr (by simpa using (mem_filter.mp hg).2)
  let Z := fun A : Finset G => liftSet f (cosetClos (A.image f) K)
  have hpz (A : Finset G) : period H (Z A) := by
    intro a ha b hb
    obtain ⟨u,hu,v,hv,e⟩ := mem_addFinset.mp (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _, mem_addFinset.mpr ⟨u,hu,v+f b,
      mem_filter.mpr ⟨mem_univ _, K.add_mem (mem_filter.mp hv).2 hb⟩,?_⟩⟩
    rw [hm, ← add_assoc, e]
  have sub (A : Finset G) : A.card ≤ (Z A).card := by
    exact card_le_card fun g hg => mem_filter.mpr ⟨mem_univ _, mem_addFinset.mpr
      ⟨_,mem_image_of_mem _ hg,0,mem_filter.mpr ⟨mem_univ _,K.zero_mem⟩,add_zero _⟩⟩
  have hk : (Z X).card + (Z Y).card ≤ (mulFinset X Y).card + size H := by
    have he : size H = (liftSet f (univ.filter fun a => a ∈ K)).card := by
      unfold size
      congr 1
      ext g
      simp [liftSet,H]
    rw [hs,he]
    unfold Z
    simp only [liftCard hf hm, ← add_mul]
    exact Nat.mul_le_mul_right _ (kneser_two _ _ (hX.image f) (hY.image f))
  refine ⟨H,hp,min (Z X).card (Z Y).card,?_, min_le_min (sub X) (sub Y), by omega,
    (Nat.add_le_add (sub X) (sub Y)).trans hk⟩
  rcases le_total (Z X).card (Z Y).card with h|h
  · rw [min_eq_left h]
    exact (hpz X).dvd
  · rw [min_eq_right h]
    exact (hpz Y).dvd

/-! No division by the period is needed. The minimum of the two closed
mask sizes is a multiple of the period and is strictly larger than N/q. -/

private lemma smallStep (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (a : cheap σ x 1 U) (b : cheap σ x 2 V) (hp : period H V)
    {d : ℕ} (hd : size H ∣ d) (hbig : Fintype.card G < q*d)
    (h₀ : 2*d ≤ V.card + size H) :
    2*U.card + size H ≤ (turns U V).card := by
  have ex : ∃ k < q-2, (prepend U V (k+1)).card < (prepend U V k).card + d := by
    by_contra! hn
    have h (k : ℕ) (hk : k ≤ q-2) : V.card + k*d ≤ (prepend U V k).card := by
      induction k with
      | zero => simp [prepend]
      | succ k ih =>
        specialize ih (by omega)
        rw [Nat.succ_mul]
        have := hn k (by omega)
        omega
    have hr := (hp.pre U (q-2)).room ((prependCheap a b (q-2)).excludes hf (by omega))
    have hq' : q*d = (q-2)*d + 2*d := by rw [← add_mul,Nat.sub_add_cancel hq]
    have := h (q-2) le_rfl
    omega
  obtain ⟨k,hk,he⟩ := ex
  have hx := gain a (prependCheap a b k) (prependSub U V k) (by omega) hf (by omega)
  have hm := Nat.le_of_dvd (Nat.sub_pos_of_lt he)
    (Nat.dvd_sub (dvd_add (hp.pre U k).dvd hd) (hp.pre U (k+1)).dvd)
  rw [prepend] at he hm
  omega

private lemma parityBound {N L A B C h r Z : ℕ} (hr : 1 ≤ r)
    (hrq : 2*r ≤ q) (hrq' : q ≤ 2*r+1) (hc : 2*A+h ≤ C)
    (ht : L + r*C + (q-2*r)*A ≤ N) (hz : Z ≤ B+h)
    (he : r*B+h ≤ N) (ho : q = 2*r+1 → 2*A + q*B + 2*h ≤ C + 2*N) :
    2*L + 2*(q*A) + q*Z ≤ 4*N := by
  have eq : q*A = (q-2*r)*A+2*r*A := by rw [← add_mul,Nat.sub_add_cancel hrq]
  have hbase : L + q*A + r*h ≤ N := by
    linarith only [eq, ht, Nat.mul_le_mul_left r hc]
  have hsmall : q*(B+h) ≤ 2*N + 2*r*h → 2*L + 2*(q*A) + q*Z ≤ 4*N := by
    intro h
    linarith only [hbase,h,Nat.mul_le_mul_left q hz]
  rcases eq_or_lt_of_le hrq with hq|hq
  · apply hsmall
    rw [← hq, mul_add]
    linarith only [he, Nat.zero_le h]
  have hq' : q = 2*r+1 := by omega
  by_cases hs : q*B + h ≤ 2*N
  · apply hsmall
    rw [mul_add, show q*h = 2*r*h+h by rw [hq',add_mul,one_mul]]
    omega
  have hv : 2*r*(2*N) + (q*B+h) ≤ 2*r*(q*B+h) + 2*N := by
    have hlo := Nat.mul_le_mul_left (2*r-1) (show 2*N ≤ q*B+h by omega)
    have heq (m : ℕ) : (2*r-1)*m + m = 2*r*m := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2*r)]
    have := heq (2*N)
    have := heq (q*B+h)
    omega
  have hodd := Nat.mul_le_mul_left r (ho hq')
  have hf : q*h = 2*r*h+h := by rw [hq',add_mul,one_mul]
  linarith only [eq,ht,hv,hodd,hf,Nat.mul_le_mul_left q hz]

/-- Twice the diagonal deficit dominates the sum of the two cross excesses,
with all entries multiplied by the order of the acting group. -/
theorem deficit [Fintype T] (σ : Action G D) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (x y : Fin n) (hf' : Function.Surjective f) (hm : ∀ g h, f (g*h) = f g + f h)
    (fy : ∀ a ∈ mask σ y x, ∀ b, f b = f a → b ∈ mask σ y x)
    (hx : Fintype.card G < q*(mask σ x y).card)
    (hy : Fintype.card G < q*(mask σ y x).card) :
    2*(fixed σ x).card + 2*(q*(mask σ x x).card) +
      q*((mask σ x y).card + (mask σ y x).card) ≤ 4*Fintype.card G := by
  have nx := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hx))
  have ny := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hy))
  obtain ⟨H,hp,d,hd,hle,h₀,hsum⟩ := factorPeriod nx ny hf' hm fy
  have hbig : Fintype.card G < q*d := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left q hle)
    rcases le_total (mask σ x y).card (mask σ y x).card with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  let r := q/2
  have hr : 1 ≤ r := by unfold r; omega
  let B := mulFinset (mask σ x y) (mask σ y x)
  have a := maskCheap σ x
  have b := crossCheap σ x y
  have hc := smallStep hq hf a b hp hd hbig h₀
  have hb := layerCheap b r
  have hg := layerGrowth b hf r (by unfold r; omega)
  have he := (hp.tower r).room (hb.excludes hf (by unfold r; omega))
  refine parityBound hr (by unfold r; omega) (by unfold r; omega) hc
    (budget hf a b (by unfold r; omega)) hsum (by omega) ?_
  intro hodd
  have ht := gain a hb (layerSub B hr) (by omega) hf (by omega)
  have hgf : cheap σ x (1+r*2) (grow (mask σ x x) (layers B r)) :=
    (hb.mono (by omega)).union (a.prod hb)
  have hu := ((hp.tower r).growRight (mask σ x x)).room (hgf.excludes hf (by omega))
  rw [hodd, add_mul, one_mul, mul_assoc]
  unfold B at ht hgf hu
  omega

/-! The sum over all translates of each row counts a cross mask exactly
once per unit of mass in its target orbit. -/

def orbit (σ : Action G D) (x : Fin n) : Finset (Fin n) := univ.image fun g => σ.perm g x

private lemma countBlock (σ : Action G D) (x y : Fin n) (R : Fin n → Fin n → Prop)
    [DecidableRel R] (hi : ∀ g i j, R (σ.perm g i) (σ.perm g j) ↔ R i j)
    (j : Fin n) (hj : j ∈ orbit σ y) :
    (univ.filter fun g => R (σ.perm g x) j).card = (univ.filter fun g => R x (σ.perm g y)).card := by
  obtain ⟨h,_,rfl⟩ := mem_image.mp hj
  have hr (g : G) : R (σ.perm g x) (σ.perm h y) ↔ R x (σ.perm (g⁻¹*h) y) := by
    rw [← hi g x (σ.perm (g⁻¹*h) y), ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
  refine card_bij (fun a _ => a⁻¹*h) ?_ ?_ ?_
  · exact fun g hg => mem_filter.mpr ⟨mem_univ _,(hr g).mp (mem_filter.mp hg).2⟩
  · intro g _ k _ e
    exact inv_injective (mul_right_cancel e)
  · intro a ha
    have eq : (h*a⁻¹)⁻¹*h = a := by simp
    refine ⟨h*a⁻¹,mem_filter.mpr ⟨mem_univ _, (hr _).mpr ?_⟩,eq⟩
    rw [eq]
    exact (mem_filter.mp ha).2

private lemma sumBlock (σ : Action G D) (x y : Fin n) (R : Fin n → Fin n → Prop)
    [DecidableRel R] (hi : ∀ g i j, R (σ.perm g i) (σ.perm g j) ↔ R i j)
    (w : Fin n → ℝ) :
    (∑ j ∈ orbit σ y, ∑ g, if R (σ.perm g x) j then w j else 0) =
      ((univ.filter fun g => R x (σ.perm g y)).card : ℝ) * ∑ j ∈ orbit σ y, w j := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul,countBlock σ x y R hi j hj]

private lemma strictBlock (σ : Action G D) (x y : Fin n)
    (hd : Disjoint (orbit σ x) (orbit σ y)) (hu : orbit σ x ∪ orbit σ y = univ)
    (w : Fin n → ℝ)
    (h : ∀ i, (∑ j, w j) < w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j) :
    (Fintype.card G : ℝ) * ((∑ j ∈ orbit σ x, w j) + ∑ j ∈ orbit σ y, w j) <
      (((fixed σ x).card + q*(mask σ x x).card : ℕ) : ℝ) * (∑ j ∈ orbit σ x, w j) +
      ((q*(mask σ x y).card : ℕ) : ℝ) * (∑ j ∈ orbit σ y, w j) := by
  have split (v : Fin n → ℝ) : (∑ j, v j) = (∑ j ∈ orbit σ x, v j) + ∑ j ∈ orbit σ y, v j := by
    rw [← sum_union hd, hu]
  have hn : ∀ g i j, D.adj (σ.perm g i) (σ.perm g j) = true ↔ D.adj i j = true :=
    fun g i j => by rw [σ.preserves]
  have hadj : (∑ g, ∑ j ∈ D.outNbrs (σ.perm g x), w j) =
      ((mask σ x x).card : ℝ) * (∑ j ∈ orbit σ x, w j) +
      ((mask σ x y).card : ℝ) * (∑ j ∈ orbit σ y, w j) := by
    simp only [OrientedDigraph.outNbrs, sum_filter]
    rw [sum_comm,split]
    exact congrArg₂ (· + ·) (sumBlock σ x x (fun i j => D.adj i j = true) hn w)
      (sumBlock σ x y (fun i j => D.adj i j = true) hn w)
  have hx : (∑ g, w (σ.perm g x)) = ((fixed σ x).card : ℝ) * (∑ j ∈ orbit σ x, w j) := by
    have h₀ := sumBlock σ x x (fun i j => j = i)
      (fun g _ _ => (σ.perm g).injective.eq_iff) w
    rw [sum_comm] at h₀
    have hc : (univ.filter fun g => σ.perm g x = x) = fixed σ x := rfl
    rw [hc] at h₀
    rw [← h₀]
    apply sum_congr rfl
    intro g _
    simp [show σ.perm g x ∈ orbit σ x from mem_image_of_mem _ (mem_univ g)]
  have hh := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset G).Nonempty)
    (fun g _ => h (σ.perm g x))
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, hadj, hx, split w] at hh
  push_cast
  linarith only [hh]

private lemma heavy {N L X : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : L ≤ N) (hr : (N : ℝ) * (a+b) < (L : ℝ)*a + (X : ℝ)*b) :
    N < X ∧ 0 < b := by
  have hc := mul_le_mul_of_nonneg_right (show (L : ℝ) ≤ N by exact_mod_cast hd) ha
  constructor
  · by_contra! h
    have := mul_le_mul_of_nonneg_right (show (X : ℝ) ≤ N by exact_mod_cast h) hb
    linarith
  · by_contra! h
    rw [le_antisymm h hb] at hr
    linarith

private lemma infeasible {N L R X Y : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : N < X) (hy : N < Y)
    (hu : (N : ℝ) * (a+b) < (L : ℝ)*a + (X : ℝ)*b)
    (hv : (N : ℝ) * (b+a) < (R : ℝ)*b + (Y : ℝ)*a)
    (hl : 2*L + (X+Y) ≤ 4*N) (hr : 2*R + (Y+X) ≤ 4*N) : False := by
  have left : 2*(L : ℝ)+(X+Y) ≤ 4*(N : ℝ) := by exact_mod_cast hl
  have right : 2*(R : ℝ)+(Y+X) ≤ 4*(N : ℝ) := by exact_mod_cast hr
  have pos : 0 ≤ (X : ℝ)+Y-2*N := by
    have h' : 2*N ≤ X+Y := by omega
    exact sub_nonneg.mpr (by exact_mod_cast h')
  linarith only [mul_lt_mul_of_pos_right hu ha, mul_lt_mul_of_pos_right hv hb,
    mul_le_mul_of_nonneg_right left (sq_nonneg a), mul_le_mul_of_nonneg_right right (sq_nonneg b),
    mul_nonneg pos (sq_nonneg (a-b))]

/-- The two cross masks may be arbitrary unions of fibers of a common
Abelian quotient. No condition is placed on the internal steps. -/
theorem weightedCH_of_crossQuotient [Fintype T] (σ : Action G D)
    (hq : 2 ≤ q) (hf : ¬D.hasDirectedCycleLe q) (x y : Fin n)
    (hd : Disjoint (orbit σ x) (orbit σ y)) (hu : orbit σ x ∪ orbit σ y = univ)
    (f : G → T) (hs : Function.Surjective f) (hm : ∀ g h, f (g*h) = f g + f h)
    (hx : ∀ a ∈ mask σ x y, ∀ b, f b = f a → b ∈ mask σ x y)
    (hy : ∀ a ∈ mask σ y x, ∀ b, f b = f a → b ∈ mask σ y x) :
    WeightedBinaryCH q D := by
  intro w hw
  by_contra! h
  have ha : 0 ≤ ∑ i ∈ orbit σ x, w i := sum_nonneg fun _ _ => hw _
  have hb : 0 ≤ ∑ i ∈ orbit σ y, w i := sum_nonneg fun _ _ => hw _
  have h₁ := strictBlock σ x y hd hu w h
  have h₂ := strictBlock σ y x hd.symm ((union_comm _ _).trans hu) w h
  obtain ⟨u,b⟩ := heavy ha hb (diagonal σ hf x) h₁
  obtain ⟨v,a⟩ := heavy hb ha (diagonal σ hf y) h₂
  have hl := deficit σ hq hf x y hs hm hy u v
  have hr := deficit σ hq hf y x hs hm hx v u
  rw [Nat.mul_add q] at hl hr
  exact infeasible a b u v h₁ h₂ (by omega) (by omega)

/-- Every action of a finite Abelian group with exactly two orbits
satisfies the full weighted binary inequality. -/
theorem weightedCH_of_abelian {A : Type*} [CommGroup A] [Fintype A]
    (σ : Action A D) (hq : 2 ≤ q) (hf : ¬D.hasDirectedCycleLe q) (x y : Fin n)
    (hd : Disjoint (orbit σ x) (orbit σ y)) (hu : orbit σ x ∪ orbit σ y = univ) :
    WeightedBinaryCH q D := by
  apply weightedCH_of_crossQuotient σ hq hf x y hd hu (Additive.ofMul : A → Additive A)
    Additive.ofMul.surjective (fun _ _ => rfl)
  · intro a ha b he
    exact Additive.ofMul.injective he ▸ ha
  · intro a ha b he
    exact Additive.ofMul.injective he ▸ ha

/-! ## The support reduction for the operator test

Start with an invariant strict witness. Minimize its support among unions
of orbits. On that support the signed solution of the equalizer system is
unique, hence invariant. A ray to a zero coordinate forces positivity. -/

private def invariantLaw (σ : Action G D) (w : Fin n → ℝ) : Prop :=
  ∀ g i, w (σ.perm g i) = w i

private def obstruction (σ : Action G D) (q : ℕ) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ (∀ g i, i ∈ S ↔ σ.perm g i ∈ S) ∧
  ∃ w : Fin n → ℝ, invariantLaw σ w ∧ (∀ i, 0 ≤ w i) ∧
    (∀ i, i ∉ S → w i = 0) ∧ (∀ i ∈ S, ∑ j, w j < binaryRowScore q D w i)

omit [Fintype G] in
private lemma transported (σ : Action G D) (q : ℕ) (w : Fin n → ℝ) (i : Fin n) (g : G) :
    binaryRowScore q D (fun j => w (σ.perm g j)) i = binaryRowScore q D w (σ.perm g i) := by
  simp only [binaryRowScore, OrientedDigraph.outNbrs, sum_filter]
  rw [← Equiv.sum_comp (σ.perm g) (fun j => if D.adj (σ.perm g i) j then w j else 0)]
  simp only [σ.preserves]

private lemma full_obstruction (σ : Action G D) (hn : 0 < n) (hb : ¬WeightedBinaryCH q D) :
    obstruction σ q univ := by
  unfold WeightedBinaryCH at hb
  push Not at hb
  obtain ⟨w, hw, h⟩ := hb
  refine ⟨⟨⟨0,hn⟩,mem_univ _⟩, fun _ _ => by simp, fun i => ∑ g, w (σ.perm g i),
    ?_, fun i => sum_nonneg fun g _ => hw _, fun i hi => (hi (mem_univ _)).elim, ?_⟩
  · intro g i
    simpa only [Equiv.coe_mulRight, map_mul, Equiv.Perm.mul_apply] using
      Equiv.sum_comp (Equiv.mulRight g) (fun h => w (σ.perm h i))
  · intro i _
    have hv (g : G) : ∑ j, w (σ.perm g j) < binaryRowScore q D (fun j => w (σ.perm g j)) i := by
      rw [transported, Equiv.sum_comp (σ.perm g) w]
      exact h _
    have e := sum_lt_sum_of_nonempty (univ_nonempty (α := G)) (fun g _ => hv g)
    simp only [binaryRowScore, sum_add_distrib, ← mul_sum] at e ⊢
    rw [sum_comm, sum_comm (s := D.outNbrs i)]
    exact e

variable {S : Finset (Fin n)}

omit [Fintype G] in
private lemma fullSupport (hs : S.Nonempty)
    (hm : ∀ U, obstruction σ q U → S.card ≤ U.card)
    {w : Fin n → ℝ} (hi : invariantLaw σ w) (hn : ∀ i, 0 ≤ w i)
    (hz : ∀ i, i ∉ S → w i = 0) (hb : ∀ i ∈ S, ∑ j, w j < binaryRowScore q D w i) :
    ∀ i ∈ S, 0 < w i := by
  let U := univ.filter fun i => 0 < w i
  have sub : U ⊆ S := by
    intro i hi
    exact of_not_not fun hh => (mem_filter.mp hi).2.ne' (hz i hh)
  have hu (i : Fin n) (h : i ∉ U) : w i = 0 :=
    le_antisymm (le_of_not_gt fun k => h (mem_filter.mpr ⟨mem_univ _, k⟩)) (hn i)
  have ne : U.Nonempty := by
    by_contra he
    have e (i : Fin n) := hu i (fun h => he ⟨i,h⟩)
    obtain ⟨i,h⟩ := hs
    simpa [binaryRowScore,e] using hb i h
  have e := eq_of_subset_of_card_le sub (hm U
    ⟨ne, fun g i => by simp [U, hi g i], w,hi,hn,hu,fun i h => hb _ (sub h)⟩)
  exact fun i h => (mem_filter.mp (show i ∈ U by rw [e]; exact h)).2

omit [Fintype G] in
private lemma ray (hs : obstruction σ q S) (hm : ∀ U, obstruction σ q U → S.card ≤ U.card)
    (v : Fin n → ℝ) (hv : invariantLaw σ v) (hz : ∀ i, i ∉ S → v i = 0)
    (he : ∀ i ∈ S, ∑ j, v j ≤ binaryRowScore q D v i) : ∀ i, 0 ≤ v i := by
  obtain ⟨ne,_,w,hi,hw,hwz,hb⟩ := hs
  intro i
  by_contra! h
  obtain ⟨j,hj,hmin⟩ := exists_min_image (univ.filter fun k => v k < 0)
    (fun k => w k / -v k) ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hvj := (mem_filter.mp hj).2
  have hjs : j ∈ S := of_not_not fun H => hvj.ne (hz j H)
  let t := w j / -v j
  have ht : 0 < t := div_pos (fullSupport ne hm hi hw hwz hb j hjs) (neg_pos.mpr hvj)
  have hnn : ∀ k, 0 ≤ w k + t*v k := by
    intro k
    by_cases hk : v k < 0
    · have hle : t ≤ w k / -v k := hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
      linarith only [(le_div_iff₀ (neg_pos.mpr hk)).mp hle]
    · exact add_nonneg (hw k) (mul_nonneg ht.le (le_of_not_gt hk))
  have hstrict (i : Fin n) (h : i ∈ S) :
      ∑ k, (w k + t*v k) < binaryRowScore q D (fun k => w k + t*v k) i := by
    have h₁ := hb i h
    have h₂ := mul_le_mul_of_nonneg_left (he i h) ht.le
    simp only [binaryRowScore, sum_add_distrib, ← mul_sum] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hit := fullSupport ne hm (w := fun k => w k + t*v k)
    (fun g k => by simp only [hi g k, hv g k]) hnn
    (fun k hk => by simp [hwz k hk,hz k hk]) hstrict j hjs
  have e : t * -v j = w j := div_mul_cancel₀ _ (neg_pos.mpr hvj).ne'
  linarith only [hit,e]

private lemma restrictEq (e : Fin S.card ≃ S) (v : Fin n → ℝ)
    (hz : ∀ i, i ∉ S → v i = 0) (i : Fin S.card) :
    binaryRowScore q (binaryInduce D fun k => (e k).val) (fun k => v (e k)) i =
      binaryRowScore q D v (e i) := by
  have h (F : Fin n → ℝ) : ∑ k, F (e k) = ∑ j ∈ S, F j := by
    rw [e.sum_comp (fun i : S => F i)]
    exact S.sum_attach F
  simp only [binaryRowScore, OrientedDigraph.outNbrs, sum_filter]
  let F : Fin n → ℝ := fun j => if D.adj (e i) j then v j else 0
  have he : (∑ k, F (e k)) = ∑ j, F j :=
    (h F).trans (sum_subset (subset_univ S) (fun j _ hj => by simp [F,hz j hj]))
  exact congrArg (fun t => v (e i) + (q : ℝ) * t) he

/-- A strict violation yields a positive, subunit-mass equalizer on an
induced union of whole orbits. The result does not require cycle exclusion. -/
theorem failure_equalizer (σ : Action G D) (hn : 0 < n) (hq : 2 ≤ q) (hb : ¬WeightedBinaryCH q D) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ g i, i ∈ S ↔ σ.perm g i ∈ S) ∧
      ∃ (e : Fin S.card ≃ S) (w : Fin S.card → ℝ), (∀ i, 0 < w i) ∧
        (∀ i, binaryRowScore q (binaryInduce D fun k => (e k).val) w i = 1) ∧ ∑ i, w i < 1 := by
  obtain ⟨S,hS,hmin⟩ := exists_min_image (univ.filter (obstruction σ q)) Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _, full_obstruction σ hn hb⟩⟩
  have hs := (mem_filter.mp hS).2
  have hm (U : Finset (Fin n)) (h : obstruction σ q U) :=
    hmin U (mem_filter.mpr ⟨mem_univ _,h⟩)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let E := binaryInduce D fun k => (e k).val
  let M := (1 : Matrix (Fin S.card) (Fin S.card) ℝ) + (q : ℝ) • E.adjMat
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_one_add_m_adjMat_ne_zero hq E)
  let z := M⁻¹.mulVec (fun _ => (1 : ℝ))
  have hz : M.mulVec z = fun _ => 1 := by
    unfold z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
  let v : Fin n → ℝ := fun i => if h : i ∈ S then z (e.symm ⟨i,h⟩) else 0
  have off (i : Fin n) (hi : i ∉ S) : v i = 0 := by simp [v,hi]
  have onS (k : Fin S.card) : v (e k) = z k := by
    simp [v,(e k).property]
  have unique (w : Fin n → ℝ) (hw : ∀ i, i ∉ S → w i = 0) :
      M.mulVec (fun k => w (e k)) = fun k => binaryRowScore q D w (e k) := by
    funext k
    rw [← restrictEq e w hw]
    exact allQ_op_mulVec_apply _ E _ _
  have eq (i : Fin n) (hi : i ∈ S) : binaryRowScore q D v i = 1 := by
    have h := unique v off
    simp_rw [onS] at h
    rw [hz] at h
    simpa using (congrFun h (e.symm ⟨i,hi⟩)).symm
  have hinv : invariantLaw σ v := by
    intro g i
    have off' (k : Fin n) (hk : k ∉ S) : v (σ.perm g k) = 0 :=
      off _ (mt (hs.2.1 g k).mpr hk)
    by_cases hi : i ∈ S
    · have he : (fun k => v (σ.perm g (e k))) = z := by
        apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hu)
        rw [hz,unique _ off']
        funext k
        rw [transported,eq _ ((hs.2.1 g _).mp (e k).property)]
      simpa using (congrFun he (e.symm ⟨i,hi⟩)).trans (onS _).symm
    · rw [off' i hi,off i hi]
  have hmass : ∑ i, v i < 1 := by
    by_contra! h
    have hneg := ray hs hm (fun i => -v i) (fun g i => congrArg Neg.neg (hinv g i))
      (fun i hi => by simp [off i hi]) (by
        intro i hi
        have h₁ := eq i hi
        simp only [binaryRowScore, sum_neg_distrib] at h₁ ⊢
        linarith)
    have hle : ∑ i, v i ≤ 0 := sum_nonpos fun i _ => neg_nonneg.mp (hneg i)
    linarith
  have hp := fullSupport hs.1 hm hinv
    (ray hs hm _ hinv off fun i h => hmass.le.trans_eq (eq i h).symm) off
    (fun i h => hmass.trans_eq (eq i h).symm)
  refine ⟨S,hs.1,hs.2.1,e,fun i => v (e i),fun i => hp _ (e i).property,?_,?_⟩
  · intro i
    rw [restrictEq e v off,eq _ (e i).property]
  · have ev : ∑ k, v (e k) = ∑ i ∈ S, v i := by
      rw [e.sum_comp (fun i : S => v i)]
      exact S.sum_attach v
    rw [ev, sum_subset (subset_univ S) (fun j _ hj => off j hj)]
    exact hmass

end
end TwoOrbit
end DATG.Capstone



namespace DATG.Capstone
namespace TwoOrbit

open scoped Classical
noncomputable section

variable {n q : ℕ} {D : OrientedDigraph n} {G : Type*} [Group G] {I : Type*}
  [Fintype I] [DecidableEq I]

/-- For any numbering of the orbits, count exits at one representative of
each orbit. The diagonal of the resulting quotient is retained in full. -/
theorem orbit_game (σ : Action G D) (c : Fin n → I) (rep : I → Fin n)
    (hr : ∀ i, c (rep i) = i) (hc : ∀ x y, c x = c y ↔ ∃ g, σ.perm g x = y)
    (q : ℕ) (hn : 0 < n) :
    pathGameValue q D hn = DirectedWL.quotientValue q c
      (fun i j => ((D.outNbrs (rep i)).filter fun z => c z = j).card) := by
  apply DirectedWL.game_eq
  have same (g : G) (z : Fin n) : c (σ.perm g z) = c z :=
    ((hc _ _).mpr ⟨g,rfl⟩).symm
  have count (x y : Fin n) (e : c x = c y) (j) (R : Fin n → Fin n → Bool)
      (ha : ∀ g a b, R (σ.perm g a) (σ.perm g b) = R a b) :
      ((univ.filter fun z => R x z = true).filter fun z => c z = j).card =
      ((univ.filter fun z => R y z = true).filter fun z => c z = j).card := by
    obtain ⟨g,rfl⟩ := (hc x y).mp e
    rw [← card_image_of_injective _ (σ.perm g).injective]
    congr 1
    ext z
    obtain ⟨u,rfl⟩ := (σ.perm g).surjective z
    simp [same,ha]
  exact ⟨fun i => ⟨rep i,hr i⟩,fun x j => count x _ (hr _).symm j D.adj σ.preserves,
    fun x y e j => count x y e j (fun i k => D.adj k i) (fun g a b => σ.preserves g b a)⟩

variable [Fintype G]

def orbits (σ : Action G D) : Finset (Finset (Fin n)) := univ.image (orbit σ)

def orbitId (σ : Action G D) (x : Fin n) : ↥(orbits σ) :=
  ⟨orbit σ x,mem_image_of_mem (orbit σ) (mem_univ x)⟩

private lemma orbitId_onto (σ : Action G D) : Function.Surjective (orbitId σ) := by
  rintro ⟨s,h⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact ⟨x,rfl⟩

theorem orbitId_eq (σ : Action G D) (x y : Fin n) :
    orbitId σ x = orbitId σ y ↔ ∃ g, σ.perm g x = y := by
  rw [Subtype.ext_iff]
  change orbit σ x = orbit σ y ↔ _
  constructor
  · intro h
    have hy : y ∈ orbit σ x := by
      rw [h]
      exact mem_image.mpr ⟨1,mem_univ _,by simp⟩
    obtain ⟨g,_,e⟩ := mem_image.mp hy
    exact ⟨g,e⟩
  · rintro ⟨g,rfl⟩
    ext z
    constructor
    · intro h
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨k*g⁻¹,mem_univ _,by
        rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right]⟩
    · intro h
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨k*g,mem_univ _,by rw [map_mul,Equiv.Perm.mul_apply]⟩

/-- The canonical finite orbit game, with one row for each distinct orbit. -/
def orbitValue (σ : Action G D) (q : ℕ) : ℝ :=
  DirectedWL.quotientValue q (orbitId σ) (fun i j =>
    ((D.outNbrs ((orbitId_onto σ i).choose)).filter fun z => orbitId σ z = j).card)

theorem exact_compression (σ : Action G D) (q : ℕ) (hn : 0 < n) :
    pathGameValue q D hn = orbitValue σ q :=
  orbit_game σ (orbitId σ) (fun i => (orbitId_onto σ i).choose)
    (fun i => (orbitId_onto σ i).choose_spec) (orbitId_eq σ) q hn

end
end TwoOrbit

/-! ## Operator moment certificates

It suffices to test the Hermitian inequality on the coordinate vectors.
In the diagonal version only the real parts of the multipliers survive.
The conjugated version allows arbitrary complex unitary changes of basis. -/

namespace OperatorMoment

open Matrix
noncomputable section

variable {n q : ℕ} {D : OrientedDigraph n} {x : Fin n → ℝ}

def payoff (q : ℕ) (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (q : ℝ) • D.adjMat

def P (q : ℕ) (D : OrientedDigraph n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.sqrt (x i) * payoff q D i j * Real.sqrt (x j)

def E (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.sqrt (x i) * Real.sqrt (x j) / ∑ k, x k

def C (q : ℕ) (D : OrientedDigraph n) (x : Fin n → ℝ) := P q D x - E x

def gramDiag (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i : Fin n) :=
  t * (Bᵀ * B) i i + (1-t) * (B * Bᵀ) i i

private lemma row (q : ℕ) (D : OrientedDigraph n) (x : Fin n → ℝ) (i) :
    ∑ j, payoff q D i j * x j = binaryRowScore q D x i := by
  exact allQ_op_mulVec_apply _ D _ _

private lemma self (q : ℕ) (D : OrientedDigraph n) (i : Fin n) :
    payoff q D i i = 1 := by simp [payoff, D.adjMat_diag]

private lemma support {i j : Fin n} (h : P q D x i j ≠ 0) :
    i = j ∨ D.adj i j = true := by
  by_contra! h'
  simp [P,payoff,Matrix.one_apply,OrientedDigraph.adjMat,h'.1,h'.2] at h

private lemma walk {k : ℕ} {i j : Fin n} (h : (P q D x ^ k) i j ≠ 0) :
    ∃ l ≤ k, D.hasWalk l i j := by
  induction k generalizing i with
  | zero =>
    by_cases e : i = j
    · exact ⟨0,le_rfl,e⟩
    simp [e] at h
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply] at h
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hz
    obtain ⟨l,hl,w⟩ := ih b
    rcases support a with rfl | e
    · exact ⟨l,by omega,w⟩
    exact ⟨l+1,by omega,z,e,w⟩

theorem diagonal_power (hf : ¬ D.hasDirectedCycleLe q) (hx : ∀ i, 0 < x i)
    {k : ℕ} (hk : k ≤ q) (i : Fin n) : (P q D x ^ k) i i = x i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply,sum_eq_single i,ih (by omega),pow_succ']
    · simp [P,self,Real.mul_self_sqrt (hx i).le]
    · intro j _ ne
      by_contra h
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
      obtain ⟨l,hl,w⟩ := walk b
      exact hf ⟨l+1,by omega,by omega,i,j,(support a).resolve_left ne.symm,w⟩
    · simp

private lemma norms (hx : ∀ i, 0 < x i) (he : ∀ i, binaryRowScore q D x i = 1)
    (hp : 0 < ∑ i, x i) (i : Fin n) :
    ∑ j, (C q D x i j)^2 = q * x i - (q-1 : ℝ) * x i ^ 2 - x i / ∑ j, x j := by
  let W := ∑ j, x j
  have hw : W ≠ 0 := hp.ne'
  have m (j) : payoff q D i j ^ 2 = q * payoff q D i j -
      (q-1 : ℝ) * (if i = j then 1 else 0) := by
    by_cases e : i = j
    · subst j; rw [self,ite_eq_left rfl]; ring
    simp only [payoff, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right e,
      OrientedDigraph.adjMat, Matrix.of_apply, smul_eq_mul]
    split <;> ring
  have term (j) : (C q D x i j)^2 =
      (x i * (q - 2/W)) * (payoff q D i j * x j) -
      x i * (q-1 : ℝ) * ((if i = j then 1 else 0) * x j) + (x i / W^2) * x j := by
    change (Real.sqrt (x i) * payoff q D i j * Real.sqrt (x j) -
      Real.sqrt (x i) * Real.sqrt (x j) / W)^2 = _
    rw [show Real.sqrt (x i) * payoff q D i j * Real.sqrt (x j) -
        Real.sqrt (x i) * Real.sqrt (x j) / W =
        Real.sqrt (x i) * Real.sqrt (x j) * (payoff q D i j - 1/W) by ring,
      mul_pow,mul_pow,Real.sq_sqrt (hx i).le,Real.sq_sqrt (hx j).le,sub_sq,m]
    ring
  simp only [term,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [row,he i]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  change _ + _ * W = _ - x i / W
  field_simp
  ring

theorem gram_trace (hx : ∀ i, 0 < x i) (he : ∀ i, binaryRowScore q D x i = 1)
    (hp : 0 < ∑ i, x i) (t : ℝ) :
    ∑ i, gramDiag (C q D x) t i =
      q * (∑ i, x i) - (q-1 : ℝ) * (∑ i, x i ^ 2) - 1 := by
  have a : ((C q D x) * (C q D x)ᵀ).trace =
      q * (∑ i, x i) - (q-1 : ℝ) * (∑ i, x i ^ 2) - 1 := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,
      ← sq,norms hx he hp,sum_sub_distrib,← mul_sum,← sum_div,div_self hp.ne']
  rw [← a]
  simp only [gramDiag,sum_add_distrib,← mul_sum]
  change t * ((C q D x)ᵀ * C q D x).trace + (1-t) * (C q D x * (C q D x)ᵀ).trace = _
  rw [Matrix.trace_mul_comm (C q D x)ᵀ]
  ring

private lemma proj (hx : ∀ i, 0 < x i) (he : ∀ i, binaryRowScore q D x i = 1)
    (hp : 0 < ∑ i, x i) :
    P q D x * E x = E x ∧ E x * E x = E x ∧ (E x).trace = 1 := by
  let W := ∑ i, x i
  have nz : W ≠ 0 := hp.ne'
  have diag (i) : E x i i = x i / W := by
    simp [E,W,Real.mul_self_sqrt (hx i).le]
  refine ⟨?_,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    have term (k) : P q D x i k * E x k j = E x i j * (payoff q D i k * x k) := by
      simp only [P,E,Matrix.of_apply]
      rw [← Real.sq_sqrt (hx k).le]
      simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring
    rw [sum_congr rfl (fun k _ => term k),← mul_sum,row,he i,mul_one]
  · ext i j
    rw [Matrix.mul_apply]
    have term (k) : E x i k * E x k j = E x i j * (x k / W) := by
      change (Real.sqrt (x i)*Real.sqrt (x k)/W)*(Real.sqrt (x k)*Real.sqrt (x j)/W) =
        (Real.sqrt (x i)*Real.sqrt (x j)/W)*(x k/W)
      linear_combination (Real.sqrt (x i)*Real.sqrt (x j)/W^2) * Real.sq_sqrt (hx k).le
    rw [sum_congr rfl (fun k _ => term k),← mul_sum,← sum_div,div_self nz,mul_one]
  · simp only [Matrix.trace,Matrix.diag,diag,← sum_div]
    exact div_self nz

theorem centered_trace (hx : ∀ i, 0 < x i) (he : ∀ i, binaryRowScore q D x i = 1)
    (hp : 0 < ∑ i, x i) (k : ℕ) :
    (C q D x ^ (k+1)).trace = (P q D x ^ (k+1)).trace - 1 := by
  obtain ⟨a,b,c⟩ := proj hx he hp
  have pe (l : ℕ) : P q D x ^ l * E x = E x := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ,Matrix.mul_assoc,a,ih]
  have e (l : ℕ) : C q D x ^ (l+1) = P q D x ^ (l+1) - E x * P q D x ^ l := by
    induction l with
    | zero => simp [C]
    | succ l ih =>
      rw [pow_succ,ih,C,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,pe,
        Matrix.mul_assoc (E x) _ (E x),pe,b,sub_self,sub_zero,← pow_succ,
        Matrix.mul_assoc,← pow_succ]
  rw [e, Matrix.trace_sub, Matrix.trace_mul_comm,pe,c]

def rotate (B : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℂ)
    (z : ℂ) (i : Fin n) : ℝ :=
  (z * (U * B.map Complex.ofReal * Uᴴ) i i).re

private lemma rotate_sum (B : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℂ)
    (h : Uᴴ * U = 1) (z : ℂ) : ∑ i, rotate B U z i = z.re * B.trace := by
  unfold rotate
  rw [← Complex.re_sum, ← mul_sum]
  change (z * (U * B.map Complex.ofReal * Uᴴ).trace).re = _
  rw [Matrix.trace_mul_cycle,h,Matrix.one_mul]
  have eq : (B.map Complex.ofReal).trace = (B.trace : ℂ) := by
    simp [Matrix.trace,Matrix.diag]
  rw [eq,Complex.mul_re]
  simp

def diagonalTest (q : ℕ) (D : OrientedDigraph n) (x : Fin n → ℝ) : Prop :=
  ∃ (t : ℝ) (d : Fin n → ℕ → ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ i, ∀ j ∈ Icc 2 q, 0 ≤ d i j) ∧ (∀ i, ∑ j ∈ Icc 2 q, d i j = q - 1) ∧
    ∀ i, 0 ≤ gramDiag (C q D x) t i +
      ∑ j ∈ Icc 2 q, d i j * ((P q D x ^ j) i i - E x i i)

def unitaryTest (q : ℕ) (D : OrientedDigraph n) (x : Fin n → ℝ) : Prop :=
  ∃ (t : ℝ) (z : ℕ → ℂ) (U : ℕ → Matrix (Fin n) (Fin n) ℂ), t ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ j ∈ Icc 2 q, (U j)ᴴ * U j = 1 ∧ 0 ≤ (z j).re) ∧
    (∑ j ∈ Icc 2 q, (z j).re) = q - 1 ∧
    ∀ i, 0 ≤ gramDiag (C q D x) t i + ∑ j ∈ Icc 2 q,
      rotate (C q D x ^ j) (U j) (z j) i

/-- Either operator test forces every positive equalizer to have mass at
least one. Only the diagonal inequalities from positive semidefiniteness
are needed for this conclusion. -/
theorem mass_bound (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hx : ∀ i, 0 < x i) (he : ∀ i, binaryRowScore q D x i = 1)
    (cert : diagonalTest q D x ∨ unitaryTest q D x) : 1 ≤ ∑ i, x i := by
  have hp : 0 < ∑ i, x i := sum_pos (fun i _ => hx i) ⟨⟨0,hn⟩,mem_univ _⟩
  have le (i) : x i ≤ 1 := by
    rw [← he i]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q)
      (sum_nonneg fun j _ => (hx j).le))
  have bound (j : ℕ) (hj : j ∈ Icc 2 q) (i) : (P q D x ^ j) i i ≤ x i ^ 2 := by
    rw [diagonal_power hf hx (mem_Icc.mp hj).2]
    exact pow_le_pow_of_le_one (hx i).le (le i) (mem_Icc.mp hj).1
  have aux (t : ℝ) (f : Fin n → ℝ)
      (h : ∀ i, 0 ≤ gramDiag (C q D x) t i + f i)
      (a : ∑ i, f i ≤ (q-1 : ℝ) * ((∑ i, x i^2)-1)) : 1 ≤ ∑ i, x i := by
    have h' := sum_nonneg (s := univ) fun i _ => h i
    rw [sum_add_distrib, gram_trace hx he hp] at h'
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < q by exact_mod_cast (show 0 < q by omega))
    linarith only [a,h']
  rcases cert with ⟨t,d,_,hd,hm,ht⟩ | ⟨t,z,U,_,hu,hm,ht⟩
  · refine aux t _ ht ?_
    have tr : ∑ i, E x i i = 1 := (proj hx he hp).2.2
    calc
      _ ≤ ∑ i, ∑ j ∈ Icc 2 q, d i j * (x i ^ 2 - E x i i) :=
        sum_le_sum fun i _ => sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (sub_le_sub (bound j hj i) le_rfl) (hd i j hj)
      _ = _ := by simp only [← sum_mul,hm,← mul_sum,sum_sub_distrib,tr]
  · refine aux t _ ht ?_
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ Icc 2 q, (z j).re * ((∑ i, x i ^ 2) - 1) := by
        refine sum_le_sum fun j hj => ?_
        rw [rotate_sum _ _ (hu j hj).1]
        apply mul_le_mul_of_nonneg_left _ (hu j hj).2
        have a : (C q D x ^ j).trace = (P q D x ^ j).trace - 1 := by
          have hj' := (mem_Icc.mp hj).1
          obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          exact centered_trace hx he hp l
        rw [a]
        exact sub_le_sub (sum_le_sum fun i _ => bound j hj i) le_rfl
      _ = _ := by rw [← sum_mul,hm]

open scoped ComplexOrder

/-- Full complex matrix form of the test. The matrix Z is the sum of the
moment terms before Hermitian symmetrization. -/
def positive (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (Matrix.of fun i j =>
    ((t * (Bᵀ * B) i j + (1-t) * (B * Bᵀ) i j : ℝ) : ℂ) +
      (Z i j + star (Z j i)) / 2).PosSemidef

private lemma coordinate {B : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    {Z : Matrix (Fin n) (Fin n) ℂ} (h : positive B t Z) (i : Fin n) :
    0 ≤ gramDiag B t i + (Z i i).re := by
  unfold positive at h
  have a := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
  rw [Matrix.of_apply,Complex.add_re,Complex.ofReal_re,Complex.div_ofNat_re,
    Complex.add_re,Complex.star_def,Complex.conj_re,add_self_div_two] at a
  exact a

/-- The diagonal multipliers may depend independently on the vertex. -/
theorem of_diagonal_psd (t : ℝ) (d : ℕ → Fin n → ℂ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ i, ∀ j ∈ Icc 2 q, 0 ≤ (d j i).re)
    (hm : ∀ i, ∑ j ∈ Icc 2 q, (d j i).re = q - 1)
    (h : positive (C q D x) t (Matrix.of fun i k =>
      ∑ j ∈ Icc 2 q, d j i * (((P q D x ^ j) i k - E x i k : ℝ) : ℂ))) :
    diagonalTest q D x := by
  refine ⟨t,fun i j => (d j i).re,ht,hd,hm,fun i => ?_⟩
  simpa only [Matrix.of_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using coordinate h i

theorem of_unitary_psd (t : ℝ) (z : ℕ → ℂ) (U : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ j ∈ Icc 2 q, (U j)ᴴ * U j = 1 ∧ 0 ≤ (z j).re)
    (hm : (∑ j ∈ Icc 2 q, (z j).re) = q - 1)
    (h : positive (C q D x) t (Matrix.of fun i k => ∑ j ∈ Icc 2 q,
      z j * (U j * (C q D x ^ j).map Complex.ofReal * (U j)ᴴ) i k)) :
    unitaryTest q D x := by
  refine ⟨t,z,U,ht,hu,hm,fun i => ?_⟩
  simpa only [Matrix.of_apply,Complex.re_sum,rotate] using coordinate h i

/-- It suffices to test positive equalizers on nonempty unions of orbits. -/
theorem weightedCH {G : Type*} [Group G] [Fintype G] (σ : TwoOrbit.Action G D)
    (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (test : ∀ S : Finset (Fin n), S.Nonempty → (∀ g i, i ∈ S ↔ σ.perm g i ∈ S) →
      ∀ (e : Fin S.card ≃ S) (w : Fin S.card → ℝ), (∀ i, 0 < w i) →
        let H := binaryInduce D fun i => (e i).val
        (∀ i, binaryRowScore q H w i = 1) → diagonalTest q H w ∨ unitaryTest q H w) :
    WeightedBinaryCH q D := by
  by_contra hb
  obtain ⟨S,hS,hs,e,w,hw,he,hm⟩ := TwoOrbit.failure_equalizer σ hn hq hb
  exact hm.not_ge (mass_bound (card_pos.mpr hS) hq (binaryInduce_qfree hf _) hw he
    (test S hS hs e w hw he))

/-- A positive full dual equalizer removes the need to search smaller supports. -/
theorem full_equalizers (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hx : ∀ i, 0 < x i) (he : ∀ i, binaryRowScore q D x i = 1)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hd : ∀ i, binaryRowScore q (binaryReverse D) p i = 1)
    (cert : diagonalTest q D x ∨ unitaryTest q D x) : WeightedBinaryCH q D := by
  have hw := mass_bound hn hq hf hx he cert
  have eq := binary_score_pairing D q p x
  change ∑ i, p i * binaryRowScore q D x i =
    ∑ j, binaryRowScore q (binaryReverse D) p j * x j at eq
  simp only [he,hd,mul_one,one_mul] at eq
  rw [← eq] at hw
  have pos : 0 < ∑ i, p i := lt_of_lt_of_le zero_lt_one hw
  apply hasCHDualCert_implies_weightedBinaryCH
  refine ⟨fun i => p i / ∑ j, p j,fun i => div_nonneg (hp i).le pos.le,
    by rw [← sum_div, div_self pos.ne'],fun j => ?_⟩
  rw [← sum_div,← mul_div_assoc,← add_div,div_le_one pos]
  exact (hd j).trans_le hw

end
end OperatorMoment
end DATG.Capstone

namespace DATG.Capstone

/-! ## Return clocks and harmonic measures (Pillar 41)

All moments below use finite first-step equations. We prove unique solvability
of the killed equations by the minimum principle. In particular no convergence
of powers of the transition matrix or aperiodicity is needed. -/

namespace ReturnClock

noncomputable section
variable {n q : ℕ} {D : OrientedDigraph n}

/-- A stationary finite chain, irreducible on its positive transitions.
Some graph arcs may carry zero transition probability. -/
structure Chain (D : OrientedDigraph n) where
  P : Fin n → Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = 1
  edge : ∀ i j, 0 < P i j → D.adj i j = true
  reach : ∀ i j, Relation.ReflTransGen (fun a b => 0 < P a b) i j
  π : Fin n → ℝ
  law : PathProbability π
  station : ∀ j, ∑ i, π i * P i j = π j

namespace Chain

variable (C : Chain D)

def step (f : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, C.P i j * f j

private lemma hasSuccessor (i : Fin n) : ∃ j, 0 < C.P i j := by
  by_contra! h
  have := sum_nonpos (s := univ) fun j _ => h j
  rw [C.row] at this
  exact one_pos.not_ge this

theorem positive (x : Fin n) : 0 < C.π x := by
  have hex : ∃ i, 0 < C.π i := by
    by_contra! h
    have := sum_nonpos (s := univ) fun i _ => h i
    rw [C.law.2] at this
    exact one_pos.not_ge this
  obtain ⟨i, hi⟩ := hex
  induction C.reach i x with
  | refl => exact hi
  | @tail a b _ hab ih =>
    rw [← C.station b]
    exact (mul_pos ih hab).trans_le (single_le_sum
      (f := fun j => C.π j * C.P j b)
      (fun j _ => mul_nonneg (C.law.1 j) (C.nonneg j b)) (mem_univ a))

private lemma step_const (i : Fin n) (a : ℝ) : C.step (fun _ => a) i = a := by
  rw [step, ← sum_mul, C.row, one_mul]

private lemma step_avg (f : Fin n → ℝ) :
    ∑ i, C.π i * C.step f i = ∑ j, C.π j * f j := by
  simp only [step, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, C.station]

/-- A subsolution with nonnegative boundary data is nonnegative everywhere. -/
theorem minimumPrinciple (f : Fin n → ℝ) (x : Fin n) (hx : 0 ≤ f x)
    (h : ∀ i, f i < 0 → C.step f i ≤ f i) (i : Fin n) : 0 ≤ f i := by
  obtain ⟨a, _, ha⟩ := exists_min_image univ f ⟨x, mem_univ _⟩
  by_contra! hi
  have hn := (ha i (mem_univ _)).trans_lt hi
  have eq (j : Fin n) : f j = f a := by
    induction C.reach a j with
    | refl => rfl
    | @tail b c _ hbc ih =>
      have hb := h b (ih.trans_lt hn)
      by_contra ne
      have hl := sum_lt_sum (s := univ)
        (fun k hk => mul_le_mul_of_nonneg_left (ha k hk) (C.nonneg b k))
        ⟨c, mem_univ _, mul_lt_mul_of_pos_left ((ha c (mem_univ _)).lt_of_ne (Ne.symm ne)) hbc⟩
      rw [← sum_mul, C.row, one_mul] at hl
      exact hl.not_ge (hb.trans_eq ih)
  exact hn.not_ge (hx.trans_eq (eq x))

private def killed (B : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun f i := if i ∈ B then f i else f i - C.step f i
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, step, mul_add, sum_add_distrib]
    split <;> ring
  map_smul' a f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, step]
    split
    · rfl
    · rw [mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring

private lemma killed_injective (B : Finset (Fin n)) (hb : B.Nonempty) :
    Function.Injective (C.killed B) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨x, hx⟩ := hb
  have hz (j : Fin n) (hj : j ∈ B) : f j = 0 := by
    simpa [killed, hj] using congrFun hf j
  have he (i : Fin n) (hi : i ∉ B) : f i = C.step f i :=
    sub_eq_zero.mp (by simpa [killed, hi] using congrFun hf i)
  funext i
  apply le_antisymm
  · have hneg := C.minimumPrinciple (fun j => -f j) x (by simp [hz x hx]) (by
      intro j hj
      have hjx : j ∉ B := by intro h; simp [hz j h] at hj
      simp only [step, mul_neg, sum_neg_distrib, neg_le_neg_iff]
      exact (he j hjx).le) i
    exact neg_nonneg.mp hneg
  · exact C.minimumPrinciple f x (hz x hx).ge (fun j hj =>
      (he j (by intro h; simp [hz j h] at hj)).ge) i

/-- Expected cumulative cost up to the first visit to the target. -/
def potential (x : Fin n) (c : Fin n → ℝ) : Fin n → ℝ :=
  ((LinearMap.injective_iff_surjective.mp (C.killed_injective {x} (singleton_nonempty x)))
    (fun i => if i = x then 0 else c i)).choose

theorem potential_spec (x : Fin n) (c : Fin n → ℝ) :
    C.potential x c x = 0 ∧
    ∀ i, i ≠ x → C.potential x c i = c i + C.step (C.potential x c) i := by
  have he : C.killed {x} (C.potential x c) = fun i => if i = x then 0 else c i :=
    ((LinearMap.injective_iff_surjective.mp (C.killed_injective {x} (singleton_nonempty x)))
      (fun i => if i = x then 0 else c i)).choose_spec
  constructor
  · simpa [killed] using congrFun he x
  · intro i hi
    exact sub_eq_iff_eq_add.mp (by simpa [killed, hi] using congrFun he i)

/-- First hitting time with a zero clock at the target. -/
def hit (x : Fin n) : Fin n → ℝ := C.potential x (fun _ => 1)

/-- First passage with the search starting at time one. At the target
this gives the first return, including the first step. -/
def mean (x i : Fin n) : ℝ := 1 + C.step (C.hit x) i

def hitSq (x : Fin n) : Fin n → ℝ :=
  C.potential x (fun i => 1 + 2 * C.step (C.hit x) i)

def second (x i : Fin n) : ℝ :=
  1 + 2 * C.step (C.hit x) i + C.step (C.hitSq x) i

def variance (x i : Fin n) : ℝ := C.second x i - (C.mean x i)^2

private lemma hit_self (x : Fin n) : C.hit x x = 0 :=
  (C.potential_spec x _).1

private lemma hit_step {i x : Fin n} (hi : i ≠ x) : C.hit x i = C.mean x i :=
  (C.potential_spec x _).2 i hi

private lemma hitSq_step {i x : Fin n} (hi : i ≠ x) : C.hitSq x i = C.second x i :=
  (C.potential_spec x _).2 i hi

theorem hit_nonneg (x i : Fin n) : 0 ≤ C.hit x i := by
  refine C.minimumPrinciple _ x (C.hit_self x).ge ?_ i
  intro j hj
  have e := C.hit_step (x := x) (i := j) (by rintro rfl; simp [hit_self] at hj)
  unfold mean at e
  linarith

private lemma step_lower (f : Fin n → ℝ) (i : Fin n) (a : ℝ)
    (h : ∀ j, 0 < C.P i j → a ≤ f j) : a ≤ C.step f i := by
  calc
    _ = ∑ j, C.P i j * a := (C.step_const i a).symm
    _ ≤ _ := sum_le_sum fun j _ => by
      rcases (C.nonneg i j).eq_or_lt with e | he
      · simp [← e]
      · exact mul_le_mul_of_nonneg_left (h j he) he.le

private lemma av_cost (x : Fin n) (f c : Fin n → ℝ) (hx : f x = 0)
    (h : ∀ i, i ≠ x → f i = c i + C.step f i) :
    C.π x * (c x + C.step f x) = ∑ i, C.π i * c i := by
  calc
    _ = ∑ i, C.π i * (c i + C.step f i - f i) := by
      rw [sum_eq_single x]
      · simp [hx]
      · intro i _ hi
        rw [← h i hi, sub_self, mul_zero]
      · simp
    _ = _ := by simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, step_avg]; ring

theorem kac (x : Fin n) : C.π x * C.mean x x = 1 := by
  simpa only [mean, mul_one, C.law.2] using C.av_cost x (C.hit x) (fun _ => 1)
    (C.hit_self x) (fun _ hi => C.hit_step hi)

theorem returnSecond (x : Fin n) :
    C.π x * C.second x x = 1 + 2 * ∑ i, C.π i * C.hit x i := by
  have he := C.av_cost x (C.hitSq x) (fun i => 1 + 2 * C.step (C.hit x) i)
    (C.potential_spec _ _).1 (fun _ hi => C.hitSq_step hi)
  unfold second
  rw [he]
  simp only [mul_add, mul_one, mul_left_comm (C.π _) (2 : ℝ), sum_add_distrib,
    ← mul_sum, C.law.2, C.step_avg]

private def killedVar (x i : Fin n) : ℝ := C.hitSq x i - C.hit x i ^ 2

private lemma var_at (x : Fin n) : C.killedVar x x = 0 := by
  have h : C.hitSq x x = 0 := (C.potential_spec _ _).1
  simp [killedVar, h, hit_self]

private lemma var_off {i x : Fin n} (hi : i ≠ x) :
    C.killedVar x i = C.variance x i := by
  rw [killedVar, C.hitSq_step hi, C.hit_step hi, variance]

/-- First-step law of total variance. -/
private lemma decomposition (x i : Fin n) :
    C.variance x i = C.step (C.killedVar x) i +
      ∑ j, C.P i j * (C.hit x j - C.step (C.hit x) i)^2 := by
  let a := C.step (C.hit x) i
  calc
    _ = C.step (C.hitSq x) i - 2 * a * C.step (C.hit x) i +
        C.step (fun _ => a^2) i := by
      rw [C.step_const]
      unfold variance second mean
      dsimp [a]
      ring
    _ = _ := by
      unfold step
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold killedVar
      dsimp [a, step]
      ring

private lemma var_ge (x i : Fin n) : C.step (C.killedVar x) i ≤ C.variance x i := by
  rw [C.decomposition]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (C.nonneg i j) (sq_nonneg _))

private lemma killedVar_nonneg (x i : Fin n) : 0 ≤ C.killedVar x i := by
  refine C.minimumPrinciple _ x (C.var_at x).ge ?_ i
  intro j hj
  have h : j ≠ x := by rintro rfl; simp [var_at] at hj
  exact (C.var_ge x j).trans_eq (C.var_off h).symm

theorem variance_nonneg (x i : Fin n) : 0 ≤ C.variance x i :=
  (C.step_lower _ _ _ fun j _ => C.killedVar_nonneg x j).trans (C.var_ge x i)

/-- Center the hitting column in the stationary law and multiply by its
target mass. The inverse identity below identifies this normalization. -/
def green : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i x => C.π x * ((∑ j, C.π j * C.hit x j) - C.hit x i)

def resampling : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ x => C.π x

def transition : Matrix (Fin n) (Fin n) ℝ := Matrix.of C.P

def fundamental : Matrix (Fin n) (Fin n) ℝ := C.green + C.resampling

def kemeny : ℝ := ∑ x, C.green x x

theorem hitting_green (i x : Fin n) :
    C.hit x i = (C.green x x - C.green i x) / C.π x := by
  rw [eq_div_iff (C.positive x).ne']
  simp only [green, Matrix.of_apply, C.hit_self]
  ring

private lemma green_mean (x : Fin n) : (∑ i, C.π i * C.green i x) = 0 := by
  let b := ∑ j, C.π j * C.hit x j
  change ∑ i, C.π i * (C.π x * (b - C.hit x i)) = 0
  calc
    _ = C.π x * ∑ i, C.π i * (b - C.hit x i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, C.law.2, one_mul]
      dsimp [b]
      ring

private lemma green_step (i x : Fin n) :
    C.green i x - C.step (fun j => C.green j x) i =
      (if i = x then 1 else 0) - C.π x := by
  have hs : C.step (fun j => C.green j x) i =
      C.π x * ((∑ j, C.π j * C.hit x j) - C.step (C.hit x) i) := by
    let b := ∑ j, C.π j * C.hit x j
    change ∑ j, C.P i j * (C.π x * (b - C.hit x j)) =
      C.π x * (b - ∑ j, C.P i j * C.hit x j)
    calc
      _ = C.π x * ∑ j, C.P i j * (b - C.hit x j) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, C.row, one_mul]
  rw [hs]
  simp only [green, Matrix.of_apply]
  split
  · subst i
    rw [C.hit_self]
    have h := C.kac x
    unfold mean at h
    linarith
  · rename_i h
    have he := C.hit_step h
    unfold mean at he
    rw [he]
    ring

theorem fundamental_inverse :
    C.fundamental = (1 - C.transition + C.resampling)⁻¹ := by
  have h : (1 - C.transition + C.resampling) * C.fundamental = 1 := by
    rw [fundamental, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_add]
    ext i x
    have a : (C.transition * C.resampling) i x = C.π x := C.step_const i _
    have b : (C.resampling * C.resampling) i x = C.π x := by
      simp only [Matrix.mul_apply, resampling, Matrix.of_apply, ← sum_mul, C.law.2, one_mul]
    have c : (C.resampling * C.green) i x = 0 := C.green_mean x
    have d : (C.transition * C.green) i x = C.step (fun j => C.green j x) i := rfl
    simp only [Matrix.add_apply, Matrix.sub_apply, a, b, c, d, Matrix.one_apply]
    have e : C.resampling i x = C.π x := rfl
    rw [e]
    linarith [C.green_step i x]
  exact (Matrix.inv_eq_right_inv h).symm

theorem kemeny_hitting (i : Fin n) :
    (∑ x, C.π x * C.hit x i) = C.kemeny := by
  let f := fun j => ∑ x, C.green j x
  have hf (j : Fin n) : C.step f j = f j := by
    have h := congrArg (fun z : Fin n → ℝ => ∑ x, z x)
      (funext (C.green_step j))
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, C.law.2,
      sub_self, sub_eq_zero] at h
    unfold step at h
    dsimp [f, step]
    simp only [mul_sum]
    rw [sum_comm]
    exact h.symm
  have hmin (a b : Fin n) : f a ≤ f b := by
    have h := C.minimumPrinciple (fun j => f j - f a) a (by simp)
      (fun j _ => by
        have he : C.step (fun k => f k - f a) j = C.step f j - C.step (fun _ => f a) j := by
          simp only [step, mul_sub, sum_sub_distrib]
        rw [he, hf, C.step_const]) b
    exact sub_nonneg.mp h
  have he : f i = 0 := by
    calc
      _ = ∑ j, C.π j * f j := by
        have ee : ∀ j, f j = f i := fun j => le_antisymm (hmin j i) (hmin i j)
        simp only [ee, ← sum_mul, C.law.2, one_mul]
      _ = 0 := by
        dsimp [f]
        simp only [mul_sum]
        rw [sum_comm]
        simp [C.green_mean]
  calc
    _ = ∑ x, (C.green x x - C.green i x) := sum_congr rfl fun x _ => by
      rw [C.hitting_green i x, mul_div_cancel₀ _ (C.positive x).ne']
    _ = _ := by rw [sum_sub_distrib, show (∑ x, C.green i x) = 0 from he, sub_zero]; rfl

theorem return_green (x : Fin n) :
    2 * C.green x x = 1 - C.π x + C.π x ^ 2 * C.variance x x := by
  simp only [green, Matrix.of_apply, C.hit_self, sub_zero, variance]
  have h₁ := congrArg (fun z : ℝ => z^2) (C.kac x)
  have h₂ := congrArg (fun z : ℝ => C.π x * z) (C.returnSecond x)
  linarith

theorem kemeny_defect :
    2 * C.kemeny = (n : ℝ) - 1 + ∑ x, C.π x ^ 2 * C.variance x x := by
  simp only [kemeny, mul_sum, C.return_green, sum_add_distrib, sum_sub_distrib,
    C.law.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem kemeny_order : ((n : ℝ) - 1) / 2 ≤ C.kemeny := by
  have h : 0 ≤ ∑ x, C.π x ^ 2 * C.variance x x := sum_nonneg fun x _ =>
    mul_nonneg (sq_nonneg _) (C.variance_nonneg _ _)
  linarith [C.kemeny_defect]

/-- Foster's identity, with passage from the head back to the tail. -/
theorem foster :
    (∑ i, ∑ j, C.π i * C.P i j * C.hit i j) = (n : ℝ) - 1 := by
  have he (i : Fin n) : ∑ j, C.π i * C.P i j * C.hit i j = 1 - C.π i := by
    simp only [mul_assoc, ← mul_sum]
    have h := C.kac i
    unfold mean step at h
    linarith
  simp [he, sum_sub_distrib, C.law.2]

private lemma hit_delay (x : Fin n) (k : ℕ) (i : Fin n)
    (h : ∀ t, t < k → ¬D.hasWalk t i x) : (k : ℝ) ≤ C.hit x i := by
  induction k generalizing i with
  | zero => simpa using C.hit_nonneg x i
  | succ k ih =>
    have hi : i ≠ x := h 0 (by omega)
    rw [C.hit_step hi, mean, Nat.cast_succ, add_comm (k : ℝ)]
    refine add_le_add le_rfl ?_
    exact C.step_lower _ _ _ fun j hj => ih j fun t ht hw =>
      h (t+1) (by omega) ⟨j, C.edge i j hj, hw⟩

/-- Includes arcs not used by the kernel. The target argument of
`hit` comes first. -/
theorem foster_kac_green (hf : ¬ D.hasDirectedCycleLe q)
    {x y : Fin n} (e : D.adj x y = true) :
    (q : ℝ) ≤ C.hit x y ∧
    (q : ℝ) * C.π x ≤ C.fundamental x x - C.fundamental y x := by
  have h := C.hit_delay x q y fun t ht hw =>
    hf ⟨t+1, by omega, by omega, x, y, e, hw⟩
  refine ⟨h, ?_⟩
  rw [C.hitting_green] at h
  simp only [fundamental, Matrix.add_apply, resampling, Matrix.of_apply, add_sub_add_right_eq_sub]
  exact (le_div_iff₀ (C.positive x)).mp h

theorem mean_return_bound (hf : ¬ D.hasDirectedCycleLe q) (x : Fin n) :
    (q : ℝ) + 1 ≤ C.mean x x := by
  rw [mean, add_comm (q : ℝ)]
  exact add_le_add le_rfl (C.step_lower _ _ _ fun j hj =>
    (C.foster_kac_green hf (C.edge x j hj)).1)

include C in
theorem order_bound (hf : ¬ D.hasDirectedCycleLe q) : q + 1 ≤ n := by
  have h := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (C.mean_return_bound hf x) (C.law.1 x)
  simp only [← sum_mul, C.law.2, one_mul, C.kac, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

theorem kemeny_bound (hf : ¬ D.hasDirectedCycleLe q) :
    (q : ℝ) / 2 ≤ ((n : ℝ) - 1) / 2 ∧ ((n : ℝ) - 1) / 2 ≤ C.kemeny := by
  have hn : (q : ℝ) + 1 ≤ n := by exact_mod_cast C.order_bound hf
  exact ⟨by linarith, C.kemeny_order⟩

/-- Every row is a point mass. -/
def Deterministic : Prop :=
  ∀ i j k, 0 < C.P i j → 0 < C.P i k → j = k

private lemma var_zero_propagates (x i j : Fin n) (hi : C.variance x i = 0)
    (hj : 0 < C.P i j) :
    C.killedVar x j = 0 ∧ C.hit x j = C.step (C.hit x) i := by
  rw [C.decomposition] at hi
  have h₁ (k : Fin n) := mul_nonneg (C.nonneg i k) (C.killedVar_nonneg x k)
  have h₂ (k : Fin n) := mul_nonneg (C.nonneg i k)
    (sq_nonneg (C.hit x k - C.step (C.hit x) i))
  have a : 0 ≤ C.step (C.killedVar x) i := sum_nonneg fun k _ => h₁ k
  have b := sum_nonneg (s := univ) fun k _ => h₂ k
  have e₁ := (sum_eq_zero_iff_of_nonneg (s := univ) (fun k _ => h₁ k)).mp
    (show C.step (C.killedVar x) i = 0 by linarith) j (mem_univ _)
  have e₂ := (sum_eq_zero_iff_of_nonneg (s := univ) (fun k _ => h₂ k)).mp
    (by linarith) j (mem_univ _)
  exact ⟨(mul_eq_zero.mp e₁).resolve_left hj.ne',
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e₂).resolve_left hj.ne'))⟩

private lemma deterministic_of_min (hk : C.kemeny = ((n : ℝ) - 1) / 2) :
    C.Deterministic := by
  have hz : (∑ x, C.π x ^ 2 * C.variance x x) = 0 := by linarith [C.kemeny_defect]
  have he (x : Fin n) : C.variance x x = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (sq_nonneg (C.π j)) (C.variance_nonneg j j))).mp hz x (mem_univ _)
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (C.positive x).ne')
  have hv (x i : Fin n) : C.variance x i = 0 := by
    induction C.reach x i with
    | refl => exact he x
    | @tail a b _ hab ih =>
      by_cases eb : b = x
      · rw [eb, he]
      · exact (C.var_off eb).symm.trans (C.var_zero_propagates x a b ih hab).1
  intro i j k hj hk'
  have h₁ := (C.var_zero_propagates j i j (hv j i) hj).2
  have h₂ := (C.var_zero_propagates j i k (hv j i) hk').2
  by_contra ne
  have h₃ := C.hit_step (Ne.symm ne)
  have h₄ := C.step_lower (C.hit j) k 0 fun z _ => C.hit_nonneg j z
  unfold mean at h₃
  linarith [C.hit_self j]

private lemma min_of_deterministic (hd : C.Deterministic) :
    C.kemeny = ((n : ℝ) - 1) / 2 := by
  have hstep (f : Fin n → ℝ) (i j : Fin n) (h : 0 < C.P i j) :
      C.step f i = f j := by
    calc
      _ = ∑ k, C.P i k * f j := sum_congr rfl fun k _ => by
        rcases (C.nonneg i k).eq_or_lt with he | he
        · simp [← he]
        · rw [hd i k j he h]
      _ = _ := C.step_const i _
  have hv (x i : Fin n) : C.variance x i = C.step (C.killedVar x) i := by
    rw [C.decomposition]
    have hz : ∑ j, C.P i j * (C.hit x j - C.step (C.hit x) i)^2 = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rcases (C.nonneg i j).eq_or_lt with he | he
      · simp [← he]
      · simp [hstep _ i j he]
    rw [hz, add_zero]
  have hz (x : Fin n) : C.killedVar x = 0 := by
    apply C.killed_injective {x} (singleton_nonempty x)
    rw [map_zero]
    funext j
    change (if j ∈ ({x} : Finset (Fin n)) then C.killedVar x j else
      C.killedVar x j - C.step (C.killedVar x) j) = 0
    simp only [mem_singleton]
    split
    · subst j
      exact C.var_at x
    · rename_i h
      rw [C.var_off h, hv, sub_self]
  have he (x : Fin n) : C.variance x x = 0 := by simp [hv, hz, step]
  have h := C.kemeny_defect
  simp only [he, mul_zero, sum_const_zero, add_zero] at h
  linarith

theorem kemeny_order_eq_iff :
    C.kemeny = ((n : ℝ) - 1) / 2 ↔ C.Deterministic :=
  ⟨C.deterministic_of_min, C.min_of_deterministic⟩

private lemma iterWalk (s : Fin n → Fin n) (he : ∀ i, D.adj i (s i) = true)
    (k : ℕ) (i : Fin n) : D.hasWalk k i (s^[k] i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => exact ⟨s i, he i, ih (s i)⟩

private lemma iterDistinct (hf : ¬ D.hasDirectedCycleLe q) (s : Fin n → Fin n)
    (he : ∀ i, D.adj i (s i) = true) (i : Fin n) (a b : ℕ)
    (hab : a < b) (hb : b ≤ q) : s^[a] i ≠ s^[b] i := by
  intro e
  have hw := iterWalk s he (b-a) (s^[a] i)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, ← e] at hw
  exact hf ⟨b-a, by omega, by omega, _, hw⟩

private lemma iterExhausts (hf : ¬ D.hasDirectedCycleLe q) (hn : n = q+1)
    (s : Fin n → Fin n) (he : ∀ i, D.adj i (s i) = true) (i j : Fin n) :
    ∃ k : ℕ, k ≤ q ∧ s^[k] i = j := by
    let f := fun k : Fin n => s^[k.val] i
    have hi : Function.Injective f := by
      intro a b e
      apply Fin.ext
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact (iterDistinct hf s he i _ _ h (by omega) e).elim
      · exact h
      · exact (iterDistinct hf s he i _ _ h (by omega) e.symm).elim
    obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.mp hi j
    exact ⟨k.val, by omega, hk⟩

include C in
/-- Equality of the order bound eliminates even unused chords. -/
theorem forced_cycle (hf : ¬ D.hasDirectedCycleLe q) (hn : n = q+1) :
    ∃ s, PathSimpleCycle D univ s ∧ ∀ i j, D.adj i j = true ↔ j = s i := by
  choose s hs using C.hasSuccessor
  have he (i : Fin n) := C.edge i _ (hs i)
  have hall := iterExhausts hf hn s he
  have hback (i j : Fin n) (h : D.adj i j = true) : s^[q] j = i := by
    obtain ⟨k, hk, e⟩ := hall j i
    rcases hk.eq_or_lt with rfl | hlt
    · exact e
    · have hw := iterWalk s he k j
      rw [e] at hw
      exact (hf ⟨k+1, by omega, by omega, i, j, h, hw⟩).elim
  have hp (i : Fin n) : s (s^[q] i) = i := by
    rw [← Function.iterate_succ_apply' s q i, Function.iterate_succ_apply]
    exact hback i _ (he i)
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨s, ⟨hne, ?_, fun i _ => he i, ?_⟩, ?_⟩
  · exact eq_univ_of_forall fun i => mem_image.mpr ⟨_, mem_univ _, hp i⟩
  · intro i _ j _
    obtain ⟨k, _, hk⟩ := hall i j
    exact ⟨k, hk⟩
  · intro i j
    exact ⟨fun h => (hp j).symm.trans (congrArg s (hback i j h)), fun h => h ▸ he i⟩

/-- The sharp all-order equality case is precisely the chordless
directed cycle of length q + 1. -/
theorem kemeny_minimum_iff (hf : ¬ D.hasDirectedCycleLe q) :
    C.kemeny = (q : ℝ) / 2 ↔ n = q+1 ∧
      ∃ s, PathSimpleCycle D univ s ∧ ∀ i j, D.adj i j = true ↔ j = s i := by
  constructor
  · intro h
    have hn : n = q+1 := by
      have h₁ := (C.kemeny_bound hf).1
      have h₂ := C.kemeny_order
      have e : (n : ℝ) = q + 1 := by linarith
      exact_mod_cast e
    exact ⟨hn, C.forced_cycle hf hn⟩
  · rintro ⟨h, s, _, he⟩
    have hd : C.Deterministic := fun i j k hj hk =>
      ((he i j).mp (C.edge i j hj)).trans ((he i k).mp (C.edge i k hk)).symm
    rw [C.kemeny_order_eq_iff.mpr hd, h, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- The finite stationary-law theorem supplies the normalization for
any irreducible stochastic kernel. -/
theorem exists_of_kernel (hn : 0 < n) (P : Fin n → Fin n → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (he : ∀ i j, 0 < P i j → D.adj i j = true)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => 0 < P a b) i j) :
    ∃ A : Chain D, A.P = P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨π, hπ, hm, hs⟩ := datg_stationary_of_constant_rows (T := Matrix.of P) hp hr
  rw [one_smul] at hs
  exact ⟨⟨P, hp, hr, he, hc, π, ⟨hπ, hm⟩, fun j => congrFun hs j⟩, rfl⟩

theorem kemeny_trace : C.kemeny = C.fundamental.trace - 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, fundamental, Matrix.add_apply,
    resampling, Matrix.of_apply, sum_add_distrib, C.law.2, add_sub_cancel_right]
  rfl

theorem deterministic_tour (hd : C.Deterministic) :
    ∃ s, PathSimpleCycle D univ s ∧ ∀ i j, C.P i j = if j = s i then 1 else 0 := by
  choose s hs using C.hasSuccessor
  have hz (i j : Fin n) (h : j ≠ s i) : C.P i j = 0 :=
    le_antisymm (le_of_not_gt fun hp => h (hd i j _ hp (hs i))) (C.nonneg i j)
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    have hm := C.law.2
    rw [he, sum_empty] at hm
    exact zero_ne_one hm
  refine ⟨s, ⟨hne, ?_, fun i _ => C.edge _ _ (hs i), ?_⟩, ?_⟩
  · apply eq_univ_of_forall
    intro j
    by_contra h
    have h₁ := C.positive j
    rw [← C.station] at h₁
    have h₂ : ∑ i, C.π i * C.P i j = 0 := sum_eq_zero fun i _ => by
      rw [hz i j (fun e => h (mem_image.mpr ⟨i, mem_univ _, e.symm⟩)), mul_zero]
    exact h₁.ne' h₂
  · intro i _ j _
    induction C.reach i j with
    | refl => exact ⟨0, rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨k, hk⟩ := ih (mem_univ a)
      refine ⟨k+1, ?_⟩
      rw [Function.iterate_succ_apply', hk, hd a b _ hab (hs a)]
  · intro i j
    split
    · subst j
      have h := C.row i
      rw [sum_eq_single (s i) (fun j _ hj => hz i j hj) (by simp)] at h
      exact h
    · rename_i h
      exact hz i j h

open scoped Fin.NatCast in
/-- The one-step tight interval attains the bound for every q. -/
theorem minimum_attained (hq : 2 ≤ q) :
    ∃ A : Chain (tightIntervalDigraph q 1), A.kemeny = (q : ℝ) / 2 := by
  let s : Fin (q*1+1) → Fin (q*1+1) := fun i => i + ((1 : ℕ) : Fin (q*1+1))
  have he (i : Fin (q*1+1)) : (tightIntervalDigraph q 1).adj i (s i) = true :=
    (tightInterval_adj hq i _).mpr ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, rfl⟩
  let P := fun i j => if j = s i then (1 : ℝ) else 0
  have hn : q*1+1 = q+1 := by omega
  have hf := tightInterval_qfree hq 1
  have hp (i j) : 0 < P i j → (tightIntervalDigraph q 1).adj i j = true := by
    by_cases h : j = s i
    · rw [h]
      exact fun _ => he i
    · simp [P, h]
  have hc (i j) : Relation.ReflTransGen (fun a b => 0 < P a b) i j := by
    obtain ⟨k, hk, rfl⟩ := iterExhausts hf hn s he i j
    clear hk
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact .tail ih (by simp [P])
  obtain ⟨A, _⟩ := exists_of_kernel (by omega) P
    (fun i j => by dsimp [P]; split <;> norm_num) (fun i => by simp [P]) hp hc
  exact ⟨A, (A.kemeny_minimum_iff hf).mpr ⟨hn, A.forced_cycle hf hn⟩⟩

/-- Dirichlet problem on two disjoint electrodes. The empty first
electrode is allowed to account for empty intersections in the cut test. -/
def harmonic (S V : Finset (Fin n)) (hv : V.Nonempty) : Fin n → ℝ :=
  ((LinearMap.injective_iff_surjective.mp
    (C.killed_injective (S ∪ V) (hv.mono subset_union_right)))
    (fun i => if i ∈ S then 1 else 0)).choose

theorem harmonic_spec {S V : Finset (Fin n)} (hv : V.Nonempty) (hd : Disjoint S V) :
    (∀ i ∈ S, C.harmonic S V hv i = 1) ∧
    (∀ i ∈ V, C.harmonic S V hv i = 0) ∧
    ∀ i, i ∉ S → i ∉ V → C.harmonic S V hv i = C.step (C.harmonic S V hv) i := by
  have he : C.killed (S ∪ V) (C.harmonic S V hv) = fun i => if i ∈ S then 1 else 0 :=
    ((LinearMap.injective_iff_surjective.mp
      (C.killed_injective (S ∪ V) (hv.mono subset_union_right)))
      (fun i => if i ∈ S then 1 else 0)).choose_spec
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi hj => ?_⟩
  · simpa [killed, hi] using congrFun he i
  · have h : i ∉ S := fun h => disjoint_left.mp hd h hi
    simpa [killed, hi, h] using congrFun he i
  · exact sub_eq_zero.mp (by simpa [killed, hi, hj] using congrFun he i)

private lemma step_sub (f g : Fin n → ℝ) (j : Fin n) :
    C.step (fun i => f i - g i) j = C.step f j - C.step g j := by
  simp only [step, mul_sub, sum_sub_distrib]

private lemma harmonic_le_one {S V : Finset (Fin n)} (hv : V.Nonempty)
    (hd : Disjoint S V) (i : Fin n) : C.harmonic S V hv i ≤ 1 := by
  let v := hv.choose
  have hv' : v ∈ V := hv.choose_spec
  obtain ⟨hs, hz, he⟩ := C.harmonic_spec hv hd
  apply sub_nonneg.mp
  refine C.minimumPrinciple (fun j => 1 - C.harmonic S V hv j) v (by simp [hz v hv']) ?_ i
  intro j hj
  have h₁ : j ∉ S := by intro h; simp [hs j h] at hj
  have h₂ : j ∉ V := by intro h; norm_num [hz j h] at hj
  rw [C.step_sub (fun _ => 1) (C.harmonic S V hv), C.step_const, ← he j h₁ h₂]

private lemma harmonic_mono {S U V : Finset (Fin n)} (hv : V.Nonempty)
    (hd : Disjoint U V) (hsu : S ⊆ U) (i : Fin n) :
    C.harmonic S V hv i ≤ C.harmonic U V hv i := by
  let v := hv.choose
  have hv' : v ∈ V := hv.choose_spec
  have hs := hd.mono_left hsu
  obtain ⟨hu, hz, he⟩ := C.harmonic_spec hv hd
  obtain ⟨_, hz', he'⟩ := C.harmonic_spec hv hs
  apply sub_nonneg.mp
  refine C.minimumPrinciple (fun j => C.harmonic U V hv j - C.harmonic S V hv j) v
    (by simp [hz v hv', hz' v hv']) ?_ i
  intro j hj
  have h₁ : j ∉ U := by
    intro h
    rw [hu j h] at hj
    exact (sub_nonneg.mpr (C.harmonic_le_one hv hs j)).not_gt hj
  have h₂ : j ∉ V := by intro h; simp [hz j h, hz' j h] at hj
  rw [C.step_sub, ← he j h₁ h₂, ← he' j (fun h => h₁ (hsu h)) h₂]

/-- Stationary current times the success probability after the first step. -/
def current (S V : Finset (Fin n)) (hv : V.Nonempty) (i j : Fin n) : ℝ :=
  C.π i * C.P i j * (1 - C.harmonic S V hv j)

def flux (S V : Finset (Fin n)) (hv : V.Nonempty) (i : Fin n) : ℝ :=
  ∑ j, C.current S V hv i j

def capacity (S V : Finset (Fin n)) (hv : V.Nonempty) : ℝ :=
  ∑ i ∈ S, C.flux S V hv i

private lemma flux_nonneg {S V : Finset (Fin n)} (hv : V.Nonempty)
    (hd : Disjoint S V) (i : Fin n) : 0 ≤ C.flux S V hv i :=
  sum_nonneg fun j _ => mul_nonneg (mul_nonneg (C.law.1 i) (C.nonneg i j))
    (sub_nonneg.mpr (C.harmonic_le_one hv hd j))

theorem capacity_positive {U V : Finset (Fin n)} (hu : U.Nonempty)
    (hv : V.Nonempty) (hd : Disjoint U V) : 0 < C.capacity U V hv := by
  by_contra! h
  have hn (i : Fin n) (_ : i ∈ U) := C.flux_nonneg hv hd i
  have hz := (sum_eq_zero_iff_of_nonneg hn).mp
    (le_antisymm h (sum_nonneg hn))
  let v := hv.choose
  have hv' : v ∈ V := hv.choose_spec
  obtain ⟨u, hu'⟩ := hu
  obtain ⟨h₁, h₂, h₃⟩ := C.harmonic_spec hv hd
  have hp := C.minimumPrinciple (fun j => -C.harmonic U V hv j) v (by simp [h₂ v hv']) (by
    intro j hj
    have h₄ : j ∉ V := by intro e; simp [h₂ j e] at hj
    have he : C.harmonic U V hv j = C.step (C.harmonic U V hv) j := by
      by_cases h₅ : j ∈ U
      · have hf := hz j h₅
        simp only [flux, current, mul_assoc, ← mul_sum] at hf
        have hg := (mul_eq_zero.mp hf).resolve_left (C.positive j).ne'
        simp only [mul_sub, mul_one, sum_sub_distrib, C.row] at hg
        rw [h₁ j h₅]
        exact sub_eq_zero.mp hg
      · exact h₃ j h₅ h₄
    simp only [step, mul_neg, sum_neg_distrib, neg_le_neg_iff]
    exact he.le) u
  norm_num [h₁ u hu'] at hp

end Chain

structure Electrodes (D : OrientedDigraph n) where
  chain : Chain D
  U : Finset (Fin n)
  V : Finset (Fin n)
  left : U.Nonempty
  right : V.Nonempty
  separate : Disjoint U V

namespace Electrodes
variable (E : Electrodes D)

def charge (i : Fin n) : ℝ := if i ∈ E.U then E.chain.flux E.U E.V E.right i else 0

def cap : ℝ := E.chain.capacity E.U E.V E.right

/-- The numerator J with S = T ∩ U. -/
def corrected (T : Finset (Fin n)) : ℝ :=
  E.chain.capacity (T ∩ E.U) E.V E.right -
    ∑ i ∈ T ∩ E.U, ∑ j ∈ E.U \ (T ∩ E.U), E.chain.current (T ∩ E.U) E.V E.right i j

theorem cap_pos : 0 < E.cap := E.chain.capacity_positive E.left E.right E.separate

private lemma charge_nonneg (i : Fin n) : 0 ≤ E.charge i := by
  unfold charge
  split
  · exact E.chain.flux_nonneg E.right E.separate i
  · exact le_rfl

private lemma charge_sum : ∑ i, E.charge i = E.cap := by
  simp only [charge, sum_ite_mem, univ_inter]
  rfl

theorem charge_le_corrected (T : Finset (Fin n)) :
    ∑ i ∈ T, E.charge i ≤ E.corrected T := by
  simp only [charge, sum_ite_mem, corrected, Chain.capacity, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  let S := T ∩ E.U
  let A := E.U \ S
  change E.chain.flux E.U E.V E.right i ≤ E.chain.flux S E.V E.right i -
    ∑ j ∈ A, E.chain.current S E.V E.right i j
  have hc (j : Fin n) : E.chain.current E.U E.V E.right i j ≤
      E.chain.current S E.V E.right i j :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left
      (E.chain.harmonic_mono E.right E.separate inter_subset_right j) 1)
      (mul_nonneg (E.chain.law.1 i) (E.chain.nonneg i j))
  have hz : ∑ j ∈ A, E.chain.current E.U E.V E.right i j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have one := (E.chain.harmonic_spec E.right E.separate).1 j (mem_sdiff.mp hj).1
    simp only [Chain.current, one, sub_self, mul_zero]
  unfold Chain.flux
  rw [← sum_sdiff (subset_univ A) (f := E.chain.current E.U E.V E.right i), hz, add_zero,
    ← sum_sdiff (subset_univ A) (f := E.chain.current S E.V E.right i), add_sub_cancel_right]
  exact sum_le_sum fun j _ => hc j

end Electrodes

/-- Last-exit criterion (21), including its correction for a first jump
within the source electrode. Each pair may use its own chain. -/
theorem lastExit_weightedCH {I : Type*} [Fintype I] (E : I → Electrodes D)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1)
    (test : ∀ y, ∑ i, a i / (E i).cap *
      ((E i).corrected {y} + (q : ℝ) * (E i).corrected (D.inNbrs y)) ≤ 1) :
    WeightedBinaryCH q D := by
  let b := fun i => a i / (E i).cap
  have hb (i : I) : 0 ≤ b i := div_nonneg (ha i) (E i).cap_pos.le
  let μ := fun x => ∑ i, b i * (E i).charge x
  have he (T : Finset (Fin n)) :
      ∑ x ∈ T, μ x = ∑ i, b i * ∑ x ∈ T, (E i).charge x := by
    dsimp only [μ]
    rw [sum_comm]
    simp only [mul_sum]
  apply hasCHDualCert_implies_weightedBinaryCH
  refine ⟨μ, fun x => sum_nonneg fun i _ => mul_nonneg (hb i) ((E i).charge_nonneg x), ?_, ?_⟩
  · rw [he]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) ha1
    rw [Electrodes.charge_sum]
    exact div_mul_cancel₀ _ (E i).cap_pos.ne'
  · intro y
    rw [he, show μ y = ∑ i, b i * (E i).charge y from rfl, mul_sum, ← sum_add_distrib]
    refine (sum_le_sum fun i _ => ?_).trans (test y)
    have h₁ := (E i).charge_le_corrected {y}
    rw [sum_singleton] at h₁
    have h₂ := (E i).charge_le_corrected (D.inNbrs y)
    have h := mul_le_mul_of_nonneg_left (add_le_add h₁
      (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg q))) (hb i)
    rw [mul_add, mul_left_comm (b i) (q : ℝ)] at h
    exact h

/-- An extremal directed vertex-cycle packing. The Euler equation
`visit = ρ^(p-1)` is relaxed on zero-density vertices at the endpoint 1. -/
structure ModulusPacking (D : OrientedDigraph n) (I : Type*) [Fintype I] (p : ℝ) where
  exponent : 1 ≤ p
  carrier : I → Finset (Fin n)
  cycle : ∀ i, ∃ s, PathSimpleCycle D (carrier i) s
  b : I → ℝ
  pos : ∃ i, 0 < b i
  nonneg : ∀ i, 0 ≤ b i
  ρ : Fin n → ℝ
  density : ∀ x, 0 ≤ ρ x
  admissible : ∀ T s, PathSimpleCycle D T s → 1 ≤ ∑ x ∈ T, ρ x
  tight : ∀ i, 0 < b i → ∑ x ∈ carrier i, ρ x = 1
  euler : ∀ x, (∑ i, if x ∈ carrier i then b i else 0) = ρ x ^ (p-1) ∨
    p = 1 ∧ ρ x = 0 ∧ (∑ i, if x ∈ carrier i then b i else 0) ≤ 1

namespace ModulusPacking
variable {p : ℝ} {I : Type*} [Fintype I] (B : ModulusPacking D I p)

def visit (x : Fin n) : ℝ := ∑ i, if x ∈ B.carrier i then B.b i else 0

private lemma visit_nonneg (x : Fin n) : 0 ≤ B.visit x :=
  sum_nonneg fun i _ => by split; exact B.nonneg i; exact le_rfl

theorem energy_eq_mass :
    ∑ x, B.ρ x ^ p = ∑ i, B.b i := by
  calc
    _ = ∑ x, B.visit x * B.ρ x := by
      refine sum_congr rfl fun x _ => ?_
      have hp := B.exponent
      rcases B.euler x with he | ⟨he, hz, _⟩
      · rw [visit, he, ← Real.rpow_add_one' (B.density x) (by linarith), sub_add_cancel]
      · subst p
        simp [hz]
    _ = ∑ i, B.b i * ∑ x ∈ B.carrier i, B.ρ x := by
      simp only [visit, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      simp only [sum_ite_mem, univ_inter, mul_sum]
    _ = _ := sum_congr rfl fun i _ => by
      rcases (B.nonneg i).eq_or_lt with h | h
      · simp [← h]
      · rw [B.tight i h, mul_one]

private lemma supporting (x : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    B.ρ x ^ p + p * (B.visit x * t - B.ρ x ^ p) ≤ t ^ p := by
  have hp := B.exponent
  rcases B.euler x with h | ⟨h, _, he⟩
  · rw [visit, h]
    rcases (B.density x).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      rcases hp.eq_or_lt with h₁ | h₁
      · subst p
        simp
      · rw [Real.zero_rpow (by linarith : p ≠ 0),
          Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        simpa only [zero_mul, sub_zero, mul_zero, add_zero] using Real.rpow_nonneg ht p
    · have hs : -1 ≤ t / B.ρ x - 1 := by linarith [div_nonneg ht h₀.le]
      have hb := one_add_mul_self_le_rpow_one_add hs hp
      rw [show 1 + (t / B.ρ x - 1) = t / B.ρ x by ring, Real.div_rpow ht h₀.le] at hb
      calc
        _ = (1 + p * (t / B.ρ x - 1)) * B.ρ x ^ p := by
          rw [Real.rpow_sub_one h₀.ne']
          field_simp
        _ ≤ _ := (le_div_iff₀ (Real.rpow_pos_of_pos h₀ _)).mp hb
  · subst p
    rw [Real.rpow_one, Real.rpow_one, one_mul]
    have hle : B.visit x * t ≤ t := mul_le_of_le_one_left ht he
    linarith

/-- The packing equations actually minimize the p-energy against all
admissible densities, even at the linear endpoint. -/
theorem energy_minimal (r : Fin n → ℝ) (hr : ∀ x, 0 ≤ r x)
    (hs : ∀ T s, PathSimpleCycle D T s → 1 ≤ ∑ x ∈ T, r x) :
    ∑ x, B.ρ x ^ p ≤ ∑ x, r x ^ p := by
  have h : ∑ x, B.ρ x ^ p ≤ ∑ x, B.visit x * r x := by
    rw [B.energy_eq_mass]
    calc
      _ ≤ ∑ i, B.b i * ∑ x ∈ B.carrier i, r x := sum_le_sum fun i _ => by
        obtain ⟨s, e⟩ := B.cycle i
        exact le_mul_of_one_le_right (B.nonneg i) (hs _ s e)
      _ = _ := by
        simp only [visit, sum_mul, ite_mul, zero_mul]
        rw [sum_comm (f := fun x i => if x ∈ B.carrier i then B.b i * r x else 0)]
        simp only [sum_ite_mem, univ_inter, mul_sum]
  have hl := sum_le_sum (s := univ) fun x _ => B.supporting x (r x) (hr x)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hl
  exact (le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans B.exponent) (sub_nonneg.mpr h))).trans hl

private lemma visit_sum (T : Finset (Fin n)) :
    ∑ x ∈ T, B.visit x = ∑ i, B.b i * ((B.carrier i ∩ T).card : ℝ) := by
  unfold visit
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [sum_ite_mem, sum_const, nsmul_eq_mul, inter_comm T, mul_comm]

private lemma mass_pos : 0 < ∑ x, B.visit x := by
  rw [B.visit_sum]
  obtain ⟨i, hi⟩ := B.pos
  obtain ⟨s, hs⟩ := B.cycle i
  have h : 0 < ((B.carrier i ∩ univ).card : ℝ) := by
    rw [inter_univ]
    exact_mod_cast card_pos.mpr hs.nonempty
  exact sum_pos' (fun j _ => mul_nonneg (B.nonneg j) (Nat.cast_nonneg _))
    ⟨i, mem_univ _, mul_pos hi h⟩

/-- Directed p-modulus criterion (22). The packing may overcharge a
column on individual cycles. Only the weighted total is constrained. -/
theorem weightedCH
    (test : ∀ y, ∑ i, B.b i * ((q : ℝ) * ((B.carrier i ∩ D.inNbrs y).card : ℝ) +
      (if y ∈ B.carrier i then (1 : ℝ) else 0) - (B.carrier i).card) ≤ 0) :
    WeightedBinaryCH q D := by
  let M := ∑ x, B.visit x
  have hM : 0 < M := B.mass_pos
  apply hasCHDualCert_implies_weightedBinaryCH
  refine ⟨fun x => B.visit x / M, fun x => div_nonneg (B.visit_nonneg x) hM.le, ?_, ?_⟩
  · rw [← sum_div]
    exact div_self hM.ne'
  · intro y
    rw [← sum_div, ← mul_div_assoc, ← add_div, div_le_iff₀ hM, one_mul]
    change B.visit y + (q : ℝ) * ∑ i ∈ D.inNbrs y, B.visit i ≤ ∑ x, B.visit x
    rw [B.visit_sum, B.visit_sum]
    simp only [inter_univ]
    have h := test y
    simp only [mul_sub, mul_add, mul_ite, mul_one, mul_zero, sum_sub_distrib,
      sum_add_distrib, mul_left_comm (B.b _) (q : ℝ), ← mul_sum] at h
    unfold visit
    linarith

end ModulusPacking

end
end ReturnClock
end DATG.Capstone
