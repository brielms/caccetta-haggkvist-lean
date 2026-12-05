import checkpoints.shen_extension.MinimalPowerDescent
import checkpoints.shen_extension.MinimumOrderProfile
import checkpoints.shen_extension.ShapeClimbRoot
import checkpoints.shen_extension.LayerWindowReach
import checkpoints.shen_extension.LayerWindowReturn
import LeanCH.BR.BRWeightedStrictPrime
import LeanCH.BR.BRWeightedTightCut

namespace LeanCH.BR.LayerWindowPayment
open Finset BRq2 BRq3 BR45 WeightedSD CHRuleCatalog BypassDegreeDescent

/-- The fixed-cutoff consequence of induction used by the layer payment argument. -/
def Core (q n : ℕ) : Prop :=
  ∀ {D : CH.Digraph} {U : Finset ℕ} {d : ℕ}, U.card < n → QFree D U q →
    U.Nonempty → U.card ≤ q * d → ∃ v ∈ U, (outN D U v).card < d

/-- The minimum-degree descent and the minimum-order source cover complementary quotas.
This also applies after thinning the source graph on its original vertex set. -/
theorem native_core {p : Input} (least : MinimalChild p) (hq : 1 ≤ cutoff p)
    (X : ShenMinimumOrder.Source (cutoff p) p.s) : Core (cutoff p) X.V.card := by
  intro D U d smaller free live size
  by_contra! allRows
  have pos : 0 < d := by
    by_contra! zero
    have dz : d = 0 := by omega
    rw [dz,Nat.mul_zero] at size
    have positive := Finset.card_pos.mpr live
    omega
  by_cases lower : d < p.s
  · exact MinimalPowerDescent.lower_host least hq pos lower D U live size free allRows
  · exact smaller.not_ge (X.least D U free (fun v hv => (Nat.le_of_not_gt lower).trans (allRows v hv)) live)

/-- The same fixed-cutoff consequence on the smaller graphs of a weighted leaf. -/
theorem weighted_core {q n} (small : SmallerSmallRow q n) : Core q n := by
  intro D U d order free live size
  obtain ⟨v,hv,low⟩ := small D U order free (fun _ => 1) (by simp) live
  have ones : outW D U (fun _ => 1) v = ((outN D U v).card : ℚ) := by
    rw [outW_eq_mass]
    simp [mass]
  rw [row, ones] at low
  simp [mass] at low
  refine ⟨v,hv,?_⟩
  by_contra! large
  have high : U.card ≤ q * (outN D U v).card := size.trans (Nat.mul_le_mul_left _ large)
  have cast : (U.card : ℚ) ≤ (q : ℚ) * ((outN D U v).card : ℚ) := by exact_mod_cast high
  linarith

private theorem count_heads {r v : ℕ} {D : CH.Digraph} {V U T F : Finset ℕ}
    (degree : r ≤ (outN D V v).card) (heads : outN D V v ⊆ (U ∪ T) ∪ F) :
    r ≤ (outN D U v).card + (outN D T v).card + (outN D F v).card := by
  have cover : outN D V v ⊆ (outN D U v ∪ outN D T v) ∪ outN D F v := by
    intro y hy
    have edge := (mem_outN.mp hy).2
    rcases mem_union.mp (heads hy) with inside | next
    · rcases mem_union.mp inside with kept | tail
      · exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨kept,edge⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_outN.mpr ⟨tail,edge⟩))
    · exact mem_union_right _ (mem_outN.mpr ⟨next,edge⟩)
  have outer := degree.trans ((card_le_card cover).trans (card_union_le _ _))
  have inner := card_union_le (outN D U v) (outN D T v)
  omega

/-- After removing the exceptional tails, the same vertex pays the internal quota
and records its actual heads in the exceptional set and in the next layer. -/
theorem window_row {q n r e : ℕ} {D : CH.Digraph} {V U T F : Finset ℕ}
    (core : Core q n) (free : QFree D U q) (order : U.card < n) (live : U.Nonempty)
    (fits : U.card ≤ q * (e + 1)) (degree : ∀ v ∈ U, r ≤ (outN D V v).card)
    (heads : ∀ v ∈ U, outN D V v ⊆ (U ∪ T) ∪ F) :
    ∃ v ∈ U, (outN D U v).card ≤ e ∧
      r ≤ (outN D U v).card + (outN D T v).card + (outN D F v).card := by
  obtain ⟨v,hv,low⟩ := core order free live fits
  exact ⟨v,hv,by omega,count_heads (degree v hv) (heads v hv)⟩

private theorem tight_at {r e t v : ℕ} {D : CH.Digraph} {U F : Finset ℕ}
    (low : (outN D U v).card ≤ e) (short : e + F.card < r)
    (count : r ≤ (outN D U v).card + (outN D {t} v).card + (outN D F v).card) :
    r = e + F.card + 1 ∧ (outN D U v).card = e ∧
      D v t = true ∧ ∀ y ∈ F, D v y = true := by
  classical
  have tail : (outN D {t} v).card ≤ 1 := by simpa using (card_le_card (@outN_subset D {t} v))
  have next := card_le_card (@outN_subset D F v)
  have full : outN D F v = F := eq_of_subset_of_card_le outN_subset (by omega)
  have hit : D v t = true := by
    by_contra h
    have off : D v t = false := by cases edge : D v t <;> simp_all
    have empty : outN D {t} v = ∅ := by simp [outN,off]
    rw [empty,card_empty] at count
    omega
  exact ⟨by omega,by omega,hit,fun y hy => (mem_outN.mp (full.symm ▸ hy : y ∈ outN D F v)).2⟩

/-- If one tail can send arcs arbitrarily far back, underpayment uses the last
unit of slack. One surviving row then hits that tail and every next-layer vertex. -/
theorem single_tail {q n r e t : ℕ} {D : CH.Digraph} {V U F : Finset ℕ}
    (core : Core q n) (free : QFree D U q) (order : U.card < n) (live : U.Nonempty)
    (fits : U.card ≤ q * (e + 1)) (degree : ∀ v ∈ U, r ≤ (outN D V v).card)
    (heads : ∀ v ∈ U, outN D V v ⊆ (U ∪ {t}) ∪ F) (short : e + F.card < r) :
    r = e + F.card + 1 ∧ ∃ v ∈ U, (outN D U v).card = e ∧
      D v t = true ∧ ∀ y ∈ F, D v y = true := by
  obtain ⟨v,hv,low,count⟩ := window_row core free order live fits degree heads
  obtain ⟨eqn,tight⟩ := tight_at low short count
  exact ⟨eqn,v,hv,tight⟩

/-- A short path from a back head of the exceptional tail to each possible full
fan suffices for payment. Only these named fan rows need a path. -/
theorem pay_by_return {q n r e t : ℕ} {D : CH.Digraph} {V U F : Finset ℕ}
    (core : Core q n) (free : QFree D V q) (sub : U ⊆ V) (tv : t ∈ V)
    (order : U.card < n) (live : U.Nonempty) (fits : U.card ≤ q * (e + 1))
    (degree : ∀ v ∈ U, r ≤ (outN D V v).card)
    (heads : ∀ v ∈ U, outN D V v ⊆ (U ∪ {t}) ∪ F)
    (reach : ∀ v ∈ U, (outN D U v).card = e → (∀ y ∈ F, D v y = true) →
      ∃ b ∈ V, D t b = true ∧ ∃ m, m + 2 ≤ q ∧ Walk D V b v m) : r ≤ e + F.card := by
  by_contra! short
  obtain ⟨_,v,hv,tight,vt,fan⟩ := single_tail core (free.mono_set sub) order live fits degree heads short
  obtain ⟨b,hb,tb,m,room,path⟩ := reach v hv tight fan
  exact free b (m+2) (by omega) room ((path.snoc tv vt).snoc hb tb)

/-- When all surviving parents of the exceptional tail are one level below
the top, none of them can also feed a vertex in the new BFS shell. -/
theorem pay_of_early_parents {q n r e t u j : ℕ} {D : CH.Digraph} {V U F : Finset ℕ}
    (core : Core q n) (free : QFree D U q) (order : U.card < n) (live : U.Nonempty)
    (fits : U.card ≤ q * (e + 1)) (degree : ∀ v ∈ U, r ≤ (outN D V v).card)
    (heads : ∀ v ∈ U, outN D V v ⊆ (U ∪ {t}) ∪ F)
    (newHead : ∃ y ∈ F, y ∈ V ∧ y ∉ ball D V u (j + 1))
    (parents : ∀ v ∈ U, D v t = true → v ∈ ball D V u j) : r ≤ e + F.card := by
  by_contra! short
  obtain ⟨_,v,hv,_,vt,fan⟩ := single_tail core free order live fits degree heads short
  obtain ⟨y,hy,yv,fresh⟩ := newHead
  exact fresh (ball_step (parents v hv vt) yv (fan y hy))

/-- An observed window may contain back arcs throughout. It suffices to cap
the non-future heads at those rows whose retained degree is below d. -/
theorem pay_of_low_rows {q n r d e : ℕ} {D : CH.Digraph} {V U F : Finset ℕ}
    (core : Core q n) (free : QFree D U q) (order : U.card < n) (live : U.Nonempty)
    (fits : U.card ≤ q * d) (degree : ∀ v ∈ U, r ≤ (outN D V v).card)
    (cost : ∀ v ∈ U, (outN D U v).card < d → (outN D (V \ F) v).card ≤ e) :
    r ≤ e + F.card := by
  classical
  obtain ⟨v,hv,low⟩ := core order free live fits
  have cover : outN D V v ⊆ outN D (V \ F) v ∪ F := by
    intro y hy
    by_cases yf : y ∈ F
    · exact mem_union_right _ yf
    · obtain ⟨yv,vy⟩ := mem_outN.mp hy
      exact mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨yv,yf⟩,vy⟩)
  exact (degree v hv).trans (((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (cost v hv low) _))

/-- On the native source use the actual ball difference after erasing a marked
tail. Underpayment exhibits either another row with an arc into the earlier
ball, or a row feeding the erased label and the entire next shell. -/
theorem native_annulus {p : Input} (least : MinimalChild p) (hq : 1 ≤ cutoff p)
    (X : ShenMinimumOrder.Source (cutoff p) p.s) (u j k t e : ℕ) (root : u ∈ X.V) :
    let U := ((ball X.D X.V u k) \ (ball X.D X.V u j)).erase t
    let F := (ball X.D X.V u (k+1)) \ (ball X.D X.V u k)
    U.Nonempty → U.card ≤ cutoff p * (e+1) → e + F.card < p.s →
    ∃ v ∈ U, (outN X.D U v).card ≤ e ∧
      ((∃ b ∈ ball X.D X.V u j, b ≠ t ∧ X.D v b = true) ∨
       (p.s = e + F.card + 1 ∧ (outN X.D U v).card = e ∧ X.D v t = true ∧
        ∀ y ∈ F, X.D v y = true)) := by
  classical
  intro U F live fits short
  have inside : U ⊆ ball X.D X.V u k := fun _ hv => (mem_sdiff.mp (mem_erase.mp hv).2).1
  have sub := inside.trans ball_subset
  have outside : u ∉ U := fun hu => (mem_sdiff.mp (mem_erase.mp hu).2).2 (self_mem_ball root)
  have order := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨u,root,outside⟩)
  obtain ⟨v,hv,low⟩ := native_core least hq X order (X.free.mono_set sub) live fits
  refine ⟨v,hv,by omega,?_⟩
  by_cases early : ∃ b ∈ ball X.D X.V u j, b ≠ t ∧ X.D v b = true
  · exact Or.inl early
  right
  apply tight_at (by omega) short
  apply count_heads (X.degree v (sub hv))
  intro b hb
  obtain ⟨bv,vb⟩ := mem_outN.mp hb
  by_cases bt : b = t
  · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr bt))
  by_cases old : b ∈ ball X.D X.V u k
  · have before : b ∉ ball X.D X.V u j := fun bj => early ⟨b,bj,bt,vb⟩
    exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨bt,mem_sdiff.mpr ⟨old,before⟩⟩))
  · exact mem_union_right _ (mem_sdiff.mpr ⟨ball_step (inside hv) bv vb,old⟩)

/-- The actual first four shells of the regular source. A fourth-layer deficit
beyond the q+1 exception forces either an early second-layer arc or at least
two distinct returning vertices in the third layer. -/
theorem fourth_shell {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (r7 : 7 ≤ r) (u : ℕ) (root : u ∈ X.V) (rq : r ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (L 2).card ≤ r+1 → 3 ≤ (L 3).card → (L 3).card ≤ r+1 →
    r ≤ (L 4).card ∨ ((L 3).card = q+1 ∧ r = (L 4).card+1 ∧ r ≤ (L 5).card) ∨
      (∃ w ∈ L 2, (outN X.D (L 1) w).Nonempty) ∨
      2 ≤ ((L 3).filter (fun z => (outN X.D (L 1 ∪ L 2) z).Nonempty)).card := by
  classical
  intro L ww z3 zw
  let T := (L 3).filter fun z => (outN X.D (L 1 ∪ L 2) z).Nonempty
  by_cases early : ∃ w ∈ L 2, (outN X.D (L 1) w).Nonempty
  · exact Or.inr (Or.inr (Or.inl early))
  by_cases many : 2 ≤ T.card
  · exact Or.inr (Or.inr (Or.inr many))
  have marked : ∃ t ∈ L 3, ∀ z ∈ T, z = t := by
    by_cases hit : T.Nonempty
    · obtain ⟨t,ht⟩ := hit
      exact ⟨t,(mem_filter.mp ht).1,fun z hz => card_le_one.mp (show T.card ≤ 1 by omega) z hz t ht⟩
    · obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < (L 3).card)
      exact ⟨t,ht,fun z hz => (hit ⟨z,hz⟩).elim⟩
  obtain ⟨t,tz,only⟩ := marked
  have sub (j : ℕ) : L j ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  have pk (v) (vp : v ∈ L 1) : outN X.D X.V v ⊆ L 1 ∪ L 2 := by
    intro y hy
    obtain ⟨j,j1,j2,yj⟩ := ShapeClimbRoot.head_mem X.free root (by decide : 1 ≤ 1) (by omega) vp hy
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · exact mem_union_left _ yj
    · exact mem_union_right _ yj
  have wk (v) (vw : v ∈ L 2) : outN X.D X.V v ⊆ L 2 ∪ L 3 := by
    intro y hy
    obtain ⟨j,j1,j3,yj⟩ := ShapeClimbRoot.head_mem X.free root (by decide : 1 ≤ 2) (by omega) vw hy
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
    · exact (early ⟨v,vw,y,mem_outN.mpr ⟨yj,(mem_outN.mp hy).2⟩⟩).elim
    · exact mem_union_left _ yj
    · exact mem_union_right _ yj
  have tk (v) (vz : v ∈ L 3) : outN X.D X.V v ⊆ (L 1 ∪ L 2) ∪ (L 3 ∪ L 4) := by
    intro y hy
    obtain ⟨j,j1,j4,yj⟩ := ShapeClimbRoot.head_mem X.free root (by decide : 1 ≤ 3) (by omega) vz hy
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ yj)
    · exact mem_union_left _ (mem_union_right _ yj)
    · exact mem_union_right _ (mem_union_left _ yj)
    · exact mem_union_right _ (mem_union_right _ yj)
  have zk (v) (vz : v ∈ L 3) (vt : v ≠ t) : outN X.D X.V v ⊆ L 3 ∪ L 4 := fun y hy =>
    (mem_union.mp (tk v vz hy)).resolve_left (fun old => vt (only v (mem_filter.mpr
      ⟨vz,y,mem_outN.mpr ⟨old,(mem_outN.mp hy).2⟩⟩)))
  have width := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have pred := ShapeClimbRoot.parent_mem (i:=2) root (by decide) tz
  rcases LayerWindowReach.top_payment X.free rq (sub 1) (sub 2) (sub 3) width.le ww z3
    (Or.inr ⟨r7,zw⟩) X.degree tz pred pk wk zk (tk t tz) with paid | ⟨wide,_,closed⟩
  · exact Or.inl paid
  · by_cases paid : r ≤ (L 4).card
    · exact Or.inl paid
    have fk (v) (vf : v ∈ L 4) : outN X.D X.V v ⊆ ((L 1 ∪ L 2) ∪ L 3) ∪ (L 4 ∪ L 5) := by
      intro y hy
      obtain ⟨j,j1,j5,yj⟩ := ShapeClimbRoot.head_mem X.free root (by decide : 1 ≤ 4) (by omega) vf hy
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ yj))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ yj))
      · exact mem_union_left _ (mem_union_right _ yj)
      · exact mem_union_right _ (mem_union_left _ yj)
      · exact mem_union_right _ (mem_union_right _ yj)
    exact Or.inr (Or.inl ⟨wide,LayerWindowReturn.recovery X.free (by omega) rq (sub 1) (sub 2)
      (sub 3) (sub 4) width.le ww z3 wide.le X.degree pk wk closed fk (Nat.lt_of_not_ge paid)⟩)

end LeanCH.BR.LayerWindowPayment

#print axioms LeanCH.BR.LayerWindowPayment.native_core
#print axioms LeanCH.BR.LayerWindowPayment.weighted_core
#print axioms LeanCH.BR.LayerWindowPayment.window_row
#print axioms LeanCH.BR.LayerWindowPayment.single_tail
#print axioms LeanCH.BR.LayerWindowPayment.pay_by_return
#print axioms LeanCH.BR.LayerWindowPayment.pay_of_early_parents
#print axioms LeanCH.BR.LayerWindowPayment.pay_of_low_rows
#print axioms LeanCH.BR.LayerWindowPayment.native_annulus
#print axioms LeanCH.BR.LayerWindowPayment.fourth_shell
