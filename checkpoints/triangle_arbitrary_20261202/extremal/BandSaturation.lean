import checkpoints.triangle_arbitrary_20261202.extremal.RankSaturation
import Mathlib.Combinatorics.Hall.Basic

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} [DecidableRel A] {d : ℕ}

def InBand (A : V → V → Prop) [DecidableRel A] (lo hi : ℕ) :=
  ∀ u, lo≤(inN A u).card ∧ (inN A u).card≤hi

/-- A regular orientation in a prescribed two-sided indegree band can be
chosen to maximize its descending indegree profile within that band. -/
theorem exists_band_maximum (g : Regular A d) {lo hi : ℕ} (band : InBand A lo hi) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E), Regular E d ∧ InBand E lo hi ∧
      ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → InBand F lo hi → rankScore F≤rankScore E := by
  classical
  let witness := fun k => ∃ (F : V → V → Prop) (_ : DecidableRel F),
    Regular F d ∧ InBand F lo hi ∧ rankScore F=k
  let n := Fintype.card V
  let S := (range (n*(n+2)^n+1)).filter witness
  have member (F : V → V → Prop) [DecidableRel F] (reg : Regular F d) (lim : InBand F lo hi) :
      rankScore F∈S := by
    have bound := sum_le_sum (s:=(univ : Finset V)) (fun u _ =>
      Nat.pow_le_pow_right (show 0<n+2 by omega) (card_le_univ (inN F u)))
    simp only [sum_const,card_univ,smul_eq_mul] at bound
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),⟨F,inferInstance,reg,lim,rfl⟩⟩
  obtain ⟨k,hk,largest⟩ := exists_max_image S id ⟨_,member A g band⟩
  obtain ⟨E,dec,reg,lim,eqn⟩ := (mem_filter.mp hk).2
  exact ⟨E,dec,reg,lim,fun F _ ok bound => eqn ▸ largest _ (member F ok bound)⟩

private theorem rise {E : V → V → Prop} [DecidableRel E] {level : ℕ} {y : V}
    (old : (inN A y).card<level) (gain : (inN E y).card=level)
    (keep : ∀ b, level≤(inN A b).card → inN E b=inN A b) : rankScore A<rankScore E := by
  let n := Fintype.card V
  let B := n+2
  let S := univ.filter (fun b => (inN A b).card<level)
  have yin : y∈S := mem_filter.mpr ⟨mem_univ _,old⟩
  have same (b : V) (hb : b∈univ\S) : inN E b=inN A b := by
    apply keep
    by_contra! bad
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)
  have unchanged := sum_congr (s₁:=univ\S) rfl (fun b hb =>
    congrArg (fun F : Finset V => B^F.card) (same b hb))
  have split (F : V → V → Prop) [DecidableRel F] : rankScore F =
      (∑ b∈univ\S,B^(inN F b).card)+(∑ b∈S,B^(inN F b).card) :=
    (sum_sdiff (f:=fun b => B^(inN F b).card) (subset_univ S)).symm
  rw [split E,split A,unchanged]
  have lower := single_le_sum (s:=S) (f:=fun b => B^(inN E b).card) (fun _ _ => Nat.zero_le _) yin
  rw [gain] at lower
  have prev (b : V) (hb : b∈S) : B^(inN A b).card ≤ B^(level-1) :=
    Nat.pow_le_pow_right (show 0<B by dsimp [B]; omega) (by have := (mem_filter.mp hb).2; omega)
  have upper := sum_le_sum prev
  simp only [sum_const,smul_eq_mul] at upper
  have within : S.card<B := by have := card_le_univ S; dsimp [B,n]; omega
  have strict := Nat.mul_lt_mul_of_pos_right within (Nat.pow_pos (show 0<B by dsimp [B]; omega) :
    0<B^(level-1))
  have step : B^level=B*B^(level-1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show level≠0 by omega)
    rw [hk,Nat.succ_sub_one,pow_succ,Nat.mul_comm]
  omega

/-- A matching to distinct middle-level donor columns would improve the
rank profile while preserving both bounds. Hall supplies an actual deficient
subset of tails in every band-maximizing graph. -/
theorem hall_obstruction (g : Regular A d) {lo hi : ℕ} (band : InBand A lo hi)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → InBand F lo hi → rankScore F≤rankScore A)
    (y : V) {T : Finset V} (safe : T⊆freshParents A y) (live : T.Nonempty)
    (room : (inN A y).card+T.card≤hi) :
    ∃ S : Finset T, (S.biUnion (fun x => (outN A x.val).filter
      (fun b => lo<(inN A b).card ∧ (inN A b).card<(inN A y).card+T.card))).card < S.card := by
  classical
  let L := (inN A y).card+T.card
  let donors := fun x : T => (outN A x.val).filter (fun b => lo<(inN A b).card ∧ (inN A b).card<L)
  by_contra! hall
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective donors).mp hall
  let donor := fun x => if h : x∈T then f ⟨x,h⟩ else x
  have data (x : V) (hx : x∈T) : A x (donor x) ∧ lo<(inN A (donor x)).card ∧ (inN A (donor x)).card<L := by
    have e := mem_filter.mp (hf ⟨x,hx⟩)
    simpa only [donor,dite_eq_left hx] using And.intro ((mem_outN ..).mp e.1) e.2
  let E := fun u v => if u∈T then v=y ∨ (v≠donor u ∧ A u v) else A u v
  have reg : Regular E d := prescribed_switch g y T donor safe (fun x hx => (data x hx).1)
  have lift : inN E y=T∪inN A y := by ext x; by_cases h : x∈T <;> simp [E,h]
  have apart : Disjoint T (inN A y) := disjoint_left.mpr (fun _ h e => (mem_sdiff.mp (safe h)).2 e)
  have gain : (inN E y).card=L := by rw [lift,card_union_of_disjoint apart]; exact Nat.add_comm ..
  have exactCol (b : V) (by' : b≠y) : inN E b=inN A b\(T.filter (fun x => donor x=b)) := by
    ext x
    by_cases h : x∈T
    · by_cases eq : donor x=b
      · simp [E,h,eq,by']
      · simp [E,h,eq,Ne.symm eq,by']
    · simp [E,h]
  have bound (b : V) : (T.filter (fun x => donor x=b)).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨ut,ub⟩ := mem_filter.mp hu
    obtain ⟨vt,vb⟩ := mem_filter.mp hv
    have eq : f ⟨u,ut⟩=f ⟨v,vt⟩ := by simpa only [donor,dite_eq_left ut,dite_eq_left vt] using ub.trans vb.symm
    exact congrArg Subtype.val (inj eq)
  have fixed (b : V) (outside : ∀ x∈T, donor x≠b) (by' : b≠y) : inN E b=inN A b := by
    rw [exactCol b by',filter_eq_empty_iff.mpr outside,sdiff_empty]
  have lim : InBand E lo hi := by
    intro b
    by_cases by' : b=y
    · subst b; rw [gain]; have := (band y).1; dsimp only [L]; omega
    rw [exactCol b by']
    refine ⟨?_,(card_le_card sdiff_subset).trans (band b).2⟩
    by_cases some : ∃ x∈T, donor x=b
    · obtain ⟨x,hx,rfl⟩ := some
      have pos := (data x hx).2.1
      have count := card_sdiff_add_card_inter (inN A (donor x)) (T.filter (fun u => donor u=donor x))
      have one := (card_le_card (inter_subset_right (s₁:=inN A (donor x)))).trans (bound (donor x))
      omega
    · push Not at some
      rw [filter_eq_empty_iff.mpr some,sdiff_empty]
      exact (band b).1
  have hpos := card_pos.mpr live
  have old : (inN A y).card<L := by dsimp [L]; omega
  apply (maximal E reg lim).not_gt
  apply rise old gain
  intro b rich
  apply fixed b
  · intro x hx eq
    have lc := (data x hx).2.2
    rw [eq] at lc
    omega
  · rintro rfl; omega

/-- When k missing neutral tails could raise the root to level L, at
least d+1-k vertices lie at the floor or at/above L. -/
theorem band_level_count (g : Regular A d) {lo hi : ℕ} (band : InBand A lo hi)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → InBand F lo hi → rankScore F≤rankScore A)
    (y : V) {T : Finset V} (safe : T⊆freshParents A y) (live : T.Nonempty)
    (room : (inN A y).card+T.card≤hi) :
    d+1 ≤ (univ.filter (fun b => (inN A b).card=lo ∨
      (inN A y).card+T.card≤(inN A b).card)).card+T.card := by
  let L := (inN A y).card+T.card
  let P := univ.filter (fun b => (inN A b).card=lo ∨ L≤(inN A b).card)
  let middle := fun x : T => (outN A x.val).filter (fun b => lo<(inN A b).card ∧ (inN A b).card<L)
  obtain ⟨S,short⟩ := hall_obstruction g band maximal y safe live room
  change (S.biUnion middle).card<S.card at short
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt short)
  have cover : outN A x.val⊆P∪S.biUnion middle := by
    intro b hb
    by_cases h : b∈P
    · exact mem_union_left _ h
    · have middle' : lo<(inN A b).card ∧ (inN A b).card<L := by
        have absent : ¬((inN A b).card=lo ∨ L≤(inN A b).card) :=
          fun present => h (mem_filter.mpr ⟨mem_univ _,present⟩)
        have lower := (band b).1
        omega
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hb,middle'⟩⟩)
  have count := (card_le_card cover).trans (card_union_le ..)
  rw [g.degree] at count
  have width : S.card≤T.card := by simpa using card_le_univ S
  change d+1≤P.card+T.card
  omega

/-- In the near-regular family, an eligible root can force a linear number
of vertices exactly on the two boundaries of the prescribed fixed band. -/
theorem band_endpoints (g : Regular A d) {lo hi : ℕ} (band : InBand A lo hi)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → InBand F lo hi → rankScore F≤rankScore A)
    (y : V) (below : (inN A y).card<hi)
    (small : 1+d+hi+(second A y).card≤Fintype.card V) :
    d+1 ≤ (univ.filter (fun b => (inN A b).card=lo ∨ (inN A b).card=hi)).card+(hi-(inN A y).card) := by
  have parents : inN A y⊆eligible A y := by
    intro x hx
    have e := (mem_inN ..).mp hx
    exact (eligible_iff ..).mpr ⟨by rintro rfl; exact g.digon _ _ e e,
      g.digon _ _ e,fun m ym mx => g.triangle _ _ _ ym mx e⟩
  have size := eligible_size g y
  have count := card_sdiff_add_card_eq_card parents
  obtain ⟨T,sub,cards⟩ := exists_subset_card_eq
    (show hi-(inN A y).card≤(freshParents A y).card by unfold freshParents; omega)
  have key := band_level_count g band maximal y sub (card_pos.mp (by omega)) (by omega)
  have lev : (inN A y).card+T.card=hi := by omega
  have setEq : univ.filter (fun b => (inN A b).card=lo ∨ hi≤(inN A b).card)=
      univ.filter (fun b => (inN A b).card=lo ∨ (inN A b).card=hi) := by
    ext b; have := (band b).2; simp only [mem_filter,mem_univ,true_and]; omega
  rwa [lev,setEq,cards] at key

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.hall_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.hall_obstruction

/-- info: 'CH.CompromiseGeneric.RowReplacement.band_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.band_endpoints
