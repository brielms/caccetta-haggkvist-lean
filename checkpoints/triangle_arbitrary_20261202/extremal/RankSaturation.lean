import checkpoints.triangle_arbitrary_20261202.extremal.BundleSwitch

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Base large enough that one column at the next level outweighs all
columns at the previous level together. -/
def rankScore (A : V → V → Prop) [DecidableRel A] : ℕ :=
  ∑ u, (Fintype.card V+2)^(inN A u).card

variable {A : V → V → Prop} [DecidableRel A] {d : ℕ}

theorem exists_rank_maximum_capped (g : Regular A d) {H : ℕ} (cap : ∀ u, (inN A u).card≤H) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E), Regular E d ∧
      (∀ u, (inN E u).card≤H) ∧ ∀ (F : V → V → Prop) [DecidableRel F],
        Regular F d → (∀ u, (inN F u).card≤H) → rankScore F ≤ rankScore E := by
  classical
  let n := Fintype.card V
  let witness := fun k => ∃ (F : V → V → Prop) (_ : DecidableRel F), Regular F d ∧
    (∀ u, (inN F u).card≤H) ∧ rankScore F=k
  let S := (range (n*(n+2)^n+1)).filter witness
  have member (F : V → V → Prop) [DecidableRel F] (reg : Regular F d)
      (hi : ∀ u, (inN F u).card≤H) : rankScore F∈S := by
    have bound := sum_le_sum (s:=(univ : Finset V)) (fun u _ =>
      Nat.pow_le_pow_right (show 0<n+2 by omega) (card_le_univ (inN F u)))
    simp only [sum_const,card_univ,smul_eq_mul] at bound
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),⟨F,inferInstance,reg,hi,rfl⟩⟩
  obtain ⟨k,hk,largest⟩ := exists_max_image S id ⟨_,member A g cap⟩
  obtain ⟨E,dec,reg,hi,eqn⟩ := (mem_filter.mp hk).2
  exact ⟨E,dec,reg,hi,fun F _ ok lim => eqn ▸ largest _ (member F ok lim)⟩

theorem exists_rank_maximum (g : Regular A d) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E), Regular E d ∧
      ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → rankScore F ≤ rankScore E := by
  obtain ⟨E,dec,reg,_,maximal⟩ := exists_rank_maximum_capped g (fun u => card_le_univ (inN A u))
  exact ⟨E,dec,reg,fun F _ ok => maximal F ok (fun u => card_le_univ _)⟩

/-- For any nonempty set T of neutral vertices which a root y misses in
two steps, one member of T sends its entire row to vertices of indegree at
least I(y)+|T|. Otherwise the row bundle would create a new column at that
level while retaining every previous column at that level and above. -/
theorem high_row_in_fresh_capped (g : Regular A d) {H : ℕ} (cap : ∀ u, (inN A u).card≤H)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d →
      (∀ u, (inN F u).card≤H) → rankScore F ≤ rankScore A)
    (y : V) {T : Finset V} (safe : T ⊆ freshParents A y) (live : T.Nonempty)
    (room : (inN A y).card+T.card≤H) :
    ∃ x∈T, ∀ b∈outN A x, (inN A y).card+T.card ≤ (inN A b).card := by
  classical
  let n := Fintype.card V
  let B := n+2
  let L := (inN A y).card+T.card
  by_contra! bad
  have get (x : V) : ∃ b, x∈T → A x b ∧ (inN A b).card<L := by
    by_cases h : x∈T
    · obtain ⟨b,hb,low⟩ := bad x h
      exact ⟨b,fun _ => ⟨(mem_outN ..).mp hb,low⟩⟩
    · exact ⟨y,fun h' => (h h').elim⟩
  choose donor hd using get
  let E := fun u v => if u∈T then v=y ∨ (v≠donor u ∧ A u v) else A u v
  have reg : Regular E d := prescribed_switch g y T donor safe (fun x hx => (hd x hx).1)
  have lift : inN E y=T ∪ inN A y := by ext x; by_cases h : x∈T <;> simp [E,h]
  have apart : Disjoint T (inN A y) :=
    disjoint_left.mpr (fun _ hx inc => (mem_sdiff.mp (safe hx)).2 inc)
  have gain : (inN E y).card=L := by rw [lift,card_union_of_disjoint apart]; exact Nat.add_comm .. 
  let S := univ.filter (fun b => (inN A b).card<L)
  have countPos := card_pos.mpr live
  have yin : y∈S := mem_filter.mpr ⟨mem_univ _,by dsimp [L]; omega⟩
  have same (b : V) (out : b∉S) : inN E b=inN A b := by
    have by' : b≠y := fun eq => out (eq ▸ yin)
    ext u
    by_cases hu : u∈T
    · have diff : b≠donor u := fun eq => out (mem_filter.mpr ⟨mem_univ _,eq ▸ (hd u hu).2⟩)
      simp [E,hu,by',diff]
    · simp [E,hu]
  have unchanged := sum_congr (s₁:=univ\S) rfl (fun b hb =>
    congrArg (fun F : Finset V => B^F.card) (same b (mem_sdiff.mp hb).2))
  have split (F : V → V → Prop) [DecidableRel F] : rankScore F =
      (∑ b∈univ\S,B^(inN F b).card)+(∑ b∈S,B^(inN F b).card) :=
    (sum_sdiff (f:=fun b => B^(inN F b).card) (subset_univ S)).symm
  have lim (b : V) : (inN E b).card≤H := by
    by_cases by' : b=y
    · simpa only [by',gain,L] using room
    · apply (card_le_card ?_).trans (cap b)
      intro u hu
      by_cases h : u∈T
      · have e : E u b := (mem_inN ..).mp hu
        have hit : b≠donor u ∧ A u b := by simpa [E,h,by'] using e
        exact (mem_inN ..).mpr hit.2
      · simpa [E,h] using hu
  have limit := maximal E reg lim
  rw [split E,split A,unchanged] at limit
  have lower := single_le_sum (s:=S) (f:=fun b => B^(inN E b).card) (fun _ _ => Nat.zero_le _) yin
  rw [gain] at lower
  have prev (b : V) (hb : b∈S) : B^(inN A b).card ≤ B^(L-1) :=
    Nat.pow_le_pow_right (show 0<B by dsimp [B]; omega) (by have := (mem_filter.mp hb).2; omega)
  have upper := sum_le_sum prev
  simp only [sum_const,smul_eq_mul] at upper
  have within : S.card<B := by have := card_le_univ S; dsimp [B,n]; omega
  have positive : 0<B^(L-1) := Nat.pow_pos (by dsimp [B]; omega)
  have strict := Nat.mul_lt_mul_of_pos_right within positive
  have step : B^L=B*B^(L-1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by dsimp [L]; omega)
    rw [hk,Nat.succ_sub_one,pow_succ,Nat.mul_comm]
  omega

theorem high_row_in_fresh (g : Regular A d)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → rankScore F ≤ rankScore A)
    (y : V) {T : Finset V} (safe : T ⊆ freshParents A y) (live : T.Nonempty) :
    ∃ x∈T, ∀ b∈outN A x, (inN A y).card+T.card ≤ (inN A b).card := by
  let H := Fintype.card V+(inN A y).card+T.card
  exact high_row_in_fresh_capped (H:=H) g (fun u => by have := card_le_univ (inN A u); dsimp [H]; omega)
    (fun F _ ok _ => maximal F ok) y safe live (by dsimp [H]; omega)

/-- In a single extremal orientation, a root which misses k>0 neutral
vertices forces at least d vertices of indegree at least I(y)+k. -/
theorem high_columns_of_fresh (g : Regular A d)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → rankScore F ≤ rankScore A)
    (y : V) (live : (freshParents A y).Nonempty) :
    d ≤ (univ.filter (fun b => (inN A y).card+(freshParents A y).card≤(inN A b).card)).card := by
  obtain ⟨x,_,high⟩ := high_row_in_fresh g maximal y (Subset.rfl) live
  rw [←g.degree x]
  exact card_le_card (fun b hb => mem_filter.mpr ⟨mem_univ _,high b hb⟩)

/-- If a root below the imposed ceiling has sufficiently few strict
second neighbours, at least d vertices attain the ceiling simultaneously. -/
theorem cap_count_of_small_second (g : Regular A d) {H : ℕ} (cap : ∀ u, (inN A u).card≤H)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d →
      (∀ u, (inN F u).card≤H) → rankScore F ≤ rankScore A)
    (y : V) (below : (inN A y).card<H)
    (small : 1+d+H+(second A y).card≤Fintype.card V) :
    d ≤ (univ.filter (fun b => (inN A b).card=H)).card := by
  have parents : inN A y⊆eligible A y := by
    intro x hx
    have e := (mem_inN ..).mp hx
    exact (eligible_iff ..).mpr ⟨by rintro rfl; exact g.digon _ _ e e,
      g.digon _ _ e,fun m ym mx => g.triangle _ _ _ ym mx e⟩
  have count := card_sdiff_add_card_eq_card parents
  have size := eligible_size g y
  obtain ⟨T,sub,cards⟩ := exists_subset_card_eq
    (show H-(inN A y).card≤(freshParents A y).card by unfold freshParents; omega)
  obtain ⟨x,_,high⟩ := high_row_in_fresh_capped g cap maximal y sub (card_pos.mp (by omega)) (by omega)
  rw [←g.degree x]
  exact card_le_card (fun b hb => mem_filter.mpr ⟨mem_univ _,by have := high b hb; have := cap b; omega⟩)

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.high_columns_of_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.high_columns_of_fresh

/-- info: 'CH.CompromiseGeneric.RowReplacement.cap_count_of_small_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.cap_count_of_small_second
