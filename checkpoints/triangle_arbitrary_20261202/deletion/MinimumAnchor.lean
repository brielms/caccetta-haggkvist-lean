import checkpoints.triangle_arbitrary_20261202.deletion.RootedTriple

namespace LeanCH.BR.TriangleDeletion
open Finset BRq3 BR45

/-- Count the parents of each candidate third vertex among the surviving
parents of the first two anchors. The two anchors already consume at least
one head from every row of that parent set. -/
theorem light_third {D : CH.Digraph} {W : Finset ℕ} {b a r : ℕ}
    (bw : b ∈ W) (aw : a ∈ W) (room : 2 < W.card)
    (upper : ∀ x ∈ W, (outN D W x).card ≤ r) :
    let U := W \ {b,a}
    let P := (inN D W b ∪ inN D W a) \ {b,a}
    ∃ c ∈ U, U.card*(inN D P c).card ≤ P.card*(r-1) := by
  classical
  let U := W \ {b,a}
  let P := (inN D W b ∪ inN D W a) \ {b,a}
  have cut : ({b,a} : Finset ℕ) ⊆ W := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact bw
    · simpa [mem_singleton.mp h] using aw
  have total := card_sdiff_add_card_eq_card cut
  have tw : ({b,a} : Finset ℕ).card ≤ 2 := by by_cases e : b=a <;> simp [e]
  have size : U.Nonempty := card_pos.mp (by dsimp only [U]; omega)
  have per (x : ℕ) (hx : x ∈ P) : (outN D U x).card ≤ r-1 := by
    have h := mem_union.mp (mem_sdiff.mp hx).1
    have xw : x∈W := h.elim (fun v => (mem_inN.mp v).1) (fun v => (mem_inN.mp v).1)
    have primary : ∃ y ∈ ({b,a} : Finset ℕ), D x y=true := by
      rcases h with xb|xa
      · exact ⟨b,by simp,(mem_inN.mp xb).2⟩
      · exact ⟨a,by simp,(mem_inN.mp xa).2⟩
    obtain ⟨y,hy,xy⟩ := primary
    have incl : outN D U x ⊆ (outN D W x).erase y := by
      intro z hz
      obtain ⟨⟨zw,off⟩,xz⟩ := (show (z∈W ∧ z∉({b,a}:Finset ℕ)) ∧ D x z=true from
        ⟨mem_sdiff.mp (mem_outN.mp hz).1,(mem_outN.mp hz).2⟩)
      exact mem_erase.mpr ⟨fun e => off (e ▸ hy),mem_outN.mpr ⟨zw,xz⟩⟩
    have low := card_le_card incl
    rw [card_erase_of_mem (mem_outN.mpr ⟨cut hy,xy⟩)] at low
    exact low.trans (Nat.sub_le_sub_right (upper x xw) 1)
  obtain ⟨c,hc,least⟩ := exists_min_image U (fun y => (inN D P y).card) size
  have count := dcount P U (fun x y => D x y=true)
  change (∑ x ∈ P, (outN D U x).card) = ∑ y ∈ U, (inN D P y).card at count
  have top := sum_le_sum per
  have low := sum_le_sum least
  rw [count] at top
  simp only [sum_const,smul_eq_mul] at low top
  exact ⟨c,hc,low.trans top⟩

/-- If the two anchor columns are disjoint then the parents counted by
light_third are exactly the surviving rows that lose at least two heads. -/
theorem third_obstruction {D : CH.Digraph} {W : Finset ℕ} {b a c : ℕ}
    (loop : ∀ x ∈ W, D x x=false) (ba : b ≠ a) (bc : b ≠ c) (ac : a ≠ c)
    (apart : Disjoint (inN D W b) (inN D W a)) :
    (W \ {b,a,c}).filter (fun x => 2 ≤ (outN D {b,a,c} x).card) =
      inN D ((inN D W b ∪ inN D W a) \ {b,a}) c := by
  ext x
  have cut := three_hits (D := D) (x := x) ba bc ac
  have no (xw : x∈W) : ¬(D x b=true ∧ D x a=true) := fun h =>
    disjoint_left.mp apart (mem_inN.mpr ⟨xw,h.1⟩) (mem_inN.mpr ⟨xw,h.2⟩)
  simp only [mem_filter,mem_sdiff,mem_insert,mem_singleton,mem_inN,mem_union,not_or]
  by_cases xw : x∈W
  · have h := no xw
    have xnc : D x c=true → x≠c := by rintro xc rfl; rw [loop _ xw] at xc; contradiction
    grind
  · simp [xw]

/-- A root with a unique parent a admits a removable triple if the parents
of a lack the capacity to cover all other vertices. At n=3r the displayed
strict inequality holds whenever a has at most three parents. -/
theorem unique_parent_triple {D : CH.Digraph} {W : Finset ℕ} {b a r : ℕ}
    (loop : ∀ x ∈ W, D x x=false) (bw : b∈W) (room : 2<W.card)
    (unique : inN D W b = {a}) (upper : ∀ x ∈ W, (outN D W x).card ≤ r)
    (budget : (inN D W a).card*(r-1) < W.card-2) :
    ∃ c ∈ W \ {b,a}, Removable D W {b,a,c} := by
  have pa : a ∈ inN D W b := by rw [unique]; simp
  have aw := (mem_inN.mp pa).1
  have ba : b≠a := by rintro rfl; have h := (mem_inN.mp pa).2; rw [loop _ bw] at h; contradiction
  have apart : Disjoint (inN D W b) (inN D W a) := by
    rw [unique,disjoint_singleton_left]
    exact fun h => by have e := (mem_inN.mp h).2; rw [loop _ aw] at e; contradiction
  obtain ⟨c,hc,avg⟩ := light_third bw aw room upper
  let P := (inN D W b ∪ inN D W a) \ {b,a}
  have incl : P ⊆ inN D W a := by
    intro u hu
    obtain ⟨h,n⟩ := mem_sdiff.mp hu
    rcases mem_union.mp h with one|right
    · rw [unique] at one
      exact False.elim (n (mem_insert_of_mem (by simpa using one : u ∈ ({a} : Finset ℕ))))
    · exact right
  have cards : (W\{b,a}).card=W.card-2 := by
    have cut : ({b,a} : Finset ℕ) ⊆ W := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro bw aw
    rw [card_sdiff_of_subset cut]
    simp [ba]
  have charge := Nat.mul_le_mul_right (r-1) (card_le_card incl)
  change (W\{b,a}).card*(inN D P c).card ≤ P.card*(r-1) at avg
  rw [cards] at avg
  have zero : inN D P c=∅ := by
    apply card_eq_zero.mp
    by_contra! h
    have bot := Nat.mul_le_mul_left (W.card-2) (show 1 ≤ (inN D P c).card by omega)
    rw [Nat.mul_one] at bot
    omega
  have out := (mem_sdiff.mp hc).2
  simp only [mem_insert,mem_singleton,not_or] at out
  have eq := third_obstruction loop ba (Ne.symm out.1) (Ne.symm out.2) apart
  change _ = inN D P c at eq
  rw [zero] at eq
  refine ⟨c,hc,fun x hx => ?_⟩
  by_contra! bad
  have hit : x ∈ (W\{b,a,c}).filter (fun y => 2 ≤ (outN D {b,a,c} y).card) := mem_filter.mpr ⟨hx,bad⟩
  rw [eq] at hit
  exact notMem_empty x hit

/-- At every degree below the top order a root of indegree at most three
can be removed together with at most one other vertex, producing an actual
lower-degree instance. The graph need not be triangle-free for this step. -/
theorem low_root_below_top {D : CH.Digraph} {W : Finset ℕ} {b r : ℕ}
    (bw : b∈W) (room : 2<W.card) (order : W.card<3*r)
    (low : (inN D W b).card≤3) (deg : ∀ v∈W, (outN D W v).card=r) :
    ∃ S ⊆ W, b∈S ∧ S.card≤2 ∧ (W\S).Nonempty ∧ (W\S).card≤3*(r-1) ∧
      ∀ v∈W\S, r-1≤(outN D (W\S) v).card := by
  have build {S : Finset ℕ} (sub : S ⊆ W) (mark : b∈S) (size : S.card≤2)
      (ord : W.card-S.card≤3*(r-1)) (cap : Removable D W S) :
      ∃ T ⊆ W, b∈T ∧ T.card≤2 ∧ (W\T).Nonempty ∧ (W\T).card≤3*(r-1) ∧
        ∀ v∈W\T, r-1≤(outN D (W\T) v).card := by
    have rem := card_sdiff_of_subset sub
    refine ⟨S,sub,mark,size,card_pos.mp (by omega),by omega,?_⟩
    exact survivor_degree (fun v hv => (deg v hv).ge) cap
  by_cases enough : W.card≤3*r-2
  · apply build (S:={b}) (singleton_subset_iff.mpr bw) (mem_singleton_self b) (by simp) (by simp; omega)
    exact fun x _ => (card_le_card outN_subset).trans (by simp)
  obtain ⟨a,ha,avg⟩ := sparse_partner bw (by omega) (r:=r)
    (fun u hu => (deg u (mem_inN.mp hu).1).le)
  have total := Nat.mul_le_mul_right (r-1) low
  have empty : inN D W b ∩ inN D W a=∅ := by
    apply card_eq_zero.mp
    by_contra! pos
    have charge := Nat.mul_le_mul_left (W.card-1) (show 1 ≤ (inN D W b ∩ inN D W a).card by omega)
    rw [Nat.mul_one] at charge
    omega
  obtain ⟨ne,aw⟩ := mem_erase.mp ha
  have sub : ({b,a} : Finset ℕ) ⊆ W := insert_subset bw (singleton_subset_iff.mpr aw)
  have two : ({b,a} : Finset ℕ).card=2 := by simp [Ne.symm ne]
  apply build sub (by simp) two.le (by omega)
  intro x hx
  have xw := (mem_sdiff.mp hx).1
  have apart : ¬(D x b=true ∧ D x a=true) := by
    rintro ⟨xb,xa⟩
    have h : x ∈ inN D W b ∩ inN D W a := mem_inter.mpr ⟨mem_inN.mpr ⟨xw,xb⟩,mem_inN.mpr ⟨xw,xa⟩⟩
    rw [empty] at h
    exact notMem_empty _ h
  cases xb : D x b <;> cases xa : D x a <;>
    simp_all [outN, card_filter, -sum_boole, Ne.symm ne]

end LeanCH.BR.TriangleDeletion

/-- info: 'LeanCH.BR.TriangleDeletion.unique_parent_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.unique_parent_triple
/-- info: 'LeanCH.BR.TriangleDeletion.low_root_below_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.low_root_below_top
