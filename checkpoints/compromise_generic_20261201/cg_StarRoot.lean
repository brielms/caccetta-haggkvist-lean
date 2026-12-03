import checkpoints.compromise_generic_20261201.cg_StarPopulation
import checkpoints.compromise_generic_20261201.cg_SecondBudget
import checkpoints.compromise_generic_20261201.cg_RootSquares

namespace CH.CompromiseGeneric.StarSampling
open Finset CH.CompromiseSeven MaxRoot
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

def actual (adj : V → V → Prop) [DecidableRel adj] (y u : V) : Counts :=
  ⟨(outN adj u ∩ outN adj y).card,(outN adj u ∩ neutral adj y).card,(outN adj u ∩ inN adj y).card,
   (inN adj u ∩ outN adj y).card,(inN adj u ∩ neutral adj y).card,(inN adj u ∩ inN adj y).card⟩

omit [Fintype V] in
theorem split_inter (S K A : Finset V) (sub : A⊆K) :
    (S∩A).card+(S∩(K\A)).card=(S∩K).card := by
  have e : S∩(K\A)=(S∩K)\A := by ext x; simp [and_assoc]
  have f : (S∩K)∩A=S∩A := by ext x; simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,sub h.2⟩,h.2⟩⟩
  have eq:=card_sdiff_add_card_inter (S∩K) A
  rw [f,←e] at eq
  omega

theorem root_parts (lo : ∀ u, ¬adj u u) (di : ∀ u v, adj u v → ¬adj v u) (y : V) (S : Finset V) :
    (S∩outN adj y).card+(S∩neutral adj y).card+(S∩inN adj y).card+(if y∈S then 1 else 0)=S.card := by
  have py : inN adj y ⊆ univ.erase y := by
    intro x hx; exact mem_erase.mpr ⟨by rintro rfl; exact lo _ ((mem_inN ..).mp hx),mem_univ _⟩
  have eq:=split_inter S (univ.erase y) (inN adj y) py
  have eq' := split_inter S (available adj y) (outN adj y) (rows_available di y)
  have inter : S∩univ.erase y=S.erase y := by ext x; simp [and_comm]
  rw [inter] at eq
  change (S∩inN adj y).card+(S∩available adj y).card=(S.erase y).card at eq
  change (S∩outN adj y).card+(S∩neutral adj y).card=(S∩available adj y).card at eq'
  by_cases member : y∈S
  · rw [card_erase_of_mem member] at eq; simp only [ite_eq_left member]; have := card_pos.mpr ⟨y,member⟩; omega
  · rw [erase_eq_of_notMem member] at eq; simp only [ite_eq_right member]; omega

theorem incidence_space (lo : ∀ u, ¬adj u u) (di : ∀ u v, adj u v → ¬adj v u) (u : V) (S : Finset V) :
    (outN adj u ∩ S).card+(inN adj u ∩ S).card+(if u∈S then 1 else 0) ≤ S.card := by
  let O := outN adj u ∩ S
  let I := inN adj u ∩ S
  have dis : Disjoint O I := disjoint_left.mpr fun x hx hi =>
    di _ _ ((mem_outN ..).mp (mem_inter.mp hx).1) ((mem_inN ..).mp (mem_inter.mp hi).1)
  have sub : O ∪ I ⊆ S.erase u := by
    intro x hx
    rcases mem_union.mp hx with m | m
    · exact mem_erase.mpr ⟨by rintro rfl; exact lo _ ((mem_outN ..).mp (mem_inter.mp m).1),(mem_inter.mp m).2⟩
    · exact mem_erase.mpr ⟨by rintro rfl; exact lo _ ((mem_inN ..).mp (mem_inter.mp m).1),(mem_inter.mp m).2⟩
  have h:=card_le_card sub
  rw [card_union_of_disjoint dis] at h
  change O.card+I.card+(if u∈S then 1 else 0)≤S.card
  by_cases hu : u∈S
  · rw [card_erase_of_mem hu] at h; simp only [ite_eq_left hu]; have := card_pos.mpr ⟨u,hu⟩; omega
  · rw [erase_eq_of_notMem hu] at h; simpa [hu] using h

theorem valid_actual (lo : ∀ u, ¬adj u u) (di : ∀ u v, adj u v → ¬adj v u)
    (tri : ∀ a b c, adj a b → adj b c → ¬adj c a) (d : ℕ)
    (reg : ∀ u, (outN adj u).card=d) (small : SmallUpTo adj d) (y u : V) (uy : u≠y)
    (largest : ∀ v, (inN adj v).card ≤ (inN adj y).card)
    (none : mark adj y true=∅) (width : (neutral adj y).card≤d) :
    (actual adj y u).valid d (inN adj y).card (neutral adj y).card (tag adj y true u)=true := by
  let a := tag adj y true u
  let O := outN adj u
  let I := inN adj u
  let A := outN adj y
  let Z := neutral adj y
  let P := inN adj y
  have ca : a=0 ↔ u∈A := (tag_zero ..).trans (mem_outN ..).symm
  have cp : a=3 ↔ u∈P := (tag_three di ..).trans (mem_inN ..).symm
  have cz : a=2 ↔ u∈Z := by simpa only [none,sdiff_empty] using tag_two (adj:=adj) y u true uy
  have cs : a=0 ∨ a=2 ∨ a=3 := by dsimp [a,tag]; rw [none]; split_ifs <;> simp_all
  have yo : y∈O ↔ a=3 := (mem_outN ..).trans ((tag_three di ..).symm)
  have yi : y∈I ↔ a=0 := (mem_inN ..).trans ((tag_zero ..).symm)
  have Acount : A.card=d := reg y
  have out := root_parts lo di y O
  have inc := root_parts lo di y I
  rw [if_congr yo rfl rfl,show O.card=d from reg u] at out
  rw [if_congr yi rfl rfl] at inc
  have indeg : I.card≤P.card := largest u
  have spaceA:=incidence_space lo di u A
  have spaceZ:=incidence_space lo di u Z
  have spaceP:=incidence_space lo di u P
  rw [if_congr ca.symm rfl rfl,Acount] at spaceA
  rw [if_congr cz.symm rfl rfl] at spaceZ
  rw [if_congr cp.symm rfl rfl] at spaceP
  have az : a=0 → (O∩P).card=0 ∧ (I∩Z).card=0 := by
    intro ha
    have au := ca.mp ha
    constructor
    · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (mem_sdiff.mp (row_heads_available di tri y au (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
    · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have arc := (mem_inN ..).mp (mem_inter.mp hx).1
      have marked : x∈mark adj y true := mem_filter.mpr ⟨(mem_inter.mp hx).2,Or.inr
        ⟨u,mem_inter.mpr ⟨(mem_outN ..).mpr arc,au⟩⟩⟩
      simp [none] at marked
  have zmiss : a=2 → (O∩A).card=0 := by
    intro hz
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro x hx
    have marked : u∈mark adj y true := mem_filter.mpr ⟨cz.mp hz,Or.inr ⟨x,hx⟩⟩
    simp [none] at marked
  have pmiss : a=3 → (I∩A).card=0 := by
    intro hp
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro x hx
    exact tri y x u ((mem_outN ..).mp (mem_inter.mp hx).2) ((mem_inN ..).mp (mem_inter.mp hx).1)
      ((mem_inN ..).mp (cp.mp hp))
  have row : (O∩A).card=0 ∨ 3*((I∩A).card+(I∩Z).card)+2*(O∩A).card+(if a=3 then 1 else 4)≤3*Z.card := by
    by_cases zero : (O∩A).card=0
    · exact Or.inl zero
    apply Or.inr
    have hit := budget lo di tri d reg small y u (card_pos.mp (Nat.pos_of_ne_zero zero))
    have part := split_inter I (available adj y) A (rows_available di y)
    change (I∩A).card+(I∩Z).card=(I∩available adj y).card at part
    rw [part]
    have side : u∈available adj y ↔ a≠3 := by simp [available,uy,←cp, P]
    by_cases hp : a=3 <;> simpa [side,hp,O,I,A,Z] using hit
  have other : (O∩Z).card=0 ∨ 3*((I∩Z).card+(I∩P).card)+2*(O∩Z).card+(if a=0 then 1 else 4)+3*d≤3*(Z.card+P.card) := by
    by_cases zero : (O∩Z).card=0
    · exact Or.inl zero
    apply Or.inr
    have hit := neutral_budget lo di tri d reg small y u none width (card_pos.mp (Nat.pos_of_ne_zero zero))
    have dis : Disjoint (I∩Z) (I∩P) := disjoint_left.mpr fun _ hz hp =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hz).2).1).2 (mem_inter.mp hp).2
    have side : u∈farSide adj y ↔ a≠0 := by
      change u∈Z∪P ↔ _
      rw [mem_union,←cz,←cp]; omega
    have part : I∩farSide adj y=(I∩Z)∪(I∩P) := inter_union_distrib_left ..
    rw [part,card_union_of_disjoint dis] at hit
    by_cases ha : a=0 <;> simpa [side,ha,O,I,Z,P] using hit
  change (⟨(O∩A).card,(O∩Z).card,(O∩P).card,(I∩A).card,(I∩Z).card,(I∩P).card⟩ : Counts).valid d P.card Z.card a=true
  simp only [Counts.valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
  rcases cs with ha | ha | ha <;> simp_all [O,I,A,Z,P]

theorem fromCounts_on (c v : ℕ → ℕ) (p : List ℕ) (agree : ∀ i ∈ p, c i=v i) :
    fromCounts c p=fromCounts v p := by
  induction p generalizing c v with
  | nil => rfl
  | cons i is ih =>
    simp only [fromCounts,agree i (by simp)]
    congr 1
    exact ih _ _ (fun j hj => by rw [agree j (by simp [hj])])

theorem eval_on (b : ℕ → ℕ) (a : ℕ) (c v : ℕ → ℕ) (ws : List Weight)
    (agree : ∀ t ∈ ws, ∀ i ∈ t.pattern, c i=v i) : eval b a c ws=eval b a v ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [eval,eval,fromCounts_on c v w.pattern (agree w (by simp)),ih (fun t ht => agree t (by simp [ht]))]

theorem arc_frequencies (lo : ∀ u, ¬adj u u) (di : ∀ u v, adj u v → ¬adj v u)
    (y u : V) (none : mark adj y true=∅) :
    ∀ i ∈ [1,2,7,8,10,11], frequencies ((univ.erase y).erase u)
      (fun x => code (tag adj y true x) (mode adj u x)) i = (actual adj y u).entry i := by
  let B : Finset V := univ.erase y
  let col := tag adj y true
  let typ := fun x => code (col x) (mode adj u x)
  have row (x : V) (_ : x∈B) : col x=0 ↔ x∈outN adj y := (tag_zero ..).trans (mem_outN ..).symm
  have neut (x : V) (hx : x∈B) : col x=2 ↔ x∈neutral adj y := by
    simpa only [none,sdiff_empty] using tag_two (adj:=adj) y x true (mem_erase.mp hx).1
  have par (x : V) (_ : x∈B) : col x=3 ↔ x∈inN adj y := (tag_three di ..).trans (mem_inN ..).symm
  have subA : outN adj y⊆B := (rows_available di y).trans sdiff_subset
  have subZ : neutral adj y⊆B := sdiff_subset.trans (sdiff_subset : available adj y⊆B)
  have subP : inN adj y⊆B := fun x hx => mem_erase.mpr ⟨by rintro rfl; exact lo _ ((mem_inN ..).mp hx),mem_univ _⟩
  have one (x : V) : mode adj u x=1 ↔ x∈outN adj u := by simp only [mem_outN]; unfold mode; split_ifs <;> simp_all
  have two (x : V) : mode adj u x=2 ↔ x∈inN adj u := by simp only [mem_inN]; unfold mode; split_ifs <;> simp_all
  have noO : u∉outN adj u := fun h => lo _ ((mem_outN ..).mp h)
  have noI : u∉inN adj u := fun h => lo _ ((mem_inN ..).mp h)
  have cell (j m : ℕ) (hm : m<3) (S T : Finset V) (sub : S⊆B) (self : u∉T)
      (colour : ∀ x∈B, col x=j ↔ x∈S) (orientation : ∀ x, mode adj u x=m ↔ x∈T) :
      frequencies (B.erase u) typ (3*j+m)=(T∩S).card := by
    unfold frequencies
    congr 1
    ext x
    have small : mode adj u x<3 := by unfold mode; split_ifs <;> decide
    have key : typ x=3*j+m ↔ col x=j ∧ mode adj u x=m := by dsimp [typ,code]; omega
    simp only [mem_filter,mem_erase,key,mem_inter]
    exact ⟨fun h => ⟨(orientation x).mp h.2.2,(colour x h.1.2).mp h.2.1⟩,
      fun h => ⟨⟨by rintro rfl; exact self h.1,sub h.2⟩,(colour x (sub h.2)).mpr h.2,(orientation x).mpr h.1⟩⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell 0 1 (by decide) _ _ subA noO row one
  · exact cell 0 2 (by decide) _ _ subA noI row two
  · exact cell 2 1 (by decide) _ _ subZ noO neut one
  · exact cell 2 2 (by decide) _ _ subZ noI neut two
  · exact cell 3 1 (by decide) _ _ subP noO par one
  · exact cell 3 2 (by decide) _ _ subP noI par two

/-- At zero returns the fixed colour and arc bans leave at most four
independent natural coordinates per vertex. -/
theorem eval_of_tables {d h z a N : ℕ} (bd : d<N) (bh : h<N) (bz : z<N) (s : Counts) (ws : List Weight)
    (valid : s.valid d h z a=true)
    (tables : ∀ i, i=0 ∨ i=2 ∨ i=3 → ∀ x y v w : Fin N, stateCheck d h z i x y v w ws=true) :
    eval (stateScale 3) a s.entry ws≤0 := by
  obtain ⟨oa,oz,op,ia,iz,ip⟩ := s
  let val : Counts := ⟨oa,oz,op,ia,iz,ip⟩
  have ok := valid
  simp only [Counts.valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  have get (x y v w : Fin N) (eq : decode d a x y v w=val) : eval (stateScale 3) a val.entry ws≤0 := by
    have it := tables a (by tauto) x y v w
    simpa only [stateCheck,eq,show val.valid d h z a=true from valid,Bool.not_true,Bool.false_or,decide_eq_true_eq] using it
  rcases (show a=0 ∨ a=2 ∨ a=3 by tauto) with rfl | rfl | rfl
  · simp at ok
    apply get ⟨oa,by omega⟩ ⟨ia,by omega⟩ ⟨ip,by omega⟩ ⟨0,by omega⟩
    simp [decode,val]; omega
  · simp at ok
    apply get ⟨oz,by omega⟩ ⟨ia,by omega⟩ ⟨iz,by omega⟩ ⟨ip,by omega⟩
    simp [decode,val]; omega
  · simp at ok
    apply get ⟨oa,by omega⟩ ⟨oz,by omega⟩ ⟨iz,by omega⟩ ⟨ip,by omega⟩
    simp [decode,val]; omega

/-- A signed polynomial may be tested on the sum over the whole population.
This permits additional constraints across vertices at any return count. -/
theorem excludes_state_sum (lo : ∀ u, ¬adj u u) (di : ∀ u v, adj u v → ¬adj v u)
    (tri : ∀ a b c, adj a b → adj b c → ¬adj c a) (d : ℕ)
    (reg : ∀ u, (outN adj u).card=d) (small : SmallUpTo adj d) (y : V)
    (largest : ∀ v, (inN adj v).card ≤ (inN adj y).card) (room : 5≤Fintype.card V) (split : Bool)
    (w : ℕ → BudgetTable.Row) (f : ℕ → PairMoment.Factors) (ws : List Weight)
    (fit : ∀ t ∈ ws, t.pattern.length≤3)
    (valid : ∑ u ∈ univ.erase y, eval (stateScale 3) (tag adj y split u)
      (frequencies ((univ.erase y).erase u) (fun x => code (tag adj y split x) (mode adj u x))) ws ≤ 0)
    (checked : ∀ p : Fin 256, FullFour.checkPalette (fun a b c e ab ac ae bc be ce =>
      PairMoment.netScore (rootShape adj y split) w (fun i => PairMoment.dot (f i)) a b c e ab ac ae bc be ce +
      sampleScore (Fintype.card V-1) ws a b c e ab ac ae bc be ce)
      (BudgetTable.admit (rootShape adj y split)) p.val=true) : False := by
  let B : Finset V := univ.erase y
  let col := tag adj y split
  let typ := fun u x => code (col x) (mode adj u x)
  have size : B.card=Fintype.card V-1 := by simp [B]
  apply excludes_root_adjusted lo di tri d reg small y largest room split w f
    (observed (sampleScale (Fintype.card V-1)) col typ ws) (sampleScore (Fintype.card V-1) ws) checked
  · rw [←size,transfer B col typ 3 ws fit]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) valid
  · exact observed_on_four di _ col ws

/-- An integer state polynomial and a pair-square certificate checked on
four-label samples exclude the root. The order and degree are free. -/
theorem excludes_zero (lo : ∀ u, ¬adj u u) (di : ∀ u v, adj u v → ¬adj v u)
    (tri : ∀ a b c, adj a b → adj b c → ¬adj c a) (d : ℕ)
    (reg : ∀ u, (outN adj u).card=d) (small : SmallUpTo adj d) (y : V)
    (largest : ∀ v, (inN adj v).card ≤ (inN adj y).card) (room : 5≤Fintype.card V)
    (none : mark adj y true=∅) (width : (neutral adj y).card≤d)
    (w : ℕ → BudgetTable.Row) (f : ℕ → PairMoment.Factors) (ws : List Weight)
    (fit : ∀ t ∈ ws, t.pattern.length≤3) (support : ∀ t ∈ ws, ∀ i ∈ t.pattern, i∈[1,2,7,8,10,11])
    (valid : ∀ a (s : Counts), s.valid d (inN adj y).card (neutral adj y).card a=true →
      eval (stateScale 3) a s.entry ws≤0)
    (checked : ∀ p : Fin 256, FullFour.checkPalette (fun a b c e ab ac ae bc be ce =>
      PairMoment.netScore (rootShape adj y true) w (fun i => PairMoment.dot (f i)) a b c e ab ac ae bc be ce +
      sampleScore (Fintype.card V-1) ws a b c e ab ac ae bc be ce)
      (BudgetTable.admit (rootShape adj y true)) p.val=true) : False := by
  apply excludes_state_sum lo di tri d reg small y largest room true w f ws fit _ checked
  apply sum_nonpos
  intro u hu
  have agree := arc_frequencies lo di y u none
  rw [eval_on _ _ _ (actual adj y u).entry _ (fun t ht i hi => agree i (support t ht i hi))]
  exact valid _ _ (valid_actual lo di tri d reg small y u (mem_erase.mp hu).1 largest none width)

end CH.CompromiseGeneric.StarSampling

/-- info: 'CH.CompromiseGeneric.StarSampling.excludes_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.StarSampling.excludes_zero
