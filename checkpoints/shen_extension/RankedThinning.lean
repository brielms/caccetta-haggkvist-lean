import checkpoints.shen_extension.RankedHeadChoices

namespace LeanCH.BR.RankedThinning
open Finset BRq2 BRq3 BR45 WeightedSD BRsub RankedHeadChoices Closure.ForwardShortcutLayers

/-- Test a proposed set of outgoing neighbours against the original retained rows. -/
def pays (q : ℕ) (D : CH.Digraph) (U : Finset ℕ) (w : ℕ → ℚ) (i : ℕ) (A : Finset ℕ) : Prop :=
  let score := w i + q * mass A w
  mass U w < score ∧ ∀ j ∈ U, mass U w ≤ ((q:ℚ)-1)*(score-mass U w)+row q D U w j

open Classical in
noncomputable def bad (q : ℕ) (D : CH.Digraph) (U : Finset ℕ) (w : ℕ → ℚ) :=
  U.filter (fun i => ¬ pays q D U w i (outN D U i))

noncomputable def best (q : ℕ) (D : CH.Digraph) (U : Finset ℕ) (w : ℕ → ℚ) (k : ℕ) :=
  let T := bad q D U w
  U \ layer D U T (offTargets T (pays q D U w)) k

private theorem arcs_mono {D E : CH.Digraph} {U : Finset ℕ} {w : ℕ → ℚ} (q)
    (sub : ∀ i j, E i j = true → D i j = true) (nn : ∀ j ∈ U, 0 ≤ w j) (i) :
    row q E U w i ≤ row q D U w i := by
  simp only [row,outW_eq_mass]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mass_mono (fun _ jm => mem_outN.mpr ⟨outN_subset jm,sub _ _ (mem_outN.mp jm).2⟩)
      (fun _ jm => nn _ (outN_subset jm))) (Nat.cast_nonneg q)) _

private theorem pay_more {q D U w i A B} (hq : 1 ≤ q) (nn : ∀ j ∈ U, 0 ≤ w j)
    (bs : B ⊆ U) (sub : A ⊆ B) (paid : pays q D U w i A) : pays q D U w i B := by
  have inc := mul_le_mul_of_nonneg_left (mass_mono sub (fun _ jm=>nn _ (bs jm))) (Nat.cast_nonneg (α:=ℚ) q)
  have hi := add_le_add_right inc (w i)
  have factor : (0:ℚ) ≤ (q:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hq)
  exact ⟨paid.1.trans_le hi,fun j ju => (paid.2 j ju).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hi _) factor) _)⟩

/-- Every start feasible in any thinning belongs to the native recurrence. -/
theorem maximal {q D E U w} (hq : 1 ≤ q) (nn : ∀ j ∈ U, 0 ≤ w j)
    (sub : ∀ i j, E i j = true → D i j = true) (k) :
    heads q E U w k ⊆ best q D U w k := by
  classical
  let T := bad q D U w
  let L := layer D U T (offTargets T (pays q D U w))
  have native {i} (a : Allowed q E U w i) : pays q D U w i (outN E U i) := by
    have sc : w i+q*mass (outN E U i) w = row q E U w i := by rw [row,outW_eq_mass]
    unfold pays
    dsimp only
    rw [sc]
    exact ⟨a.1,fun j ju => (a.2 j ju).trans (add_le_add_right (arcs_mono q sub nn j) _)⟩
  have inc (i) : outN E U i ⊆ outN D U i := fun _ jm => mem_outN.mpr ⟨outN_subset jm,sub _ _ (mem_outN.mp jm).2⟩
  have away (l h) (hu : h ∈ U) (good : ∀ i ∈ ball E U h l,Allowed q E U w i) : h ∉ L l := by
    induction l generalizing h with
    | zero =>
      have a := native (good h (mem_ball.mpr ⟨hu,0,le_rfl,.refl _⟩))
      exact fun ht => (mem_filter.mp ht).2 (pay_more hq nn outN_subset (inc h) a)
    | succ l ih =>
      have older := ih h hu (fun i im => good i (ball_mono_radius (Nat.le_succ l) im))
      have a := native (good h (mem_ball.mpr ⟨hu,0,Nat.zero_le _,.refl _⟩))
      intro hit
      rcases mem_union.mp hit with old|newRow
      · exact older old
      apply (mem_filter.mp newRow).2
      right
      apply pay_more hq nn (sdiff_subset.trans outN_subset) _ a
      intro j jm
      refine mem_sdiff.mpr ⟨inc h jm,ih j (outN_subset jm) ?_⟩
      intro i im
      obtain ⟨iu,d,dl,path⟩ := mem_ball.mp im
      exact good i (mem_ball.mpr ⟨iu,d+1,by omega,.step (outN_subset jm) (mem_outN.mp jm).2 path⟩)
  intro h hh
  obtain ⟨hu,good⟩ := mem_filter.mp hh
  exact mem_sdiff.mpr ⟨hu,away k h hu good⟩

/-- One simultaneous thinning realizes all the optimal starting vertices. -/
theorem attained {q D U w} (hq : 1 ≤ q) (nn : ∀ j ∈ U, 0 ≤ w j) (k) :
    ∃ E : CH.Digraph, (∀ i j, E i j=true → D i j=true) ∧ heads q E U w k = best q D U w k := by
  classical
  let T := bad q D U w
  let ok := offTargets T (pays q D U w)
  have base (i) (iu : i ∈ U) : ok i (outN D U i) := by
    by_cases p : pays q D U w i (outN D U i)
    · exact Or.inr p
    · exact Or.inl (mem_filter.mpr ⟨iu,p⟩)
  obtain ⟨E,sub,feasible,unchanged,_,detect⟩ := realize_layers base k
  refine ⟨E,sub,Subset.antisymm (maximal hq nn sub k) ?_⟩
  intro h hh
  obtain ⟨hu,off⟩ := mem_sdiff.mp hh
  apply mem_filter.mpr
  refine ⟨hu,?_⟩
  intro i im
  obtain ⟨iu,l,le,path⟩ := mem_ball.mp im
  have outside : i ∉ T := fun it => off (detect k le_rfl h hu ⟨i,it,l,le,path⟩)
  have p := (feasible i iu).resolve_left outside
  have sc : w i+q*mass (outN E U i) w = row q E U w i := by rw [row,outW_eq_mass]
  refine ⟨sc ▸ p.1,fun j ju => ?_⟩
  by_cases jt : j ∈ T
  · have equal : outN E U j = outN D U j := by ext v; simp only [mem_outN,unchanged j jt]
    have eq : row q E U w j = row q D U w j := by simp only [row,outW_eq_mass,equal]
    rw [eq,←sc]
    exact p.2 j ju
  · have paid := ((feasible j ju).resolve_left jt).1
    change mass U w < w j+q*mass (outN E U j) w at paid
    have fj : mass U w < row q E U w j := by simpa only [row,outW_eq_mass] using paid
    have fq : (0:ℚ) ≤ (q:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hq)
    exact fj.le.trans (le_add_of_nonneg_left (mul_nonneg fq (sub_nonneg.mpr (sc ▸ p.1).le)))

theorem pair_iff {q D V} (hq : 1 ≤ q) :
    Closure.RankedMerge.PairPays q D V ↔ ∃ U ⊆ V, U.card+1<V.card ∧ ∃ w : ℕ→ℚ,
      (∀i ∈ U,0<w i) ∧ mass U w < q*mass (best q D U w (q-2)) w := by
  rw [RankedHeadChoices.pair_iff hq]
  constructor
  · rintro ⟨U,us,room,E,sub,w,pos,heavy⟩
    have bound := maximal hq (fun j ju => (pos j ju).le) sub (q-2)
    exact ⟨U,us,room,w,pos,heavy.trans_le (mul_le_mul_of_nonneg_left
      (mass_mono bound (fun _ jm => (pos _ (mem_sdiff.mp jm).1).le)) (Nat.cast_nonneg q))⟩
  · rintro ⟨U,us,room,w,pos,heavy⟩
    obtain ⟨E,sub,eq⟩ := attained hq (fun j ju => (pos j ju).le) (q-2)
    exact ⟨U,us,room,E,sub,w,pos,eq ▸ heavy⟩

open Classical in
/-- Repeating a single native row test computes the optimum. The comparison
rows always use the original retained carrier U. -/
noncomputable def rounds (q : ℕ) (D : CH.Digraph) (U : Finset ℕ) (w : ℕ → ℚ) : ℕ → Finset ℕ
  | 0 => U
  | k+1 => let S := rounds q D U w k
           S.filter (fun i => pays q D U w i (outN D S i))

theorem best_eq_rounds (q D U w k) : best q D U w k = rounds q D U w (k+1) := by
  classical
  let T := bad q D U w
  let L := layer D U T (offTargets T (pays q D U w))
  change U \ L k = _
  induction k with
  | zero =>
    ext i
    change (i ∈ U \ bad q D U w) ↔ i ∈ U.filter _
    simp only [bad,mem_sdiff,mem_filter]
    tauto
  | succ k ih =>
    have base : T ⊆ L k := by
      clear ih
      induction k with
      | zero => exact Subset.rfl
      | succ k earlier => exact earlier.trans subset_union_left
    change U \ (L k ∪ U.filter (fun i => ¬offTargets T (pays q D U w) i (outN D U i \ L k))) = _
    rw [rounds,←ih]
    have split (i : ℕ) : outN D (U \ L k) i = outN D U i \ L k := by
      ext j
      simp only [mem_outN,mem_sdiff]
      tauto
    ext i
    simp only [mem_sdiff,mem_union,mem_filter,offTargets,split]
    by_cases it : i ∈ T
    · simp [it,base it]
    · simp [it]
      tauto

/-- For unit prices the comparison with all outside rows is a single
integer lower bound involving the minimum native internal degree. -/
theorem unit_test {q D U S i e} (hq : 1 ≤ q) (em : e ∈ U)
    (least : ∀ j ∈ U, (outN D U e).card ≤ (outN D U j).card) :
    pays q D U (fun _=>1) i (outN D S i) ↔
    U.card ≤ q*(outN D S i).card ∧
    U.card ≤ 1+(q-1)*(outN D S i).card+(outN D U e).card := by
  let a := (outN D S i).card
  let b := (outN D U e).card
  let m := U.card
  have qp : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have factor : ((q-1:ℕ):ℚ)=(q:ℚ)-1 := by rw [Nat.cast_sub hq]; simp
  have oneScore (v) : row q D U (fun _=>1) v = 1+(q:ℚ)*(outN D U v).card := by
    simp [row,outW_eq_mass,mass]
  have equivalence (d : ℕ) : (m:ℚ) ≤ ((q:ℚ)-1)*(1+(q:ℚ)*a-m)+(1+(q:ℚ)*d) ↔
      m ≤ 1+(q-1)*a+d := by
    rw [←Nat.cast_le (α:=ℚ),Nat.cast_add,Nat.cast_add,Nat.cast_mul,factor,Nat.cast_one]
    constructor
    · intro h
      apply (le_of_mul_le_mul_left _ qp)
      linarith only [h]
    · intro h
      have := mul_le_mul_of_nonneg_left h qp.le
      linarith only [this]
  unfold pays
  simp only [oneScore,mass,sum_const,nsmul_eq_mul,mul_one]
  change ((m:ℚ)<1+(q:ℚ)*a ∧ _) ↔ m ≤ q*a ∧ m ≤ 1+(q-1)*a+b
  have first : (m:ℚ)<1+(q:ℚ)*a ↔ m ≤ q*a := by
    rw [←Nat.cast_mul,←Nat.cast_one (R:=ℚ),←Nat.cast_add,Nat.cast_lt]
    omega
  rw [first]
  constructor
  · rintro ⟨left,all⟩
    exact ⟨left,(equivalence b).mp (all e em)⟩
  · rintro ⟨left,right⟩
    exact ⟨left,fun j ju => (equivalence _).mpr (right.trans (Nat.add_le_add_left (least j ju) _))⟩

private theorem native_mono {q D E V} (sub : ∀ i j, E i j = true → D i j = true)
    (paid : Closure.ForwardMerge.MergePays q E V) : Closure.ForwardMerge.MergePays q D V := by
  obtain ⟨U,us,room,live,w,pos,strict,bill⟩ := paid
  let C := Closure.ForwardMerge.rounds q E V w U
  have inside (k) : C k ⊆ U := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (filter_subset _ _).trans ih
  apply Closure.ForwardMerge.pays_of_chain w pos
    (fun i iv => (strict i iv).trans_le (arcs_mono q sub (fun j jv => (pos j jv).le) i))
    C us room live _ bill
  intro k _
  exact ⟨filter_subset _ _,fun i im => (mem_filter.mp im).2.trans
    (arcs_mono q sub (fun j jm => (pos j (us (inside k jm))).le) i)⟩

/-- For the forward exit every paid thinning also pays with all native arcs. -/
theorem native_iff {q D V} : Closure.ForwardMerge.NativeMergePays q D V ↔
    Closure.ForwardMerge.MergePays q D V ∨ Closure.ForwardMerge.MergePays q (fun i j => D j i) V := by
  constructor
  · rintro ⟨E,sub,forward|backward⟩
    · exact Or.inl (native_mono sub forward)
    · exact Or.inr (native_mono (fun i j => sub j i) backward)
  · exact fun h => ⟨D,fun _ _ ed=>ed,h⟩
#print axioms native_iff

/-- Universal inequality available at a terminal which rules out a ranked
merge. Both the weights and the omitted vertices may be chosen later. -/
structure Survival (q : ℕ) (D : CH.Digraph) (V : Finset ℕ) : Prop where
  bound : 1 ≤ q → ∀ U ⊆ V, U.card+1<V.card → ∀ w : ℕ→ℚ, (∀i ∈ U,0<w i) →
    q*mass (rounds q D U w (q-1)) w ≤ mass U w

@[aesop safe forward (immediate := [blocked]) (rule_sets := [CHGraphFamilies])]
theorem survival_of_blocked {q D V} (blocked : ¬Closure.RankedMerge.PairPays q D V) : Survival q D V := by
  refine ⟨fun hq U us room w pos => le_of_not_gt ?_⟩
  intro high
  apply blocked
  apply (pair_iff hq).mpr
  refine ⟨U,us,room,w,pos,?_⟩
  by_cases two : 2 ≤ q
  · rwa [best_eq_rounds,show q-2+1=q-1 by omega]
  · have one : q=1 := by omega
    subst q
    simp only [Nat.sub_self,rounds,Nat.cast_one,one_mul] at high
    exact (lt_irrefl _ high).elim

/-- On the literal terminal disjunction, both merge alternatives can be
stated entirely on the original arc set and its reverse. -/
theorem terminal_iff {P : Prop} {q D V} (two : 2 ≤ q) :
    (P ∨ Closure.ForwardMerge.NativeMergePays q D V ∨ Closure.RankedMerge.PairPays q D V) ↔
    P ∨ (Closure.ForwardMerge.MergePays q D V ∨ Closure.ForwardMerge.MergePays q (fun i j=>D j i) V) ∨
    ∃ U ⊆ V, U.card+1<V.card ∧ ∃ w : ℕ→ℚ, (∀i ∈ U,0<w i) ∧
      mass U w < q*mass (rounds q D U w (q-1)) w := by
  simp only [native_iff,pair_iff (by omega : 1 ≤ q),best_eq_rounds,show q-2+1=q-1 by omega]

private theorem rounds_sub (q D U w j) : rounds q D U w j ⊆ U := by
  classical
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => exact (filter_subset _ _).trans ih

private theorem monotone {q D U w i S T} (hq : 1 ≤ q) (nn : ∀ j ∈ U, 0 ≤ w j) (ts : T ⊆ U) (sub : S ⊆ T)
    (ok : pays q D U w i (outN D S i)) : pays q D U w i (outN D T i) := by
  exact pay_more hq nn (outN_subset.trans ts)
    (fun _ jm => mem_outN.mpr ⟨sub (outN_subset jm),(mem_outN.mp jm).2⟩) ok

private theorem removed {q D U w} (hq : 1 ≤ q) (nn : ∀ j ∈ U, 0 ≤ w j) (j) {i}
    (iu : i ∈ U) (off : i ∉ rounds q D U w j) : ¬pays q D U w i (outN D (rounds q D U w j) i) := by
  classical
  induction j with
  | zero => exact (off iu).elim
  | succ j ih =>
    intro pay
    have before := monotone hq nn (rounds_sub q D U w j) (filter_subset _ _) pay
    by_cases old : i ∈ rounds q D U w j
    · exact off (mem_filter.mpr ⟨old,before⟩)
    · exact ih old before

/-- At every intermediate cardinality one retained set makes *every* omitted
row fail. The same set and the same prices occur in every row test. -/
theorem cut_at_size {q D U w m} (hq : 1 ≤ q) (nn : ∀ j ∈ U, 0 ≤ w j) (hi : m ≤ U.card)
    (k) (lo : (rounds q D U w k).card ≤ m) :
    ∃ S ⊆ U, S.card=m ∧ ∀ i ∈ U\S, ¬pays q D U w i (outN D S i) := by
  classical
  induction k with
  | zero =>
    have eq : U.card=m := le_antisymm lo hi
    exact ⟨U,Subset.rfl,eq,by simp⟩
  | succ k ih =>
    let R := rounds q D U w k
    let N := rounds q D U w (k+1)
    have nr : N ⊆ R := filter_subset _ _
    have ru : R ⊆ U := rounds_sub ..
    by_cases smaller : R.card ≤ m
    · exact ih smaller
    obtain ⟨S,ns,sr,size⟩ := exists_subsuperset_card_eq nr lo (le_of_not_ge smaller)
    refine ⟨S,sr.trans ru,size,?_⟩
    intro i im pay
    have earlier := monotone hq nn ru sr pay
    have iu := (mem_sdiff.mp im).1
    by_cases old : i ∈ R
    · exact (mem_sdiff.mp im).2 (ns (mem_filter.mpr ⟨old,earlier⟩))
    · exact removed hq nn k iu old earlier

/-- The uniform specialization gives a simultaneous sparse cut at *each*
size from floor(|U|/q) to |U|. -/
theorem unit_cut {q D V} (law : Survival q D V) (hq : 2 ≤ q)
    {U m e} (us : U ⊆ V) (room : U.card + 1 < V.card) (em : e ∈ U)
    (least : ∀ j ∈ U, (outN D U e).card ≤ (outN D U j).card)
    (lo : U.card / q ≤ m) (hi : m ≤ U.card) :
    ∃ S ⊆ U, S.card=m ∧ ∀i ∈ U\S,
      q*(outN D S i).card<U.card ∨ 1+(q-1)*(outN D S i).card+(outN D U e).card<U.card := by
  have hpos : 0<q := by omega
  have cap := law.bound (by omega) U us room (fun _=>1) (by simp)
  simp only [mass,sum_const,nsmul_eq_mul,mul_one] at cap
  have full : q*(rounds q D U (fun _=>1) (q-1)).card ≤ U.card := by exact_mod_cast cap
  have small := (Nat.le_div_iff_mul_le hpos).mpr (by simpa only [Nat.mul_comm] using full :
    (rounds q D U (fun _=>1) (q-1)).card*q ≤ U.card)
  obtain ⟨S,su,size,all⟩ := cut_at_size (D:=D) (by omega : 1 ≤ q) (w:=fun _=>1) (by simp) hi (q-1) (small.trans lo)
  refine ⟨S,su,size,fun i im => ?_⟩
  have no := (unit_test (S:=S) (i:=i) (by omega : 1 ≤ q) em least).not.mp (all i im)
  omega

#print axioms cut_at_size
#print axioms unit_cut

/-- A witness consists of one retained carrier and one size at which every
cut has an outside row paying the integer threshold across the cut. -/
def Expands (q : ℕ) (D : CH.Digraph) (V : Finset ℕ) : Prop :=
  ∃ U ⊆ V, U.card+1<V.card ∧ ∃ e ∈ U, (∀ j ∈ U, (outN D U e).card ≤ (outN D U j).card) ∧
    ∃ m, U.card/q ≤ m ∧ m ≤ U.card ∧ ∀ S ⊆ U, S.card=m →
      ∃ i ∈ U\S, U.card ≤ q*(outN D S i).card ∧ U.card ≤ 1+(q-1)*(outN D S i).card+(outN D U e).card

theorem pair_of_expands {q D V} (hq : 2 ≤ q) (expands : Expands q D V) : Closure.RankedMerge.PairPays q D V := by
  by_contra no
  obtain ⟨U,us,room,e,em,least,m,lo,hi,cross⟩ := expands
  obtain ⟨S,su,size,fail⟩ := unit_cut (survival_of_blocked no) hq us room em least lo hi
  obtain ⟨i,im,left,right⟩ := cross S su size
  exact (fail i im).elim left.not_gt right.not_gt

#print axioms pair_of_expands

/-- The two merge exits on the same orientation share a ranked certificate.
A small deposit at one surviving head also handles exact forward payment. -/
theorem pair_of_forward {q D V} (hq : 2 ≤ q) (paid : Closure.ForwardMerge.MergePays q D V) :
    Closure.RankedMerge.PairPays q D V := by
  classical
  obtain ⟨U,us,room,live,w,pos,strict,bill⟩ := paid
  let C := Closure.ForwardMerge.rounds q D V w U
  let H := C (q-1)
  let W := V \ U
  have cs (k) : C k ⊆ U := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (filter_subset _ _).trans ih
  have hs : H ⊆ U := cs _
  have mw : mass W w + mass U w = mass V w := sum_sdiff us
  have cards := card_sdiff_add_card_eq_card us
  have wl : W.Nonempty := card_pos.mp (by dsimp [W]; omega)
  have wp : 0 < mass W w := sum_pos (fun i im => pos i (mem_sdiff.mp im).1) wl
  have up : 0 < mass U w := sum_pos (fun i im => pos i (us im)) live
  change mass U w ≤ (q:ℚ)*mass H w at bill
  have hl : H.Nonempty := by
    by_contra! empty
    rw [empty] at bill
    have zero : mass (∅ : Finset ℕ) w = 0 := by simp [mass]
    rw [zero,mul_zero] at bill
    exact up.not_ge bill
  obtain ⟨h,hh⟩ := hl
  obtain ⟨e,em,least⟩ := U.exists_min_image (fun i => row q D V w i) live
  let gap := row q D V w e - mass V w
  have gp : 0<gap := sub_pos.mpr (strict e (us em))
  have g (j) (ju : j ∈ U) : mass V w + gap ≤ row q D V w j := by
    dsimp [gap]
    linarith only [least j ju]
  have qp : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have big : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  let δ := min (mass W w) (gap/(q:ℚ))/2
  have dp : 0 < δ := half_pos (lt_min wp (div_pos gp qp))
  have cut : δ < mass W w := (half_lt_self (lt_min wp (div_pos gp qp))).trans_le (min_le_left ..)
  have small : (q:ℚ)*δ ≤ gap := by
    have le : δ ≤ gap/(q:ℚ) := (half_lt_self (lt_min wp (div_pos gp qp))).le.trans (min_le_right ..)
    linarith only [(le_div_iff₀ qp).mp le]
  let z := addWeightAt w h δ
  have wz (j) : w j ≤ z j := by
    by_cases same : j=h <;> simp [z,addWeightAt,same,dp.le]
  have zp (j) (ju : j ∈ U) : 0<z j := (pos j (us ju)).trans_le (wz j)
  have mu : mass U z = mass U w+δ := mass_addWeightAt (hs hh) w δ
  have mh : mass H z = mass H w+δ := mass_addWeightAt hh w δ
  have larger (S : Finset ℕ) (i) : row q D S w i ≤ row q D S z i := by
    simp only [row,outW_eq_mass]
    exact add_le_add (wz i) (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => wz j)) qp.le)
  have floorU (j) (ju : j ∈ U) : mass V w + gap - (q:ℚ)*mass W w ≤ row q D U z j := by
    have loss : outW D W w j ≤ mass W w := by
      rw [outW_eq_mass]
      exact mass_mono outN_subset (fun i iw => (pos i (mem_sdiff.mp iw).1).le)
    have full := g j ju
    rw [row,outW_split us,mul_add] at full
    apply le_trans _ (larger U j)
    unfold row
    linarith only [full,mul_le_mul_of_nonneg_left loss qp.le]
  have step {S i} (strength : mass V w ≤ row q D S z i) : pays q D U z i (outN D S i) := by
    have original : mass U z < row q D S z i := by linarith only [mw,mu,cut,strength]
    have nn : (0:ℚ) ≤ (q:ℚ)-1 := by linarith only [big]
    have scale := mul_le_mul_of_nonneg_left strength nn
    unfold pays
    rw [←outW_eq_mass]
    change mass U z < row q D S z i ∧ _
    refine ⟨original,fun j ju => ?_⟩
    change mass U z ≤ ((q:ℚ)-1)*(row q D S z i - mass U z)+row q D U z j
    rw [mu]
    linarith only [scale,floorU j ju,small,congrArg (fun a : ℚ => (q:ℚ)*a) mw,mw]
  have fits (k) : C k ⊆ rounds q D U z k := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      intro i im
      obtain ⟨ik,original⟩ := mem_filter.mp im
      apply mem_filter.mpr
      refine ⟨ih ik,step (original.trans ((larger (C k) i).trans ?_))⟩
      simp only [row,outW_eq_mass]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ qp.le
      apply mass_mono (fun j jm => mem_outN.mpr ⟨ih (outN_subset jm),(mem_outN.mp jm).2⟩)
      intro j jm
      exact (zp j ((rounds_sub q D U z k) (outN_subset jm))).le
  apply (pair_iff (by omega : 1 ≤ q)).mpr
  refine ⟨U,us,room,z,zp,?_⟩
  rw [best_eq_rounds,show q-2+1=q-1 by omega]
  have massLe : mass H z ≤ mass (rounds q D U z (q-1)) z :=
    mass_mono (fits _) (fun j jm => (zp j (rounds_sub q D U z _ jm)).le)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left massLe qp.le)
  rw [mu,mh]
  nlinarith only [bill,mul_pos (sub_pos.mpr big) dp]

#print axioms pair_of_forward

/-- Every paid native merge produces a ranked certificate in one orientation,
even before applying a smaller-order hypothesis. -/
theorem native_to_ranked {q D V} (two : 2 ≤ q) (paid : Closure.ForwardMerge.NativeMergePays q D V) :
    Closure.RankedMerge.PairPays q D V ∨ Closure.RankedMerge.PairPays q (fun i j=>D j i) V := by
  exact (native_iff.mp paid).imp (pair_of_forward two) (pair_of_forward two)

/-- The converse use of a *reverse* ranked certificate closes by the already
available smaller-order theorem on the reverse source. -/
theorem terminal_orientations {P : Prop} {q D V} (two : 2 ≤ q) (free : QFree D V q)
    (small : SmallerSmallRow q V.card) :
    (P ∨ Closure.ForwardMerge.NativeMergePays q D V ∨ Closure.RankedMerge.PairPays q D V) ↔
    P ∨ Closure.RankedMerge.PairPays q D V ∨ Closure.RankedMerge.PairPays q (fun i j=>D j i) V := by
  constructor
  · rintro (pivot|forward|ranked)
    · exact Or.inl pivot
    · exact Or.inr (native_to_ranked two forward)
    · exact Or.inr (Or.inl ranked)
  · rintro (pivot|ranked|reverse)
    · exact Or.inl pivot
    · exact Or.inr (Or.inr ranked)
    · exact (Closure.RankedMerge.no_pair two free.reverse small reverse).elim

#print axioms native_to_ranked
#print axioms terminal_orientations

#print axioms survival_of_blocked
#print axioms terminal_iff

#print axioms best_eq_rounds
#print axioms unit_test
#print axioms maximal
#print axioms attained
#print axioms pair_iff
end LeanCH.BR.RankedThinning
