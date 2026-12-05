import checkpoints.laws_external_20261130.results.ext_slack_one_carrier
import checkpoints.laws_external_20261130.results.ext_lawS_b3_wide_flat

namespace LeanCH.BR.ExtSeparatedSlackOne
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar

private noncomputable def safe (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ)
    (i : ℕ) := (L i).filter (fun v => decide (outN D V v ⊆ L i ∪ L (i+1)))

private theorem mem_safe {D V L i v} : v ∈ safe D V L i ↔
    v ∈ L i ∧ outN D V v ⊆ L i ∪ L (i+1) := by simp [safe]

private structure Core (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (r i : ℕ) : Prop where
  large : r ≤ (safe D V L i).card+1
  rows : ∀ v ∈ safe D V L i, outN D V v ⊆ safe D V L i ∪ L (i+1)
  back : ∀ v ∈ L i, v ∉ safe D V L i → ∃ j, 1 ≤ j ∧ j < i ∧
    ∃ y ∈ safe D V L j, D v y = true

private theorem flat_core {D V L r i} (width : (L i).card = r)
    (cl : ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1)) : Core D V L r i := by
  have eq : safe D V L i = L i := Subset.antisymm (filter_subset _ _)
    (fun v vm => mem_safe.mpr ⟨vm,cl v vm⟩)
  constructor
  · rw [eq,width]; omega
  · rwa [eq]
  · intro v vm no; exact (no (eq.symm ▸ vm)).elim

private theorem far_return {D V L q r w i j b y s} (free : QFree D V q)
    (sub : ∀ n, L n ⊆ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (slack : r + 1 ≤ q) (w2 : 2 ≤ w) (half : i ≤ (r + 2) / 2)
    (width : ∀ n, 1 ≤ n → n < i → (L n).card = if n = w then r + 1 else r)
    (core : ∀ n, 1 ≤ n → n < i → Core D V L r n)
    (N : (L i).card ≤ r) (bm : b ∈ L i) (j1 : 1 ≤ j) (ji : j + 2 ≤ i)
    (ym : y ∈ safe D V L j) (walk : Walk D V b y s) (sp : 0 < s) (s2 : s ≤ 2) : False := by
  classical
  let Y := safe D V L
  have YL (n : ℕ) : Y n ⊆ L n := filter_subset _ _
  have small (n : ℕ) (n1 : 1 ≤ n) (ni : n < i) : (Y n).card ≤ r+1 := by
    have le := card_le_card (YL n)
    rw [width n n1 ni] at le
    split at le <;> omega
  have ranks (n : ℕ) : ∃ h : ℕ → ℕ, 1 ≤ n → n < i →
      ∀ v ∈ Y n, ∀ x ∈ Y n, D v x = true → h v < h x := by
    by_cases ok : 1 ≤ n ∧ n < i
    · obtain ⟨h,up⟩ := ExtTightDipAndWindow.exists_rank _ (free.mono_set ((YL n).trans (sub n)))
        ((small n ok.1 ok.2).trans slack)
      exact ⟨h,fun _ _ => up⟩
    · exact ⟨id,fun n1 ni => (ok ⟨n1,ni⟩).elim⟩
  choose h up using ranks
  have se (m : ℕ) : 0 ≤ suffixExcess L r m i ∧ suffixExcess L r m i ≤ 1 := by
    unfold suffixExcess
    have eq : (∑ n ∈ Icc (m+1) (i-1), (((L n).card : ℤ)-r)) =
        ∑ n ∈ Icc (m+1) (i-1), (if n = w then 1 else 0 : ℤ) := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨nl,nh⟩ := mem_Icc.mp hn
      rw [width n (by omega) (by omega)]
      split <;> simp_all
    rw [eq]
    simp only [sum_ite_eq']
    split <;> omega
  have far : ¬ Near D V y (r+1-s) b := by
    rintro ⟨n,nt,yb⟩
    exact free b _ (by omega) (by omega) (walk.append yb)
  let C := r-i+(j-1)
  apply far_contra_arbitrary (r := r) (C := C) h ji
    (fun n jn ni => up n (by omega) (by omega)) (fun n _ _ => YL n)
    (fun n jn ni => (core n (by omega) (by omega)).rows)
    (fun n _ _ v vm => deg v (sub n (YL n vm))) ?_ N bm far ym ?_ ?_
  · intro m jm mi
    have low := (core m (by omega) (by omega)).large
    change r ≤ (Y m).card+1 at low
    have := (se m).1
    omega
  · have := (se j).2
    dsimp [C]
    omega
  · have cap := small j j1 (by omega)
    by_cases first : j=1
    · have flat := width j j1 (by omega)
      rw [ite_eq_right (by omega)] at flat
      have cap' := (card_le_card (YL j)).trans flat.le
      have low : 4 ≤ C := by dsimp [C]; omega
      calc
        2 * (Y j).card ≤ C*5 := by dsimp [C]; omega
        _ ≤ C*(C+1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : 5 ≤ C := by dsimp [C]; omega
    calc
      2 * (Y j).card ≤ C*6 := by dsimp [C]; omega
      _ ≤ C*(C+1) := Nat.mul_le_mul_left _ (by omega)

private theorem propagate {D V L q r w i} (free : QFree D V q) (sub : ∀ n, L n ⊆ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (r10 : 10 ≤ r) (slack : r + 1 ≤ q) (w2 : 2 ≤ w)
    (i2 : 2 ≤ i) (half : i ≤ (r + 2) / 2)
    (width : ∀ n, 1 ≤ n → n < i → (L n).card = if n = w then r + 1 else r)
    (core : ∀ n, 1 ≤ n → n < i → Core D V L r n) (full : (L i).card = r)
    (step : ∀ b ∈ L i, ∀ x ∈ outN D V b, ∃ j, 1 ≤ j ∧ j ≤ i + 1 ∧ x ∈ L j) :
    Core D V L r i := by
  classical
  let Y := safe D V L (i-1)
  have YL : Y ⊆ L (i-1) := filter_subset _ _
  have YV := YL.trans (sub (i-1))
  have size : Y.card ≤ r+1 := by
    have c := card_le_card YL
    rw [width (i-1) (by omega) (by omega)] at c
    split at c <;> omega
  obtain ⟨h,order⟩ := ExtTightDipAndWindow.exists_rank Y (free.mono_set YV) (size.trans slack)
  have rows : ∀ y ∈ Y, outN D V y ⊆ Y ∪ L i := by
    simpa only [show i-1+1 = i by omega] using (core (i-1) (by omega) (by omega)).rows
  have shallow {b} (bm : b ∈ L i) (bad : b ∉ safe D V L i) :
      ∃ y ∈ Y, D b y = true := by
    have escaped : ¬outN D V b ⊆ L i ∪ L (i+1) := fun cl => bad (mem_safe.mpr ⟨bm,cl⟩)
    obtain ⟨x,xo,old⟩ := not_subset.mp escaped
    obtain ⟨j,j1,mx,xj⟩ := step b bm x xo
    have ji : j < i := by
      by_contra! le
      rcases (show j = i ∨ j = i+1 by omega) with rfl | rfl
      · exact old (mem_union_left _ xj)
      · exact old (mem_union_right _ xj)
    have edge := (mem_outN.mp xo).2
    have bx : Walk D V b x 1 := .step (mem_outN.mp xo).1 edge (.refl _)
    by_cases xs : x ∈ safe D V L j
    · have eq : j = i-1 := by
        by_contra ne
        exact far_return free sub deg r10 slack w2 half width core full.le bm j1 (by omega)
          xs bx (by decide) (by decide)
      exact ⟨x,by change x ∈ safe D V L (i-1); rwa [← eq],edge⟩
    obtain ⟨j',j1',jj,y,ys,xy⟩ := (core j j1 ji).back x xj xs
    exact (far_return free sub deg r10 slack w2 half width core full.le bm j1' (by omega)
      ys (bx.snoc (sub _ (mem_safe.mp ys).1) xy) (by decide) (by decide)).elim
  by_cases all : ∀ b ∈ L i, b ∈ safe D V L i
  · exact flat_core full (fun b bm => (mem_safe.mp (all b bm)).2)
  push Not at all
  obtain ⟨b,bm,bad⟩ := all
  obtain ⟨y,ym,byEdge⟩ := shallow bm bad
  have yd : ∀ v ∈ Y, r ≤ (outN D V v).card := fun v vm => deg v (YV vm)
  obtain ⟨_,_,_,fan⟩ := ExtSlackOneCarrier.carrier_row free YV (sub i) order rows yd
    (by omega) slack size full bm ym byEdge
  have others (z : ℕ) (zm : z ∈ L i) (ne : z ≠ b) : z ∈ safe D V L i := by
    by_contra nz
    obtain ⟨v,vm,zv⟩ := shallow zm nz
    exact ne (ExtSlackOneCarrier.unique_return free YV (sub i) order rows yd
      (by omega) slack size full zm bm vm ym zv byEdge).1
  have inc : (L i).erase b ⊆ safe D V L i := by
    intro z zm
    exact others z (mem_erase.mp zm).2 (mem_erase.mp zm).1
  constructor
  · have le := card_le_card inc
    rw [card_erase_of_mem bm,full] at le
    omega
  · intro z zs x xo
    rcases mem_union.mp ((mem_safe.mp zs).2 xo) with xm | xn
    · refine mem_union_left _ (others x xm ?_)
      rintro rfl
      have ne : z ≠ x := fun eq => bad (eq ▸ zs)
      exact free x 3 (by decide) (by omega)
        (.step (YV ym) byEdge (.step (sub i (mem_safe.mp zs).1)
          (fan z (mem_safe.mp zs).1 ne) (.step (sub i xm) (mem_outN.mp xo).2 (.refl _))))
    · exact mem_union_right _ xn
  · intro z zm nz
    obtain ⟨t,tm,zt⟩ := shallow zm nz
    exact ⟨i-1,by omega,by omega,t,tm,zt⟩

/-- A single unit-wide layer separated from the next tested width by any
nonempty flat run cannot be followed by a dip within the half-depth range. -/
theorem separated_slack_floor {D : CH.Digraph} {V : Finset ℕ} {u q r w k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (slack : r + 1 ≤ q) (w2 : 2 ≤ w) (wk : w < k)
    (half : k ≤ (r + 2) / 2)
    (width : ∀ n, 1 ≤ n → n ≤ k → (bfs D V u n).card = if n = w then r + 1 else r) :
    r ≤ (bfs D V u (k+1)).card := by
  classical
  let L := bfs D V u
  have sub : ∀ n, L n ⊆ V := bfs_sub hu
  have sizes (n : ℕ) (n1 : 1 ≤ n) (nk : n ≤ k) : (L n).card = if n=w then r+1 else r :=
    width n n1 nk
  have narrow : (L (w+1)).card = r := by
    rw [sizes (w+1) (by omega) (by omega),ite_eq_right (by omega)]
  have H : ExtLawSB3.WideH D V L q r (w+1) u := by
    refine ⟨free,sub,by omega,slack,by omega,by omega,fun n _ => bfs_depth n,?_,?_,narrow.le,
      fun i _ _ v vi => deg v (sub i vi),fun i i1 ik => bfs_step free hu i i1 (by omega),?_,?_,
      bfs_disj _ _ (by omega)⟩
    · intro i i1 iw
      rw [sizes i i1 (by omega),ite_eq_right (by omega)]
    · simp only [Nat.add_sub_cancel]
      rw [sizes w (by omega) (by omega),ite_eq_left rfl]
    · intro z zm
      have hz : z ∈ L (w-1+1) := by
        simpa only [show w-1+1=w by omega,Nat.add_sub_cancel] using zm
      simpa only [show w+1-2=w-1 by omega] using
        (ExtFlatTopTail.bfs_parent hu (show 1 ≤ w-1 by omega) hz)
    · intro z zm
      simpa only [Nat.add_sub_cancel] using (ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ w) zm)
  have early (i : ℕ) (i1 : 1 ≤ i) (iw : i < w) :
      ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := H.keep i i1 (by omega)
  have wideCore : Core D V L r w := by
    have few := H.tails_le_two (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at few
    have count := card_filter_add_card_filter_not (s := L w)
      (fun v => outN D V v ⊆ L w ∪ L (w+1))
    have sizeW : (L w).card=r+1 := by rw [sizes w (by omega) (by omega),ite_eq_left rfl]
    have eq : safe D V L w = (L w).filter (fun v => outN D V v ⊆ L w ∪ L (w+1)) := by
      ext v; simp [mem_safe]
    constructor
    · rw [eq]
      omega
    · intro v vs z zo
      obtain ⟨vm,cl⟩ := mem_safe.mp vs
      rcases mem_union.mp (cl zo) with zw | zn
      · apply mem_union_left
        refine mem_safe.mpr ⟨zw,?_⟩
        by_contra nz
        exact H.noIntoTailW (by simpa using zw) (by simpa using nz)
          (by simpa using vm) (mem_outN.mp zo).2
      · exact mem_union_right _ zn
    · intro b bm nb
      have bad : ¬outN D V b ⊆ L w ∪ L (w+1) := fun cl => nb (mem_safe.mpr ⟨bm,cl⟩)
      obtain ⟨y,yo,j,j1,jw,yj⟩ := H.tail_head (by simpa using bm) (by simpa using bad)
      exact ⟨j,j1,by omega,y,mem_safe.mpr ⟨yj,early j j1 (by omega) y yj⟩,(mem_outN.mp yo).2⟩
  have all (i : ℕ) : 1 ≤ i → i ≤ k → Core D V L r i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro i1 ik
      by_cases low : i < w
      · exact flat_core (by rw [sizes i i1 ik,ite_eq_right (by omega)]) (early i i1 low)
      by_cases same : i=w
      · exact same ▸ wideCore
      apply propagate free sub deg r10 slack w2 (by omega) (by omega)
        (fun n n1 ni => sizes n n1 (by omega)) (fun n n1 ni => ih n ni n1 (by omega))
        (by rw [sizes i i1 ik,ite_eq_right same])
      intro b bm x xo
      obtain ⟨j,jm,xj⟩ := bfs_step free hu i i1 (by omega) b bm x xo
      refine ⟨j,?_,jm,xj⟩
      by_contra! lowj
      obtain rfl : j=0 := by omega
      rw [bfs_zero,mem_singleton] at xj
      subst x
      exact free u _ (by omega) (by omega) ((bfs_depth _ _ bm).snoc hu (mem_outN.mp xo).2)
  have C := all k (by omega) le_rfl
  let Y := safe D V L k
  have sizeK : (L k).card=r := by rw [sizes k (by omega) le_rfl,ite_eq_right (by omega)]
  have cap : Y.card ≤ r := (card_le_card (show Y ⊆ L k from filter_subset _ _)).trans sizeK.le
  have ne : Y.Nonempty := card_pos.mp (by have large := C.large; change r ≤ Y.card+1 at large; omega)
  have yv : Y ⊆ V := (show Y ⊆ L k from filter_subset _ _).trans (sub k)
  obtain ⟨s,sm,sink⟩ := BRq3.exists_sink (free.mono_set yv) ne (cap.trans (by omega))
  exact (deg s (yv sm)).trans (card_le_card (fun z zo =>
    (mem_union.mp (C.rows s sm zo)).resolve_left (fun zy => sink z zy (mem_outN.mp zo).2)))

#print axioms separated_slack_floor
end LeanCH.BR.ExtSeparatedSlackOne
