import checkpoints.laws_external_20261130.results.ext_p1_wide_step
import checkpoints.laws_external_20261130.results.ext_tail_mass
import checkpoints.laws_external_20261130.results.ext_l1_height_three

namespace LeanCH.BR.ExtP1LocalWindow
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar ClaudeLawS6

/-- For each flat layer B and each subsequent strictly wide run ending at P,
pay the excess of the run and its length minus one, with a minimum price of one. -/
def RunsPay (L : ℕ → Finset ℕ) (q r K : ℕ) : Prop :=
  ∀ B P, 1 ≤ B → B < P → P < K → (L B).card=r →
    (∀ i, B < i → i ≤ P → r < (L i).card) →
    r+(∑ i ∈ Icc B P, ((L i).card-r))+max 1 (P-B-1) ≤ q

theorem RunsPay.mono {L : ℕ → Finset ℕ} {q r K k : ℕ} (h : RunsPay L q r K) (hk : k ≤ K) :
    RunsPay L q r k := fun B P b1 bp pk => h B P b1 bp (by omega)

/-- Height three admits the flat one-unit window price at degree at least five. -/
def RunsPay3 (L : ℕ → Finset ℕ) (q r K : ℕ) : Prop :=
  ∀ B P, 1 ≤ B → B < P → P < K → (L B).card=r →
    (∀ i, B < i → i ≤ P → r < (L i).card) →
    r+(∑ i ∈ Icc B P, ((L i).card-r))+max 1 (P-B-1) ≤ q ∨
      5 ≤ r ∧ P=B+3 ∧ r+(∑ i ∈ Icc B P, ((L i).card-r))+1 ≤ q

theorem RunsPay3.mono {L : ℕ → Finset ℕ} {q r K k : ℕ} (h : RunsPay3 L q r K) (hk : k ≤ K) :
    RunsPay3 L q r k := fun B P b1 bp pk => h B P b1 bp (by omega)

theorem RunsPay.toThree {L : ℕ → Finset ℕ} {q r K : ℕ} (h : RunsPay L q r K) :
    RunsPay3 L q r K := fun B P b1 bp pk flat run => Or.inl (h B P b1 bp pk flat run)

/-- Any closed-run supplier may be installed without repeating the BFS
induction. Its local hypotheses contain only the chosen run and GP. -/
def RunSuppliers (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r K u : ℕ) : Prop :=
  ∀ k, k ≤ K → GP D V L q r k u → ∀ B P, 1 ≤ B → B < P → P < k → (L B).card=r →
    (∀ i, B < i → i ≤ P → r < (L i).card) →
    (∀ i, B ≤ i → i ≤ P → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∀ j, j < B → x ∉ L j) →
    ∃ s ∈ Yc D V L (P-1), outN D V s ⊆ L P \ Tl D V L P

theorem RunSuppliers.mono {D V L q r K k u} (h : RunSuppliers D V L q r K u) (hk : k ≤ K) :
    RunSuppliers D V L q r k u := fun t tk => h t (tk.trans hk)

theorem apply_three_price {D V L q r k u B P} (H : GP D V L q r k u)
    (b1 : 1 ≤ B) (bp : B < P) (pk : P < k)
    (clear : ∀ i, B ≤ i → i ≤ P → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∀ j, j < B → x ∉ L j)
    (localBill : r + (∑ i ∈ Icc B P, ((L i).card - r)) + max 1 (P - B - 1) ≤ q ∨
      5 ≤ r ∧ P = B + 3 ∧ r + (∑ i ∈ Icc B P, ((L i).card - r)) + 1 ≤ q) :
    ∃ s ∈ Yc D V L (P-1), outN D V s ⊆ L P \ Tl D V L P := by
  have eq : ((∑ i ∈ Icc B P, ((L i).card-r) : ℕ):ℤ) = ∑ i ∈ Icc B P, (((L i).card:ℤ)-r) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i im
    obtain ⟨lo,hi⟩ := mem_Icc.mp im
    exact Nat.cast_sub (H.lo i (by omega) (by omega))
  rcases localBill with old | ⟨r5,height,newPrice⟩
  · by_cases one : P=B+1
    · apply H.Tl_window b1 bp (by omega) clear
      omega
    apply H.Tl_window1 b1 (by omega) (by omega) clear
    omega
  apply ExtL1HeightThree.window_three H r5 b1 height (by omega) clear
  omega

theorem RunsPay3.supplies {D V L q r K u} (h : RunsPay3 L q r K) :
    RunSuppliers D V L q r K u := by
  intro k kk G B P b1 bp pk flat wide clear
  exact apply_three_price G b1 bp pk clear (h B P b1 bp (by omega) flat wide)

/-- At the minimum slack q=r+X+1, all positive units outside this run
can be spent on its length beyond two. -/
theorem price_iff {r X a h : ℕ} (paid : a ≤ X) :
    r+a+max 1 (h-1) ≤ r+X+1 ↔ h ≤ 2+(X-a) := by omega

private theorem wide_step {D : CH.Digraph} {V : Finset ℕ} {u q r K P X C : ℕ}
    (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (p1 : 1 ≤ P) (pk : P ≤ K - 1) (wide : r < (bfs D V u P).card)
    (past : ∀ m, 1 ≤ m → m < P →
      r + (Tl D V (bfs D V u) m).card ≤ (bfs D V u m).card)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (escape : ∀ B, 1 ≤ B → B < P → ∀ j, 1 ≤ j → j < B → ∀ x ∈ Tl D V (bfs D V u) j,
      ∃ a, 1 ≤ a ∧ a + 2 ≤ B ∧ ∃ y ∈ Yc D V (bfs D V u) a, ∃ n ≤ X, Walk D V x y n)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r) (clock : P - 1 + C+2*X ≤ q)
    (slack : r + X + 1 ≤ q) (runs : RunSuppliers D V (bfs D V u) q r K u) : r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card := by
  classical
  let L := bfs D V u
  let e := fun i => (L i).card-r
  let all := Icc 1 (K-1)
  have intsum {s : Finset ℕ} (inc : s ⊆ all) :
      ((∑ i ∈ s, e i : ℕ):ℤ)=∑ i ∈ s, (((L i).card:ℤ)-r) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl (fun i im => Nat.cast_sub (H.lo i (mem_Icc.mp (inc im)).1 (mem_Icc.mp (inc im)).2))
  have cost : (∑ i ∈ all, e i) ≤ X := by
    have eq : ((∑ i ∈ all,e i : ℕ):ℤ) = suffixExcess L r 0 K := intsum (s := all) subset_rfl
    exact_mod_cast eq.le.trans mass
  have price {s : Finset ℕ} (inc : s ⊆ all) : (∑ i ∈ s,e i) ≤ X :=
    (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)).trans cost
  have p2 : 2 ≤ P := by
    by_contra! low
    rw [show P=1 by omega,root] at wide
    omega
  let flats := (Icc 1 (P-1)).filter (fun i => (L i).card=r)
  have ne : flats.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,root⟩⟩
  let B := flats.max' ne
  have props : B ∈ Icc 1 (P-1) ∧ (L B).card=r := mem_filter.mp (max'_mem flats ne)
  obtain ⟨⟨b1,bp'⟩,flat⟩ := (show (1 ≤ B ∧ B ≤ P-1) ∧ (L B).card=r from ⟨mem_Icc.mp props.1,props.2⟩)
  let run := Icc (B+1) P
  have runIn : run ⊆ all := by
    intro i im
    obtain ⟨_,hi⟩ := mem_Icc.mp im
    have := (mem_Icc.mp im).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have positive (i : ℕ) (im : i ∈ run) : 1 ≤ e i := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp im
    have base := H.lo i (by omega) (by omega)
    by_cases top : i=P
    · subst i
      change 1 ≤ (bfs D V u P).card-r; omega
    have diff : (L i).card ≠ r := by
      intro eq
      have inF : i ∈ flats := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,eq⟩
      have upper : i ≤ B := le_max' flats i inF
      omega
    change r ≤ (L i).card at base
    change 1 ≤ (L i).card-r; omega
  have runPaid : P-B ≤ ∑ i ∈ run,e i := by
    have count := sum_le_sum positive
    simpa [run] using count
  apply ExtP1WideWindow.wide_window_step_with (B := B) (X := X) (C := C) hu degree H b1 (by omega) pk flat
    (fun m m1 mB => by
      have size := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := m))
      have charge := past m m1 (by omega)
      change r+(Tl D V L m).card ≤ (L m).card at charge
      change r ≤ (L m \ Tl D V L m).card
      omega) mass (escape B b1 (by omega)) tri fit clock
  · intro j j1 near
    have jall : j ∈ all := mem_Icc.mpr ⟨j1,by omega⟩
    have jnot : j ∉ run := fun h => by have := (mem_Icc.mp h).1; omega
    have together := price (insert_subset jall runIn)
    rw [sum_insert jnot] at together
    have s1 : 1 ≤ X := by have := price runIn; omega
    have sz := card_le_card (show Yc D V L j ⊆ L j from sdiff_subset)
    change (Yc D V L j).card+(P-B)+1 ≤ q
    have total : (L j).card-r+(P-B) ≤ X := (Nat.add_le_add_left runPaid (e j)).trans together
    omega
  apply runs K le_rfl H B P b1 (by omega) (by omega) flat
  intro j imp jhi
  have pos := positive j (mem_Icc.mpr ⟨by omega,jhi⟩)
  change 1 ≤ (L j).card-r at pos
  change r < (L j).card
  omega

theorem tail_floor_of_suppliers {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (runs : RunSuppliers D V (bfs D V u) q r K u) (clock : K - 2 + C+2*X ≤ q) :
    ∀ P, 1 ≤ P → P < K → r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card := by
  classical
  let L := bfs D V u
  let Y := Yc D V L
  have time := H.kq
  intro P
  induction P using Nat.strong_induction_on with
  | h P ih =>
    intro p1 pk
    have cores (m : ℕ) (hm : 1 ≤ m) (mp : m < P) : r ≤ (Y m).card := by
      have tail := ih m mp hm (by omega)
      have count := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := m))
      change r+(Tl D V L m).card ≤ (L m).card at tail
      change r ≤ (L m \ Tl D V L m).card
      omega
    have localMass (a : ℕ) (aK : a ≤ K) : suffixExcess L r 0 a ≤ (X:ℤ) :=
      (H.suffix_le (m := 0) aK).trans mass
    by_cases wide : r < (L P).card
    · apply wide_step (X := X) (C := C) hu degree H root p1
        (by omega) wide (fun m m1 mp => ih m mp m1 (by omega)) mass ?_ tri fit (by omega) slack runs
      intro B b1 bp j j1 jb x xt
      have bound := ExtTailMass.priorTails_le (D := D) (V := V) (u := u) (r := r) (k := B) (X := X)
        (fun m m1 mb => cores m m1 (by omega)) (localMass B (by omega))
      have mem : x ∈ ExtTailEscape.priorTails D V u B := mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,by omega⟩,xt⟩
      obtain ⟨a,a1,deep,y,ys,n,nt,xy⟩ := ExtTailEscape.earlier_escape H.free hu
        (by omega : B ≤ q) (bound.trans (by omega)) mem
      exact ⟨a,a1,deep,y,ys,n,nt.trans bound,xy⟩
    have zero : Tl D V L P=∅ := by
      by_cases one : P=1
      · subst P
        apply eq_empty_iff_forall_notMem.mpr
        intro x xt
        obtain ⟨_,y,ym,_,_,raw⟩ := mem_Tl.mp xt
        obtain ⟨j,j1,jl,_⟩ := ExtTailEscape.raw_head H.free hu le_rfl (by omega) ym raw
        omega
      exact ExtTailMass.flat_top_of_source_mass (X := X) (C := C) H.free hu degree
        (by omega) (by omega) (by change (L P).card ≤ r; omega) cores (localMass P pk.le)
        (by omega) tri fit (by omega)
    change r+(Tl D V L P).card ≤ (L P).card
    rw [zero,card_empty,Nat.add_zero]
    exact H.lo P p1 (by omega)

private theorem next_floor {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (runs : RunSuppliers D V (bfs D V u) q r K u) (clock : K - 2 + C+2*X ≤ q) :
    r ≤ (bfs D V u K).card := by
  let L := bfs D V u
  let Y := Yc D V L (K-1)
  have hk := H.k2
  have r3 := H.r3
  have tf := tail_floor_of_suppliers hu degree H root mass tri fit slack runs clock (K-1) (by omega) (by omega)
  have sum := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := K-1))
  change Y.card+(Tl D V L (K-1)).card=(L (K-1)).card at sum
  change r+(Tl D V L (K-1)).card ≤ (L (K-1)).card at tf
  have small := H.width_le (j := K-1) (by omega) le_rfl
  have yl : Y ⊆ L (K-1) := sdiff_subset
  have yv := yl.trans (bfs_sub hu (K-1))
  obtain ⟨s,sy,sink⟩ := BRq3.exists_sink (H.free.mono_set yv) (card_pos.mp (by omega : 0 < Y.card))
    ((card_le_card yl).trans (by change (bfs D V u (K-1)).card ≤ q; omega))
  apply (degree s (yv sy)).trans (card_le_card ?_)
  intro z zo
  have row := Yc_closed (D := D) (L := L) (ℓ := K-1) sy zo
  rw [show K-1+1=K by omega] at row
  exact (mem_union.mp row).resolve_left (fun zy => sink z zy (mem_outN.mp zo).2)

theorem no_dip_of_suppliers {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (runs : RunSuppliers D V (bfs D V u) q r K u) (clock : K - 2 + C+2*X ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card := by
  classical
  let L := bfs D V u
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro i1 ik
    by_cases one : i=1
    · simp [one,root]
    by_contra! narrow
    have lows (j : ℕ) (j1 : 1 ≤ j) (ji : j ≤ i-1) : r ≤ (L j).card := ih j (by omega) j1 (by omega)
    have cost := (sum_le_sum_of_subset_of_nonneg (f := fun j => (bfs D V u j).card-r)
      (Icc_subset_Icc le_rfl (show i-1 ≤ K-1 by omega))
      (fun _ _ _ => Nat.zero_le _)).trans mass
    have exactMass : suffixExcess L r 0 i ≤ (X:ℤ) := by
      have convert : ((∑ j ∈ Icc 1 (i-1), ((L j).card-r):ℕ):ℤ) = suffixExcess L r 0 i := by
        rw [Nat.cast_sum]
        exact sum_congr rfl (fun j hj => Nat.cast_sub (lows j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2))
      rw [←convert]
      exact_mod_cast cost
    have H : GP D V L q r i u := by
      refine ⟨free,bfs_sub hu,r3,by omega,by omega,fun j _ => bfs_depth j,lows,?_,narrow.le,
        fun j _ _ v vm => degree v (bfs_sub hu j vm),fun j j1 ji => bfs_step free hu j j1 (by omega),bfs_disj⟩
      omega
    exact narrow.not_ge (next_floor hu degree H root exactMass tri fit slack (runs.mono ik) (by omega))

theorem tail_floor_of_three_prices {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (runs : RunsPay3 (bfs D V u) q r K) (clock : K - 2 + C+2*X ≤ q) :
    ∀ P, 1 ≤ P → P < K → r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card :=
  tail_floor_of_suppliers hu degree H root mass tri fit slack runs.supplies clock

theorem no_dip_of_three_prices {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (runs : RunsPay3 (bfs D V u) q r K) (clock : K - 2 + C+2*X ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card :=
  no_dip_of_suppliers free hu degree r3 root time mass tri fit slack runs.supplies clock

theorem tail_floor_of_runs {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (runs : RunsPay (bfs D V u) q r K) (clock : K - 2 + C+2*X ≤ q) :
    ∀ P, 1 ≤ P → P < K → r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card :=
  tail_floor_of_three_prices hu degree H root mass tri fit slack runs.toThree clock

theorem no_dip_of_runs {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (runs : RunsPay (bfs D V u) q r K) (clock : K - 2 + C+2*X ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card :=
  no_dip_of_three_prices free hu degree r3 root time mass tri fit slack runs.toThree clock

/-- The weak slack condition covers arbitrarily many separated rises, provided
no three consecutive layers preceding K are strictly wide. -/
theorem no_dip_no_three {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r) (slack : r + X + 1 ≤ q)
    (separated : ∀ j, 1 ≤ j → j + 2 < K → r < (bfs D V u j).card →
      r < (bfs D V u (j + 1)).card → (bfs D V u (j + 2)).card ≤ r)
    (clock : K - 2 + C+2*X ≤ q) : ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card := by
  apply no_dip_of_runs free hu degree r3 root time mass tri fit slack _ clock
  intro B P b1 bp pk flat run
  have short : P ≤ B+2 := by
    by_contra! tall
    have one := run (B+1) (by omega) (by omega)
    have two := run (B+2) (by omega) (by omega)
    have three := run (B+3) (by omega) (by omega)
    have no := separated (B+1) (by omega) (by omega) one two
    change (bfs D V u (B+3)).card ≤ r at no
    omega
  have amt := (sum_le_sum_of_subset_of_nonneg (f := fun i => (bfs D V u i).card-r)
    (Icc_subset_Icc b1 (show P ≤ K-1 by omega)) (fun _ _ _ => Nat.zero_le _)).trans mass
  omega

/-- With at most three positive units, every run pays the improved local price. -/
theorem no_dip_three_units {D : CH.Digraph} {V : Finset ℕ} {u q r K C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r5 : 5 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ 3)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + 3 ≤ r) (slack : r + 4 ≤ q)
    (clock : K - 2 + C+6 ≤ q) : ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card := by
  apply no_dip_of_three_prices (X := 3) free hu degree (by omega) root time mass tri fit slack _ clock
  intro B P b1 bp pk flat positive
  let e := fun i => (bfs D V u i).card-r
  have enough : P-B ≤ ∑ i ∈ Icc (B+1) P,e i := by
    have n (i : ℕ) (im : i ∈ Icc (B+1) P) : 1 ≤ e i := by
      obtain ⟨lo,hi⟩ := mem_Icc.mp im
      have z := positive i (by omega) hi
      dsimp [e]
      omega
    simpa using sum_le_sum n
  have small := (sum_le_sum_of_subset_of_nonneg (f := e) (Icc_subset_Icc b1 (show P ≤ K-1 by omega))
    (fun _ _ _ => Nat.zero_le _)).trans mass
  have height := enough.trans (sum_le_sum_of_subset_of_nonneg (f := e)
    (Icc_subset_Icc (show B ≤ B+1 by omega) (show P ≤ P from le_rfl)) (fun _ _ _ => Nat.zero_le _))
  change r+(∑ i ∈ Icc B P,e i)+max 1 (P-B-1) ≤ q ∨ 5 ≤ r ∧ P=B+3 ∧ r+(∑ i ∈ Icc B P,e i)+1 ≤ q
  by_cases short : P ≤ B+2
  · left; omega
  right; omega

#print axioms tail_floor_of_suppliers
#print axioms no_dip_of_suppliers
#print axioms no_dip_three_units
#print axioms no_dip_of_three_prices
#print axioms tail_floor_of_three_prices
#print axioms price_iff
#print axioms tail_floor_of_runs
#print axioms no_dip_of_runs
#print axioms no_dip_no_three
end LeanCH.BR.ExtP1LocalWindow
