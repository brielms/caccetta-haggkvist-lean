import checkpoints.laws_external_20261130.results.ext_l1_packet_chain

namespace LeanCH.BR.ExtL1PaidPlateau
open Finset BRq2 BRq3 ExtL1Geometry ExtL1SpillBank

/-- In a full chain without exits to the circuit, every row in its last
packet has heads only in that packet or its immediate successor. -/
theorem packet_rows {D : CH.Digraph} {V : Finset ℕ} {A : ℕ → Finset ℕ} {q r t : ℕ}
    (free : QFree D V q) (inside : ∀ i, i ≤ t → A i ⊆ V)
    (can : ∀ i, i ≤ t → (A i).Nonempty) (time : ∀ i, i ≤ t → (A i).card+t ≤ q)
    (cap : ∀ i, i < t → (A (i+1)).card ≤ r)
    (row : ∀ i, i ≤ t → ∀ x ∈ A i, r ≤ (outN D V x).card ∧
      ∀ y ∈ outN D V x, ∃ j, j ≤ i+1 ∧ y ∈ A j) :
    ∀ x ∈ A t, r ≤ (outN D V x).card ∧ outN D V x ⊆ A t ∪ A (t+1) := by
  let Reach (i : ℕ) := ∀ j : ℕ, j < i → ∀ w ∈ A j, ∀ x ∈ A i,
    ∃ n, n+j+1 ≤ (A j).card+i ∧ Walk D V w x n
  have clean (i : ℕ) (it : i ≤ t) (old : Reach i) (x : ℕ) (xm : x∈A i) :
      r ≤ (outN D V x).card ∧ outN D V x ⊆ A i ∪ A (i+1) := by
    obtain ⟨deg,place⟩ := row i it x xm
    refine ⟨deg,?_⟩
    intro y yo
    obtain ⟨j,ji,yj⟩ := place y yo
    by_cases earlier : j < i
    · obtain ⟨n,nt,path⟩ := old j earlier y yj x xm
      have budget := time j (by omega)
      exact (free y _ (by omega) (by omega) (path.snoc (inside j (by omega) yj) (mem_outN.mp yo).2)).elim
    rcases (show j=i ∨ j=i+1 by omega) with eq | eq
    · exact mem_union_left _ (eq ▸ yj)
    exact mem_union_right _ (eq ▸ yj)
  have reach : ∀ i, i ≤ t → Reach i := by
    intro i
    induction i with
    | zero => exact fun _ j ji => by omega
    | succ i ih =>
      intro it
      have ip : i < t := by omega
      have old := ih ip.le
      have fan := ExtL1ExactPackets.fan_sink free (inside i ip.le)
        (le_trans (Nat.le_add_right _ _) (time i ip.le)) (cap i ip) (clean i ip.le old)
      intro j ji w wm x xm
      by_cases eq : j=i
      · subst j
        obtain ⟨z,_,n,nt,path,all⟩ := fan w wm
        exact ⟨n+1,by omega,path.snoc (inside _ it xm) (mem_outN.mp (all ▸ xm)).2⟩
      obtain ⟨v,vm⟩ := can i ip.le
      obtain ⟨z,zm,_,_,_,all⟩ := fan v vm
      obtain ⟨n,nt,path⟩ := old j (by omega) w wm z zm
      exact ⟨n+1,by omega,path.snoc (inside _ it xm) (mem_outN.mp (all ▸ xm)).2⟩
  exact clean t le_rfl (reach t le_rfl)

private def Common (D : CH.Digraph) (V S : Finset ℕ) (x k : ℕ) : Prop :=
  ∀ a∈S, ∃ l ≤ k, Walk D V a x l

/-- Starting a full packet chain only needs a nonempty set of first-packet
seeds. Every omitted first-packet vertex is charged at most once along a
common walk, including those first reached by a later backward arc. -/
theorem paid_chain {D : CH.Digraph} {V C S K : Finset ℕ} {A : ℕ → Finset ℕ}
    {q r t m : ℕ} (free : QFree D V q)
    (inside : ∀ i, i ≤ t → A i ⊆ V) (can : ∀ i, i ≤ t → (A i).Nonempty)
    (time : ∀ i, i ≤ t → (A i).card+t ≤ q)
    (small : ∀ i, i ≤ t → (A (i+1)).card ≤ r) (last : (A (t+1)).card < r)
    (sub : K ⊆ A 0) (kne : K.Nonempty) (holes : (A 0 \ K).card ≤ m) (fit : m ≤ q)
    (seed : ∀ x∈K, ∀ a∈S, ∃ l ≤ 1, Walk D V a x l)
    (blind : ∀ x, (∀ a∈S, ∃ l ≤ t+2+m, Walk D V a x l) → ∀ y∈C, D x y≠true)
    (row : ∀ i, i ≤ t → ∀ x∈A i, r ≤ (outN D V x).card ∧
      ∀ y∈outN D V x, y∈C ∨ ∃ j, j ≤ i+1 ∧ y∈A j) : False := by
  classical
  obtain ⟨W0,kw,wx,shut,paths⟩ := close_seeds_paid free (inside 0 (by omega)) sub (holes.trans fit)
  let paid := (W0 \ K).card
  have budget : (A 0 \ W0).card+paid ≤ m := by
    have a := card_sdiff_add_card_eq_card wx
    have b := card_sdiff_add_card_eq_card kw
    have d := card_sdiff_add_card_eq_card sub
    dsimp [paid]
    omega
  have first (x : ℕ) (xm : x∈W0) : Common D V S x (1+paid) := by
    obtain ⟨v,vm,n,nt,go⟩ := paths x xm
    intro a am
    obtain ⟨l,le,incoming⟩ := seed v vm a am
    exact ⟨l+n,by change n ≤ paid at nt; omega,incoming.append go⟩
  let Seen (i : ℕ) := ∀ j, 1 ≤ j → j ≤ i → ∀ x∈A j, Common D V S x (j+1+paid)
  have emit (i : ℕ) (it : i ≤ t) (seen : Seen i) :
      ∃ z, Common D V S z (i+1+paid) ∧ outN D V z=A (i+1) ∧ r ≤ (A (i+1)).card := by
    by_cases iz : i=0
    · subst i
      obtain ⟨z,zm,dead⟩ := exists_sink (free.mono_set (wx.trans (inside 0 (by omega)))) (kne.mono kw)
        (by have a := card_le_card wx; have b := time 0 (by omega); omega)
      have safe := blind z (by
        intro a am
        obtain ⟨l,le,w⟩ := first z zm a am
        exact ⟨l,by omega,w⟩)
      obtain ⟨deg,out⟩ := row 0 (by omega) z (wx zm)
      have inc : outN D V z ⊆ A 1 := by
        intro y yo
        have edge := (mem_outN.mp yo).2
        obtain ⟨j,ji,yj⟩ := (out y yo).resolve_left (fun yc => safe y yc edge)
        rcases (show j=0 ∨ j=1 by omega) with eq | eq
        · subst j; exact (dead y (shut z zm y yj edge) edge).elim
        exact eq ▸ yj
      exact ⟨z,first z zm,eq_of_subset_of_card_le inc ((small 0 (by omega)).trans deg),deg.trans (card_le_card inc)⟩
    let J := (Icc 1 i).biUnion A
    let E := (A 0).filter (fun x => ∃ y∈J,D y x=true)
    let seeds := W0 ∪ E
    have sx : seeds ⊆ A 0 := union_subset wx (filter_subset _ _)
    have ws : W0 ⊆ seeds := subset_union_left
    have room := (card_le_card (show A 0 \ seeds ⊆ A 0 \ W0 from fun x h =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun w => (mem_sdiff.mp h).2 (ws w)⟩))
    obtain ⟨X,sX,xa,closed,pathX⟩ := close_seeds_paid free (inside 0 (by omega)) sx (by omega)
    have left (x : ℕ) (xm : x∈X) : Common D V S x (i+2+m) := by
      obtain ⟨v,vm,n,nb,go⟩ := pathX x xm
      have cap := card_le_card (show X \ seeds ⊆ A 0 \ seeds from fun x h =>
        mem_sdiff.mpr ⟨xa (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
      rcases mem_union.mp vm with old | fresh
      · intro a am
        obtain ⟨l,le,prev⟩ := first v old a am
        exact ⟨_,by omega,prev.append go⟩
      obtain ⟨_,y,yj,edge⟩ := mem_filter.mp fresh
      obtain ⟨j,jm,ym⟩ := mem_biUnion.mp yj
      obtain ⟨one,ji⟩ := mem_Icc.mp jm
      intro a am
      obtain ⟨l,le,prev⟩ := seen j one ji y ym a am
      exact ⟨_,by omega,(prev.snoc (inside 0 (by omega) (sx vm)) edge).append go⟩
    let R (j : ℕ) := if j=0 then X else A j
    have ra (j : ℕ) : R j ⊆ A j := by by_cases z : j=0 <;> simp [R,z,xa]
    have r0 : R 0=X := by simp [R]
    have rn (j : ℕ) (one : 1 ≤ j) : R j=A j := by simp [R,show j≠0 by omega]
    have ne (j : ℕ) (ji : j ≤ i) : (R j).Nonempty := by
      by_cases z : j=0
      · subst j; rw [r0]; exact ((kne.mono kw).mono ws).mono sX
      rw [rn j (by omega)]
      exact can j (by omega)
    have graph (j : ℕ) (ji : j ≤ i) (x : ℕ) (xm : x∈R j) :
        r ≤ (outN D V x).card ∧ ∀ y∈outN D V x, ∃ k, k ≤ j+1 ∧ y∈R k := by
      obtain ⟨deg,whereHead⟩ := row j (by omega) x (ra j xm)
      have safe := blind x (by
        intro a am
        by_cases zero : j=0
        · subst j
          obtain ⟨l,le,go⟩ := left x (r0 ▸ xm) a am
          exact ⟨l,by omega,go⟩
        obtain ⟨l,le,go⟩ := seen j (by omega) ji x (ra j xm) a am
        exact ⟨l,by omega,go⟩)
      refine ⟨deg,?_⟩
      intro y yo
      have edge := (mem_outN.mp yo).2
      obtain ⟨k,kj,yk⟩ := (whereHead y yo).resolve_left (fun yc => safe y yc edge)
      refine ⟨k,kj,?_⟩
      by_cases zero : k=0
      · subst k
        rw [r0]
        by_cases j0 : j=0
        · subst j; exact closed x (r0 ▸ xm) y yk edge
        have yE : y∈E := mem_filter.mpr ⟨yk,x,mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,ji⟩,ra j xm⟩,edge⟩
        exact sX (mem_union_right _ yE)
      rw [rn k (by omega)]
      exact yk
    have times (j : ℕ) (ji : j ≤ i) : (R j).card+i ≤ q := by
      have a := card_le_card (ra j)
      have b := time j (by omega)
      omega
    have localRows := packet_rows (A := R) free (fun j ji => (ra j).trans (inside j (by omega)))
      ne times (fun j ji => by rw [rn (j+1) (by omega)]; exact small j (by omega)) graph
    obtain ⟨z,zm,dead⟩ := exists_sink (free.mono_set ((ra i).trans (inside i it))) (ne i le_rfl)
      (by have := times i le_rfl; omega)
    have inc : outN D V z ⊆ A (i+1) := by
      intro y yo
      have place := (mem_union.mp ((localRows z zm).2 yo)).resolve_left (fun ym => dead y ym (mem_outN.mp yo).2)
      simpa [R] using place
    have count := (localRows z zm).1.trans (card_le_card inc)
    refine ⟨z,?_,eq_of_subset_of_card_le inc ((small i it).trans (localRows z zm).1),count⟩
    exact seen i (by omega) le_rfl z (ra i zm)
  have allSeen : ∀ i, i ≤ t → Seen i := by
    intro i
    induction i with
    | zero => intro _ j lo hi; omega
    | succ i ih =>
      intro it j lo hi x xm
      have old := ih (by omega : i ≤ t)
      by_cases prev : j ≤ i
      · exact old j lo prev x xm
      have eq : j=i+1 := by omega
      subst j
      obtain ⟨z,zr,out,_⟩ := emit i (by omega) old
      intro a am
      obtain ⟨l,le,go⟩ := zr a am
      exact ⟨l+1,by omega,go.snoc (inside (i+1) it xm) (mem_outN.mp (out.symm ▸ xm)).2⟩
  obtain ⟨_,_,_,full⟩ := emit t le_rfl (allSeen t le_rfl)
  omega

/-- On a circuit, sufficient separation supplies the common-reach hypothesis
of the paid full-chain theorem. -/
theorem paired_chain {D : CH.Digraph} {V C S : Finset ℕ} {A : ℕ → Finset ℕ}
    {q r t g m : ℕ} {F : ℕ → ℕ} (c : Circuit D V C q g F) (sc : S ⊆ C)
    (inside : ∀ i, i ≤ t → A i ⊆ V) (can : ∀ i, i ≤ t → (A i).Nonempty)
    (time : ∀ i, i ≤ t → (A i).card+t ≤ q)
    (small : ∀ i, i ≤ t → (A (i+1)).card ≤ r) (last : (A (t+1)).card < r)
    (holes : ∀ a∈S, (A 0 \ outN D (A 0) a).card ≤ m) (nonempty : 2*m < (A 0).card)
    (clock : t+2+2*m+1 ≤ q) (many : g-q+(t+2+2*m) < S.card)
    (spacing : 2*(g-q+(t+2+2*m)) ≤ g)
    (row : ∀ i, i ≤ t → ∀ x∈A i, r ≤ (outN D V x).card ∧
      ∀ y∈outN D V x, y∈C ∨ ∃ j, j ≤ i+1 ∧ y∈A j) : False := by
  classical
  let I := (range g).filter (fun i => F i∈S)
  have cover : S ⊆ I.image F := by
    intro x xs
    obtain ⟨i,ig,rfl⟩ := c.rep (sc xs)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ig,xs⟩,rfl⟩
  obtain ⟨i,ii,j,ji,ij,di,dj⟩ := gap_pair (I := I) (filter_subset _ _)
    (many.trans_le ((card_le_card cover).trans card_image_le)) spacing (by have := c.long; omega)
  have ig := mem_range.mp (mem_filter.mp ii).1
  have jg := mem_range.mp (mem_filter.mp ji).1
  let N := ((A 0) \ outN D (A 0) (F i)) ∪ ((A 0) \ outN D (A 0) (F j))
  let S0 := (A 0) \ N
  have sn : S0 ⊆ (A 0) := sdiff_subset
  have nx : N ⊆ (A 0) := union_subset sdiff_subset sdiff_subset
  have nsmall : N.card ≤ 2*m :=
    (card_union_le _ _).trans (by have a := holes _ (mem_filter.mp ii).2; have b := holes _ (mem_filter.mp ji).2; omega)
  have sx : (A 0) \ S0=N := Finset.sdiff_sdiff_eq_self nx
  have s0ne : S0.Nonempty := by
    have parts := card_sdiff_add_card_eq_card nx
    exact card_pos.mp (by omega : 0 < ((A 0) \ N).card)
  have seed (z : ℕ) (zs : z∈S0) : Walk D V (F i) z 1 ∧ Walk D V (F j) z 1 := by
    obtain ⟨zx,zn⟩ := mem_sdiff.mp zs
    have si : z∈outN D (A 0) (F i) := by
      by_contra no; exact zn (mem_union_left _ (mem_sdiff.mpr ⟨zx,no⟩))
    have sj : z∈outN D (A 0) (F j) := by
      by_contra no; exact zn (mem_union_right _ (mem_sdiff.mpr ⟨zx,no⟩))
    exact ⟨.step ((inside 0 (by omega)) zx) (mem_outN.mp si).2 (.refl _),.step ((inside 0 (by omega)) zx) (mem_outN.mp sj).2 (.refl _)⟩
  apply paid_chain (S := {F i,F j}) (m := 2*m) c.free inside can time small last sn s0ne
    (by rw [sx]; exact nsmall) (by omega) ?_ ?_ row
  · intro x xm a am
    rcases mem_insert.mp am with eq | one
    · subst a; exact ⟨1,le_rfl,(seed x xm).1⟩
    rw [mem_singleton.mp one]
    exact ⟨1,le_rfl,(seed x xm).2⟩
  intro x common
  exact pair_blind c ig jg ij di dj clock (common (F i) (by simp)) (common (F j) (by simp))

#print axioms paired_chain
#print axioms packet_rows
#print axioms paid_chain
end LeanCH.BR.ExtL1PaidPlateau
