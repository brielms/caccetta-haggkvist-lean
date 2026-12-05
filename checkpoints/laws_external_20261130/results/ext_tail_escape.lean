import checkpoints.laws_external_20261130.results.ext_p1_reach_clock
import checkpoints.laws_external_20261130.results.ext_tail_vector

namespace LeanCH.BR.ExtTailEscape
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar ClaudeLawS6

/-- A path out of an acyclic set uses at most one step per vertex of the set. -/
theorem bounded_exit {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (free : QFree D V q) :
    ∀ B G : Finset ℕ, B ⊆ V → G ⊆ V → B.card ≤ q →
    (∀ x ∈ B, ∃ y ∈ B∪G, D x y=true) →
    ∀ x ∈ B, ∃ y ∈ G, ∃ n ≤ B.card, Walk D V x y n := by
  classical
  intro B
  induction B using Finset.strongInductionOn
  rename_i B ih
  case _ =>
    intro G bv gv cap step x xb
    obtain ⟨s,sb,sink⟩ := BRq3.exists_sink (free.mono_set bv) ⟨x,xb⟩ cap
    obtain ⟨z,zbg,sz⟩ := step s sb
    have zg := (mem_union.mp zbg).resolve_left (fun zz => sink z zz sz)
    have pos : 0<B.card := card_pos.mpr ⟨x,xb⟩
    by_cases xs : x=s
    · subst x
      exact ⟨z,zg,1,pos,.step (gv zg) sz (.refl _)⟩
    have sv : insert s G ⊆ V := insert_subset (bv sb) gv
    have next : ∀ a ∈ B.erase s, ∃ b ∈ B.erase s∪insert s G, D a b=true := by
      intro a am
      obtain ⟨b,bg,ab⟩ := step a (mem_erase.mp am).2
      refine ⟨b,?_,ab⟩
      rcases mem_union.mp bg with bB | bG
      · by_cases eq : b=s
        · exact mem_union_right _ (mem_insert.mpr (Or.inl eq))
        · exact mem_union_left _ (mem_erase.mpr ⟨eq,bB⟩)
      · exact mem_union_right _ (mem_insert_of_mem bG)
    have removed := card_erase_add_one sb
    obtain ⟨b,bg,n,nt,w⟩ := ih (B.erase s) (erase_ssubset sb) (insert s G)
      ((erase_subset _ _).trans bv) sv (by omega) next x (mem_erase.mpr ⟨xs,xb⟩)
    rcases mem_insert.mp bg with eq | inside
    · subst b
      exact ⟨z,zg,n+1,by omega,w.snoc (gv zg) sz⟩
    · exact ⟨b,inside,n,by omega,w⟩

noncomputable def priorTails (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ) :=
  (Icc 1 (k-1)).biUnion (Tl D V (bfs D V u))

theorem raw_head {D : CH.Digraph} {V : Finset ℕ} {u q i x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (i1 : 1 ≤ i) (time : i + 1 ≤ q)
    (xm : x ∈ bfs D V u i) (bad : ¬outN D V x ⊆ bfs D V u i∪bfs D V u (i+1)) :
    ∃ j, 1 ≤ j ∧ j < i ∧ ∃ y ∈ bfs D V u j, D x y=true := by
  obtain ⟨y,yo,out⟩ := not_subset.mp bad
  obtain ⟨j,jle,ym⟩ := bfs_step free hu i i1 time x xm y yo
  have edge := (mem_outN.mp yo).2
  have jpos : 1 ≤ j := by
    by_contra! zero
    rw [show j=0 by omega,bfs_zero,mem_singleton] at ym
    subst y
    exact free u _ (by omega) time ((bfs_depth i _ xm).snoc hu edge)
  refine ⟨j,jpos,?_,y,ym,edge⟩
  by_contra! high
  rcases (show j=i ∨ j=i+1 by omega) with eq | eq
  · exact out (mem_union_left _ (eq ▸ ym))
  · exact out (mem_union_right _ (eq ▸ ym))

/-- Descending through any number of earlier wide shells spends at most
one step per vertex of their combined tail closures. -/
theorem earlier_escape {D : CH.Digraph} {V : Finset ℕ} {u q k x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : k ≤ q)
    (small : (priorTails D V u k).card ≤ q) (xt : x ∈ priorTails D V u k) :
    ∃ j, 1 ≤ j ∧ j+2 ≤ k ∧ ∃ y ∈ Yc D V (bfs D V u) j,
      ∃ n ≤ (priorTails D V u k).card, Walk D V x y n := by
  classical
  let L := bfs D V u
  let B := priorTails D V u k
  let G := (Icc 1 (k-2)).biUnion (Yc D V L)
  have bv : B ⊆ V := by
    intro b bt
    obtain ⟨i,_,im⟩ := mem_biUnion.mp bt
    exact bfs_sub hu i (Tl_sub im)
  have gv : G ⊆ V := by
    intro a ag
    obtain ⟨i,_,im⟩ := mem_biUnion.mp ag
    exact bfs_sub hu i (mem_sdiff.mp im).1
  have step : ∀ b ∈ B, ∃ a ∈ B∪G, D b a=true := by
    intro b bt
    obtain ⟨i,ii,bi⟩ := mem_biUnion.mp bt
    obtain ⟨i1,ik⟩ := mem_Icc.mp ii
    rcases GP.Tl_step bi with ⟨a,at',ba⟩ | ⟨bl,raw⟩
    · exact ⟨a,mem_union_left _ (mem_biUnion.mpr ⟨i,ii,at'⟩),ba⟩
    obtain ⟨j,j1,ji,a,am,ba⟩ := raw_head free hu i1 (by omega) bl raw
    by_cases at' : a ∈ Tl D V L j
    · exact ⟨a,mem_union_left _ (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,by omega⟩,at'⟩),ba⟩
    · exact ⟨a,mem_union_right _ (mem_biUnion.mpr
        ⟨j,mem_Icc.mpr ⟨j1,by omega⟩,mem_sdiff.mpr ⟨am,at'⟩⟩),ba⟩
  obtain ⟨y,yg,n,nt,w⟩ := bounded_exit free B G bv gv small step x xt
  obtain ⟨j,ji,jm⟩ := mem_biUnion.mp yg
  obtain ⟨j1,jk⟩ := mem_Icc.mp ji
  exact ⟨j,j1,by omega,y,jm,n,nt,w⟩

private theorem adjacent_reach {D : CH.Digraph} {V Y N : Finset ℕ} {q r x b : ℕ}
    (free : QFree D V q) (yv : Y ⊆ V) (nv : N ⊆ V) (ac : Y.card ≤ q) (xm : x ∈ Y)
    (bm : b ∈ N) (top : N.card ≤ r) (deg : ∀ y ∈ Y, r ≤ (outN D V y).card)
    (closed : ∀ y ∈ Y, outN D V y ⊆ Y ∪ N) : Near D V x Y.card b := by
  classical
  have step : ∀ y ∈ Y, ∃ z ∈ Y∪{b}, D y z=true := by
    intro y ym
    by_contra! no
    have inc : outN D V y ⊆ N.erase b := by
      intro z zo
      have yz := (mem_outN.mp zo).2
      have zy : z ∉ Y := fun zy => no z (mem_union_left _ zy) yz
      have zb : z ≠ b := by
        intro eq
        subst z
        exact no b (mem_union_right _ (mem_singleton_self _)) yz
      exact mem_erase.mpr ⟨zb,(mem_union.mp (closed y ym zo)).resolve_left zy⟩
    have := (deg y ym).trans (card_le_card inc)
    have := card_erase_add_one bm
    omega
  obtain ⟨z,zb,n,nt,w⟩ := bounded_exit free Y {b} yv (singleton_subset_iff.mpr (nv bm)) ac step x xm
  rw [mem_singleton] at zb
  exact ⟨n,nt,zb ▸ w⟩

/-- A flat or narrow top has empty tail closure when the earlier clean
cores satisfy the timed reach inequalities and the union of earlier tails
fits the remaining return budget. Earlier shell widths can vary freely. -/
theorem flat_top_no_tail {D : CH.Digraph} {V : Finset ℕ} {u q r k g : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kpos : 1 ≤ k) (time : k + 1 ≤ q) (top : (bfs D V u k).card ≤ r)
    (adj : (Yc D V (bfs D V u) (k - 1)).card < q)
    (ac : ∀ m, 1 ≤ m → m < k → (Yc D V (bfs D V u) m).card ≤ q)
    (room : ∀ m, 2 ≤ m → m < k → (g : ℤ) - suffixExcess (bfs D V u) r m k ≤ ((Yc D V (bfs D V u) m).card : ℤ))
    (start : ∀ j, 1 ≤ j → j + 2 ≤ k → ∃ C : ℕ,
      (C : ℤ) ≤ (g : ℤ) - suffixExcess (bfs D V u) r j k ∧ 2 * (Yc D V (bfs D V u) j).card ≤ C * (C + 1))
    (budget : k - 1 + g+(priorTails D V u k).card ≤ q) :
    Tl D V (bfs D V u) k=∅ := by
  classical
  let L := bfs D V u
  let Y := Yc D V L
  have far {j z b n} (j1 : 1 ≤ j) (gap : j+2 ≤ k) (zy : z ∈ Y j) (bm : b ∈ L k)
      (back : Walk D V b z n) (np : 1 ≤ n) (nt : n ≤ 1+(priorTails D V u k).card) : False := by
    obtain ⟨C,cs,ct⟩ := start j j1 gap
    obtain ⟨l,lt,ret⟩ := ExtP1ReachClock.bfs_reach (Y:=Y) free hu deg gap
      (fun _ _ _ => sdiff_subset) (fun m jm mk => ac m (by omega) mk)
      (fun _ _ _ _ vy => Yc_closed vy) (fun m jm mk => room m (by omega) mk)
      cs ct top bm zy
    exact free b _ (by omega) (by omega) (back.append ret)
  apply eq_empty_iff_forall_notMem.mpr
  intro t tm
  obtain ⟨_,b,bm,_,_,raw⟩ := mem_Tl.mp tm
  obtain ⟨j,j1,jk,x,xm,bx⟩ := raw_head free hu kpos time bm raw
  have xv := bfs_sub hu j xm
  have first : Walk D V b x 1 := .step xv bx (.refl _)
  by_cases bad : x ∈ Tl D V L j
  · have xt : x ∈ priorTails D V u k := mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,by omega⟩,bad⟩
    obtain ⟨i,i1,ik,y,ym,n,nt,path⟩ := earlier_escape free hu (by omega) (by omega) xt
    exact far i1 ik ym bm (first.append path) (by omega) (by omega)
  have good : x ∈ Y j := mem_sdiff.mpr ⟨xm,bad⟩
  by_cases gap : j+2 ≤ k
  · exact far j1 gap good bm first (by decide) (by omega)
  have eq : j=k-1 := by omega
  have next : j+1=k := by omega
  have bound : (Y j).card<q := eq ▸ adj
  obtain ⟨l,lt,w⟩ := adjacent_reach (Y := Y j) (N := L k) free (sdiff_subset.trans (bfs_sub hu j)) (bfs_sub hu k)
    bound.le good bm top (fun y ym => deg y (bfs_sub hu j (mem_sdiff.mp ym).1))
    (fun y ym => by rw [←next]; exact Yc_closed ym)
  exact free b _ (by omega) (by omega) (first.append w)

#print axioms bounded_exit
#print axioms earlier_escape
#print axioms flat_top_no_tail
end LeanCH.BR.ExtTailEscape
