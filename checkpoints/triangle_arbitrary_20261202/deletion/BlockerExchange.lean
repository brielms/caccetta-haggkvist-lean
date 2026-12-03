import checkpoints.triangle_arbitrary_20261202.deletion.BlockerClosure
import LeanCH.BR.BRq3FSE4
import checkpoints.shen_extension.TripleBankFreeRepair

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 BR45

def paid (D : CH.Digraph) (T : Finset ℕ) (d : ℕ) : Finset ℕ :=
  T.filter fun v => d ≤ (outN D T v).card

def side (T : Finset ℕ) (a b : ℕ) := insert b (T.erase a)

/-- Losing a previously paid row requires it to be exactly at quota, to
point at the removed label, and to miss the label coming in. -/
private theorem lost {D : CH.Digraph} {T : Finset ℕ} {a b v d : ℕ}
    (bo : b ∉ T) (vold : v ∈ paid D T d) (va : v ≠ a)
    (vnew : v ∉ paid D (side T a b) d) :
    (outN D T v).card=d ∧ D v a=true ∧ D v b≠true := by
  classical
  obtain ⟨vi,floor⟩ := mem_filter.mp vold
  have vm : v ∈ side T a b := mem_insert_of_mem (mem_erase.mpr ⟨va,vi⟩)
  have low : (outN D (side T a b) v).card < d := by
    by_contra! high
    exact vnew (mem_filter.mpr ⟨vm,high⟩)
  have eraseRow : outN D (T.erase a) v = (outN D T v).erase a := by
    ext u; simp [mem_outN,and_assoc]
  have sub : outN D (T.erase a) v ⊆ outN D (side T a b) v := fun u hu =>
    mem_outN.mpr ⟨mem_insert_of_mem (mem_outN.mp hu).1,(mem_outN.mp hu).2⟩
  have step := card_le_card sub
  rw [eraseRow] at step
  have hit : a ∈ outN D T v := by
    by_contra h
    rw [erase_eq_of_notMem h] at step
    omega
  rw [card_erase_of_mem hit] at step
  refine ⟨by omega,(mem_outN.mp hit).2,?_⟩
  intro vb
  have incl : insert b (outN D (T.erase a) v) ⊆ outN D (side T a b) v :=
    insert_subset (mem_outN.mpr ⟨mem_insert_self ..,vb⟩) sub
  have fresh : b ∉ outN D (T.erase a) v := fun h => bo (mem_of_mem_erase (mem_outN.mp h).1)
  have cnt := card_le_card incl
  rw [card_insert_of_notMem fresh,eraseRow,card_erase_of_mem hit] at cnt
  omega

/-- Moving an underpaid row to the other side pays it even if it loses
the one label swapped out of that side. -/
private theorem entered {D : CH.Digraph} {T U : Finset ℕ} {a b d e : ℕ}
    (di : Disjoint T U) (weak : (outN D T a).card < d)
    (floor : d+e ≤ (outN D (T ∪ U) a).card) : a ∈ paid D (side U b a) e := by
  have cnt := card_outN_union (D:=D) di a
  have bound : (outN D U a).card ≤ (outN D (side U b a) a).card + 1 := by
    have sub : outN D U a ⊆ insert b (outN D (side U b a) a) := by
      intro y hy
      by_cases yb : y=b
      · simp [yb]
      · exact mem_insert_of_mem (mem_outN.mpr
          ⟨mem_insert_of_mem (mem_erase.mpr ⟨yb,(mem_outN.mp hy).1⟩),(mem_outN.mp hy).2⟩)
    exact (card_le_card sub).trans (card_insert_le ..)
  exact mem_filter.mpr ⟨mem_insert_self ..,by omega⟩

/-- Guards of a swap are rows exactly at their internal quota whose only
change would be to lose their edge to the departing vertex. -/
def guards (D : CH.Digraph) (T : Finset ℕ) (d a b : ℕ) :=
  T.filter fun v => (outN D T v).card=d ∧ D v a=true ∧ D v b≠true

/-- Either exchanging two underpaid rows increases the total number of paid
rows, or at least two distinct tight rows obstruct that very exchange. -/
theorem exchange {D : CH.Digraph} {T U : Finset ℕ} {a b d e : ℕ}
    (di : Disjoint T U) (av : a ∈ T) (bv : b ∈ U)
    (wa : (outN D T a).card < d) (wb : (outN D U b).card < e)
    (da : d+e ≤ (outN D (T ∪ U) a).card) (db : d+e ≤ (outN D (T ∪ U) b).card) :
    (paid D T d ∪ paid D U e).card <
      (paid D (side T a b) d ∪ paid D (side U b a) e).card ∨
    2 ≤ (guards D T d a b ∪ guards D U e b a).card := by
  classical
  let P := paid D T d ∪ paid D U e
  let Q := paid D (side T a b) d ∪ paid D (side U b a) e
  have ao : a ∉ U := fun h => disjoint_left.mp di av h
  have bo : b ∉ T := fun h => disjoint_left.mp di h bv
  have ap : a ∉ P := fun h => (mem_union.mp h).elim
    (fun h => (not_le.mpr wa) (mem_filter.mp h).2) (fun h => ao (mem_filter.mp h).1)
  have bp : b ∉ P := fun h => (mem_union.mp h).elim
    (fun h => bo (mem_filter.mp h).1) (fun h => (not_le.mpr wb) (mem_filter.mp h).2)
  have aq := entered (b:=b) di wa da
  have db' : e+d ≤ (outN D (U ∪ T) b).card := by simpa [add_comm,union_comm] using db
  have bq := entered (b:=a) di.symm wb db'
  have gain : ({a,b} : Finset ℕ) ⊆ Q \ P := insert_subset
    (mem_sdiff.mpr ⟨mem_union_right _ aq,ap⟩) (singleton_subset_iff.mpr
    (mem_sdiff.mpr ⟨mem_union_left _ bq,bp⟩))
  have two := card_le_card gain
  rw [card_pair (show a≠b from fun eq => ao (eq ▸ bv))] at two
  have trap : P \ Q ⊆ guards D T d a b ∪ guards D U e b a := by
    intro v hv
    obtain ⟨vp,vq⟩ := mem_sdiff.mp hv
    rcases mem_union.mp vp with h | h
    · have ne : v≠a := fun eq => ap (eq ▸ vp)
      exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp h).1,
        lost bo h ne (fun q => vq (mem_union_left _ q))⟩)
    · have ne : v≠b := fun eq => bp (eq ▸ vp)
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,
        lost ao h ne (fun q => vq (mem_union_right _ q))⟩)
  change P.card < Q.card ∨ _
  by_cases grows : P.card < Q.card
  · exact Or.inl grows
  have old := card_sdiff_add_card_inter P Q
  have new := card_sdiff_add_card_inter Q P
  rw [inter_comm Q P] at new
  have bound := card_le_card trap
  exact Or.inr (by omega)

def score (D : CH.Digraph) (W : Finset ℕ) (d e : ℕ) (T : Finset ℕ) :=
  (paid D T d ∪ paid D (W \ T) e).card

/-- At least one exchanged row is under quota. Equal-score moves are allowed. -/
inductive Exchanges (D : CH.Digraph) (W : Finset ℕ) (d e : ℕ) (start : Finset ℕ) :
    Finset ℕ → Prop
  | startAt : Exchanges D W d e start start
  | swap {T a b} (prev : Exchanges D W d e start T) (atT : a ∈ T) (bu : b ∈ W \ T)
      (eligible : (outN D T a).card < d ∨ (outN D (W \ T) b).card < e)
      (retains : score D W d e T ≤ score D W d e (side T a b)) :
      Exchanges D W d e start (side T a b)

private theorem limits {D W d e S T} (start : S ⊆ W) (reach : Exchanges D W d e S T) :
    T ⊆ W ∧ T.card=S.card := by
  induction reach with
  | startAt => exact ⟨start,rfl⟩
  | @swap T a b prev atT bu _ _ ih =>
    have fresh : b ∉ T.erase a := fun h => (mem_sdiff.mp bu).2 (mem_of_mem_erase h)
    refine ⟨insert_subset (mem_sdiff.mp bu).1 ((erase_subset ..).trans ih.1),?_⟩
    rw [side,card_insert_of_notMem fresh,card_erase_of_mem atT]
    have pos := card_pos.mpr (show T.Nonempty from ⟨a,atT⟩)
    omega

def DensePart (D : CH.Digraph) (W : Finset ℕ) (q r : ℕ) :=
  ∃ A ⊆ W, A.Nonempty ∧ A.card < W.card ∧ ∃ d, 0 < d ∧ d < r ∧
    A.card ≤ q*d ∧ ∀ x ∈ A, d ≤ (outN D A x).card

/-- Tight rows on the other side that miss the underpaid vertex. -/
def partners (D : CH.Digraph) (U : Finset ℕ) (e a : ℕ) :=
  U.filter fun v => (outN D U v).card=e ∧ D v a≠true

/-- For a weak row and a tight partner missing it, both become paid after
the swap. A stalled move must lose a different tight row. -/
theorem tight_exchange {D : CH.Digraph} {T U : Finset ℕ} {a b d e : ℕ}
    (di : Disjoint T U) (atT : a ∈ T) (weak : (outN D T a).card<d)
    (pick : b ∈ partners D U e a)
    (da : d+e ≤ (outN D (T ∪ U) a).card) (db : d+e ≤ (outN D (T ∪ U) b).card) :
    (paid D T d ∪ paid D U e).card < (paid D (side T a b) d ∪ paid D (side U b a) e).card ∨
    (guards D T d a b ∪ guards D U e b a).Nonempty := by
  classical
  let P := paid D T d ∪ paid D U e
  let Q := paid D (side T a b) d ∪ paid D (side U b a) e
  obtain ⟨bu,tight,miss⟩ := mem_filter.mp pick
  have bo : b ∉ T := fun h => disjoint_left.mp di h bu
  have ao : a ∉ U := fun h => disjoint_left.mp di atT h
  have aq : a ∈ Q := mem_union_right _ (entered (b:=b) di weak da)
  have sub : outN D T b ⊆ outN D (side T a b) b := fun _ h =>
    mem_outN.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun eq => miss (eq ▸ (mem_outN.mp h).2),
      (mem_outN.mp h).1⟩),(mem_outN.mp h).2⟩
  have size := card_le_card sub
  have split := card_outN_union (D:=D) di b
  have bq : b ∈ Q := mem_union_left _ (mem_filter.mpr ⟨mem_insert_self ..,by omega⟩)
  have ap : a ∉ P := fun h => (mem_union.mp h).elim
    (fun h => (not_le.mpr weak) (mem_filter.mp h).2) (fun h => ao (mem_filter.mp h).1)
  by_cases all : P ⊆ Q
  · have ne : P ≠ Q := by intro eq; rw [eq] at ap; exact ap aq
    exact Or.inl (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨all,ne⟩))
  obtain ⟨v,vp,vq⟩ := not_subset.mp all
  rcases mem_union.mp vp with h | h
  · exact Or.inr ⟨v,mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp h).1,
      lost bo h (fun eq => ap (eq ▸ vp)) (fun hv => vq (mem_union_left _ hv))⟩)⟩
  · exact Or.inr ⟨v,mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,
      lost ao h (fun eq => vq (eq ▸ bq)) (fun hv => vq (mem_union_right _ hv))⟩)⟩

def BlockedPartners (D : CH.Digraph) (T U : Finset ℕ) (d e : ℕ) : Prop :=
  ∀ a ∈ T, (outN D T a).card<d →
    (∀ y ∈ T, (outN D T y).card=d → D y a≠true) →
    ∀ b ∈ partners D U e a, ∃ y ∈ partners D U e a, D y b=true

/-- In a triangle-free graph a nonempty protected partner set with this
property contains a closed walk of length between four and its order. -/
theorem partner_cycle {D : CH.Digraph} {T U : Finset ℕ} {a d e : ℕ}
    (free : QFree D U 3) (closed : BlockedPartners D T U d e)
    (atT : a ∈ T) (weak : (outN D T a).card<d)
    (unguarded : ∀ y ∈ T, (outN D T y).card=d → D y a≠true)
    (nonempty : (partners D U e a).Nonempty) :
    let B := partners D U e a
    ∃ v l, 4 ≤ l ∧ l ≤ B.card ∧ Walk D B v v l := by
  classical
  let B := partners D U e a
  have back := closed a atT weak unguarded
  have bad : ¬ QFree D B B.card := by
    intro no
    obtain ⟨b,hb,src⟩ := BRq3.exists_source no nonempty (le_refl _)
    obtain ⟨y,hy,ed⟩ := back b hb
    exact src y hy ed
  unfold QFree at bad
  push Not at bad
  obtain ⟨v,l,pos,lim,w⟩ := bad
  have gt : ¬ l≤3 := fun le => (free.mono_set (show B ⊆ U from filter_subset _ _)) v l pos le w
  exact ⟨v,l,by omega,lim,w⟩

/-- Start at any division of the exact order and follow swaps of deficient
rows that improve the count. A terminal division either yields a dense part
or every pair of deficient rows has two distinct tight obstructing rows. -/
theorem settle {D : CH.Digraph} {W S : Finset ℕ} {q d e : ℕ}
    (qp : 0 < q) (dp : 0 < d) (ep : 0 < e) (order : W.card=q*(d+e))
    (sub : S ⊆ W) (size : S.card=q*d) (floor : ∀ x ∈ W, d+e ≤ (outN D W x).card) :
    DensePart D W q (d+e) ∨
    ∃ T ⊆ W, T.card=q*d ∧ Exchanges D W d e S T ∧
      (∃ a ∈ T, (outN D T a).card<d) ∧ (∃ b ∈ W \ T, (outN D (W \ T) b).card<e) ∧
      BlockedPartners D T (W \ T) d e ∧ ∀ a ∈ T, (outN D T a).card<d → ∀ b ∈ W \ T, (outN D (W \ T) b).card<e →
        2 ≤ (guards D T d a b ∪ guards D (W \ T) e b a).card := by
  classical
  let choices := W.powerset.filter (Exchanges D W d e S)
  have start : S ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr sub,.startAt⟩
  obtain ⟨T,ht,best⟩ := exists_max_image choices (score D W d e) ⟨S,start⟩
  obtain ⟨_,path⟩ := mem_filter.mp ht
  obtain ⟨tw,sz⟩ := limits sub path
  let U := W \ T
  have partition : T ∪ U = W := union_sdiff_of_subset tw
  have sc : T.card=q*d := sz.trans size
  have uc := card_sdiff_add_card_eq_card tw
  change U.card + T.card = W.card at uc
  rw [Nat.mul_add] at order
  have tpos := Nat.mul_pos qp dp
  have upos := Nat.mul_pos qp ep
  by_cases leftPaid : ∀ a ∈ T, d ≤ (outN D T a).card
  · exact Or.inl ⟨T,tw,card_pos.mp (by omega),by omega,d,dp,by omega,sc.le,leftPaid⟩
  by_cases rightPaid : ∀ b ∈ U, e ≤ (outN D U b).card
  · exact Or.inl ⟨U,sdiff_subset,card_pos.mp (by omega),by omega,e,ep,by omega,by omega,rightPaid⟩
  push Not at leftPaid rightPaid
  have other (a b) (atT : a∈T) (bu : b∈U) : W \ side T a b = side U b a := by
    ext v
    by_cases va : v=a
    · subst v
      have ne : a≠b := fun eq => (mem_sdiff.mp bu).2 (eq ▸ atT)
      simp [side,U,atT,tw atT,ne]
    by_cases vb : v=b
    · subst v
      simp [side,va]
    simp [side,U,va,vb]
  have peak (a b) (atT : a∈T) (bu : b∈U) (weakA : (outN D T a).card<d) :
      ¬ (paid D T d ∪ paid D U e).card <
        (paid D (side T a b) d ∪ paid D (side U b a) e).card := by
    intro grows
    have up : score D W d e T < score D W d e (side T a b) := by
      simpa only [score,other a b atT bu] using grows
    have reaches := path.swap atT bu (Or.inl weakA) up.le
    have candidate : side T a b ∈ choices :=
      mem_filter.mpr ⟨mem_powerset.mpr (limits sub reaches).1,reaches⟩
    exact not_lt_of_ge (best _ candidate) up
  refine Or.inr ⟨T,tw,sc,path,leftPaid,rightPaid,?_,?_⟩
  · intro a atT weak unguarded b hb
    have bu := (mem_filter.mp hb).1
    obtain ⟨y,hy⟩ := (tight_exchange (show Disjoint T U from disjoint_sdiff) atT weak hb
      (partition ▸ floor a (tw atT)) (partition ▸ floor b (mem_sdiff.mp bu).1)).resolve_left
      (peak a b atT bu weak)
    rcases mem_union.mp hy with ha | hu
    · obtain ⟨yt,ty,ya,_⟩ := mem_filter.mp ha
      exact (unguarded y yt ty ya).elim
    · obtain ⟨yu,ty,yb,ya⟩ := mem_filter.mp hu
      exact ⟨y,mem_filter.mpr ⟨yu,ty,ya⟩,yb⟩
  intro a atT weakA b bu weakB
  have inc := exchange (show Disjoint T U from disjoint_sdiff) atT bu weakA weakB
    (partition ▸ floor a (tw atT)) (partition ▸ floor b (mem_sdiff.mp bu).1)
  exact inc.resolve_left (peak a b atT bu weakA)

/-- A completed growth prefix and the surviving exchange obstruction in the same graph. -/
def TrappedFrom (D : CH.Digraph) (W B : Finset ℕ) (a r k : ℕ) : Prop :=
    ∃ T ⊆ W, BlockerClosure.Follows D k (insert a B) T ∧ T.card=3*(k+1) ∧
      (∃ b ∈ B, (outN D T b).card ≤ k ∧ r-k ≤ (outN D (W \ (T ∪ inN D W a)) b).card) ∧
      ∃ A ⊆ W, A.card=3*(k+1) ∧ Exchanges D W (k+1) (r-(k+1)) T A ∧
        (∃ u ∈ A, (outN D A u).card < k+1) ∧
        (∃ v ∈ W \ A, (outN D (W \ A) v).card < r-(k+1)) ∧
        BlockedPartners D A (W \ A) (k+1) (r-(k+1)) ∧ ∀ u ∈ A, (outN D A u).card < k+1 →
        ∀ v ∈ W \ A, (outN D (W \ A) v).card < r-(k+1) →
        2 ≤ (guards D A (k+1) u v ∪ guards D (W \ A) (r-(k+1)) v u).card

/-- Apply the growth and exchange arguments to the same original graph.
The marked common predecessor is in the initial deletion. The first outside
escape comes from a member of its original bank. -/
theorem from_predecessor {D : CH.Digraph} {W B : Finset ℕ} {a r k : ℕ}
    (free : QFree D W 3) (rows : ∀ x ∈ W, r ≤ (outN D W x).card)
    (order : W.card=3*r) (av : a ∈ W) (heads : B ⊆ outN D W a)
    (positive : 0<k) (kr : k+1<r)
    (mass : 3*k ≤ (insert a B).card) (fit : (insert a B).card ≤ 3*(k+1)) :
    DensePart D W 3 r ∨
    TrappedFrom D W B a r k := by
  classical
  have count := card_insert_le a B
  have paid : k < B.card := by omega
  rcases BlockerClosure.predecessor_escape positive free rows av heads paid order.le mass fit
      (by omega) kr with dense | ⟨T,tw,path,sz,escape⟩
  · exact Or.inl dense
  have degrees : k+1+(r-(k+1))=r := by omega
  have second := settle (d:=k+1) (e:=r-(k+1)) (by decide : 0<3) (by omega) (by omega)
    (by rwa [degrees]) tw sz (fun x hx => degrees ▸ rows x hx)
  rcases second with dense | ⟨A,aw,sizeA,moves,weakA,weakB,guarded⟩
  · exact Or.inl (degrees ▸ dense)
  · exact Or.inr ⟨T,tw,path,sz,escape,A,aw,sizeA,moves,weakA,weakB,guarded⟩

/-- Partners from which y can already be reached by one or two old arcs. -/
noncomputable def returns (D : CH.Digraph) (V C : Finset ℕ) (y : ℕ) : Finset ℕ := by
  classical
  exact C.filter fun c => D c y=true ∨ ∃ w ∈ V, D c w=true ∧ D w y=true

/-- Move a set of 3h+1 tight partners of internal minimum outdegree h in
and return a. If simultaneous shortcuts cannot pay the new quota, the
initial internal degree of one old row gives a lower bound on how many
partners reach that row within two steps in the new carrier. -/
theorem shift_quota {D : CH.Digraph} {W T C : Finset ℕ} {a d e h : ℕ}
    (free : QFree D W 3) (sub : T ⊆ W) (atT : a ∈ T) (size : T.card=3*d)
    (floor : ∀ y ∈ W, d+e ≤ (outN D W y).card)
    (pc : C ⊆ partners D (W \ T) e a) (width : C.card=3*h+1)
    (internal : ∀ c ∈ C, h ≤ (outN D C c).card) :
    let V := T.erase a ∪ C
    V.card=3*(d+h) ∧
    ((∃ E : CH.Digraph, QFree E V 3 ∧ ∀ y ∈ V, d+h ≤ (outN E V y).card) ∨
      ∃ y ∈ T.erase a, (outN D V y).card < d+h ∧
        (outN D (T.erase a) y).card+2*h+2 ≤ d+(returns D V C y).card) := by
  classical
  let R := T.erase a
  let V := R ∪ C
  have cu : C ⊆ W \ T := fun _ h => (mem_filter.mp (pc h)).1
  have cw : C ⊆ W := cu.trans sdiff_subset
  have vw : V ⊆ W := union_subset ((erase_subset ..).trans sub) cw
  have di : Disjoint R C := disjoint_left.mpr fun v hr hc =>
    (mem_sdiff.mp (cu hc)).2 (mem_of_mem_erase hr)
  have total := card_union_of_disjoint di
  change V.card=R.card+C.card at total
  have erased : R.card+1 = T.card := card_erase_add_one atT
  refine ⟨by change V.card=3*(d+h); omega,?_⟩
  have parts (y) : (outN D V y).card = (outN D R y).card+(outN D C y).card :=
    card_outN_union (D:=D) di y
  have funded (y) (yc : y ∈ C) : d+h ≤ (outN D V y).card := by
    obtain ⟨_,tight,miss⟩ := mem_filter.mp (pc yc)
    have split := card_outN_union (D:=D) (show Disjoint T (W \ T) from disjoint_sdiff) y
    rw [union_sdiff_of_subset sub] at split
    have row : outN D R y=outN D T y := by
      ext b
      simp only [R,mem_outN,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun eq => miss (eq ▸ h.2),h.1⟩,h.2⟩⟩
    have hit := internal y yc
    have base := floor y (cw yc)
    rw [parts,row]
    omega
  by_cases child : ∃ E : CH.Digraph, QFree E V 3 ∧ ∀ y ∈ V, d+h ≤ (outN E V y).card
  · exact Or.inl child
  right
  let J := V.filter fun v => (outN D V v).card < d+h
  obtain ⟨y,yj,lim⟩ := TripleBank.unpaid_row (t:=d+h) (free.mono_set vw)
    (fun E qf deg => child ⟨E,qf,deg⟩)
  change y∈J at yj
  change (outN D V y).card+(TripleBank.available D V J y).card<d+h at lim
  obtain ⟨yv,small⟩ := mem_filter.mp yj
  have yc : y ∉ C := fun h => (not_lt_of_ge (funded _ h)) small
  have yr := (mem_union.mp yv).resolve_right yc
  let K := returns D V C y
  let A := TripleBank.available D V J y
  have cover : C \ K ⊆ outN D C y ∪ A := by
    intro c hx
    obtain ⟨cc,off⟩ := mem_sdiff.mp hx
    by_cases old : D y c=true
    · exact mem_union_left _ (mem_outN.mpr ⟨cc,old⟩)
    have no : ¬(D c y=true ∨ ∃ w ∈ V, D c w=true ∧ D w y=true) :=
      fun path => off (mem_filter.mpr ⟨cc,path⟩)
    have cf : JointFreeTargets.FreeTarget D V y c :=
      ⟨mem_union_right _ cc,fun eq => yc (eq ▸ cc),old,fun edge => no (Or.inl edge),
        fun w wv e₁ e₂ => no (Or.inr ⟨w,wv,e₁,e₂⟩)⟩
    have cj : c ∉ J := fun m => (not_lt_of_ge (funded _ cc)) (mem_filter.mp m).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ cc,cj⟩,cf⟩)
  have count := (card_le_card cover).trans (card_union_le ..)
  have sum := card_sdiff_add_card_eq_card (show K ⊆ C from filter_subset _ _)
  have row := parts y
  change (outN D V y).card + A.card < d+h at lim
  refine ⟨y,yr,small,?_⟩
  change (outN D R y).card+2*h+2 ≤ d+K.card
  omega

/-- A terminal four-partner set supplies its own internal successors:
otherwise its remaining three vertices would still all have a parent.
Apply the quota shift with h=1 on these very labels. -/
theorem four_partners {D : CH.Digraph} {W T : Finset ℕ} {a d e : ℕ}
    (free : QFree D W 3) (sub : T ⊆ W) (atT : a ∈ T) (size : T.card=3*d)
    (floor : ∀ y ∈ W, d+e ≤ (outN D W y).card) (weak : (outN D T a).card<d)
    (closed : BlockedPartners D T (W \ T) d e)
    (unguarded : ∀ y ∈ T, (outN D T y).card=d → D y a≠true)
    (four : (partners D (W \ T) e a).card=4) :
    let C := partners D (W \ T) e a
    let V := T.erase a ∪ C
    V.card=3*(d+1) ∧
    ((∃ E : CH.Digraph, QFree E V 3 ∧ ∀ y ∈ V, d+1 ≤ (outN E V y).card) ∨
      ∃ y ∈ T.erase a, (outN D V y).card < d+1 ∧
        (outN D (T.erase a) y).card+4 ≤ d+(returns D V C y).card) := by
  classical
  let C := partners D (W \ T) e a
  have cw : C ⊆ W := (show C ⊆ W \ T from filter_subset _ _).trans sdiff_subset
  have back := closed a atT weak unguarded
  have internal (x) (xc : x∈C) : 1 ≤ (outN D C x).card := by
    by_contra! none
    have zero : outN D C x=∅ := card_eq_zero.mp (by omega)
    let R := C.erase x
    have cap := card_erase_of_mem xc
    change C.card=4 at four
    change R.card=C.card-1 at cap
    obtain ⟨y,yr,source⟩ := BRq3.exists_source (free.mono_set ((erase_subset ..).trans cw))
      (show R.Nonempty from card_pos.mp (by omega)) (by change R.card≤3; omega)
    obtain ⟨p,pc,py⟩ := back y (mem_of_mem_erase yr)
    have ne : p≠x := by
      rintro rfl
      have hy : y ∈ outN D C p := mem_outN.mpr ⟨mem_of_mem_erase yr,py⟩
      rw [zero] at hy
      exact notMem_empty _ hy
    exact source p (mem_erase.mpr ⟨ne,pc⟩) py
  exact shift_quota (h:=1) free sub atT size floor (C:=C) Subset.rfl four internal

/-- Start the three-vertex deletion at any prescribed vertex and obtain the
actual exchange obstruction or a smaller dense part, without a seed hypothesis. -/
theorem at_root {D : CH.Digraph} {W : Finset ℕ} {a r : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (order : W.card=3*r)
    (three : 3≤r) (aw : a∈W) :
    DensePart D W 3 r ∨ ∃ z ∈ W, z≠a ∧ D a z≠true ∧ D z a≠true ∧
      ∃ B ⊆ outN D W a, B ⊆ inN D W z ∧ B.card=2 ∧ TrappedFrom D W B a r 1 := by
  obtain ⟨z,zw,ne,az,za,B,heads,parents,two⟩ :=
    BlockerClosure.two_heads_at_boundary free reg three order.le aw
  have off : a ∉ B := fun h => loopfree free (by decide) aw (mem_outN.mp (heads h)).2
  have size := card_insert_of_notMem off
  rcases from_predecessor (k:=1) free (fun x hx => (reg x hx).ge) order aw heads
      (by decide) (by omega) (by omega) (by omega) with dense | stuck
  · exact Or.inl dense
  · exact Or.inr ⟨z,zw,ne,az,za,B,heads,parents,two,stuck⟩

/-- The initial deletion can grow with the degree. Each permitted k starts
at the prescribed vertex with exactly 3k marks. -/
theorem at_scale {D : CH.Digraph} {W : Finset ℕ} {a r k : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (order : W.card=3*r)
    (aw : a∈W) (positive : 0<k) (kr : k+1<r) (scale : 4*(3*k-2)≤r) :
    DensePart D W 3 r ∨ ∃ z ∈ W, z≠a ∧ D a z≠true ∧ D z a≠true ∧
      ∃ B ⊆ outN D W a, B ⊆ inN D W z ∧ B.card=3*k-1 ∧ TrappedFrom D W B a r k := by
  have budget : 2*((W.card-1-r)*(3*k-2)) < r*r+r := calc
    _ ≤ 2*((2*r)*(3*k-2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
    _ = r*(4*(3*k-2)) := by ring
    _ ≤ r*r := Nat.mul_le_mul_left r scale
    _ < _ := by omega
  obtain ⟨z,zw,ne,az,za,B,heads,parents,sz⟩ :=
    BlockerClosure.bank_at_root free reg budget aw
  have off : a ∉ B := fun h => loopfree free (by decide) aw (mem_outN.mp (heads h)).2
  have total := card_insert_of_notMem off
  rcases from_predecessor free (fun x hx => (reg x hx).ge) order aw heads positive kr
      (by omega) (by omega) with dense | stuck
  · exact Or.inl dense
  · exact Or.inr ⟨z,zw,ne,az,za,B,heads,parents,by omega,stuck⟩

end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.settle

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.from_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.from_predecessor

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.shift_quota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.shift_quota

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.four_partners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.four_partners

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.at_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.at_root

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.at_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.at_scale
