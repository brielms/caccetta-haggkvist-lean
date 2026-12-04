import checkpoints.triangle_arbitrary_20261202.deletion.CloneTransfer

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 BR45

/-- A fresh vertex receives from P and sends to H. All old rows agree on
their old targets, and excluding returns from H to P suffices for triangles. -/
private def relay (D : CH.Digraph) (v : ℕ) (P H : Finset ℕ) : CH.Digraph :=
  fun x y => if x=v then decide (y∈H) else if y=v then decide (x∈P) else D x y

theorem insert_relay {D : CH.Digraph} {R P H : Finset ℕ} {v : ℕ}
    (safe : QFree D R 3) (fresh : v∉R) (hr : H⊆R)
    (apart : Disjoint P H) (noReturn : ∀ h∈H, ∀ x∈P, D h x≠true) :
    ∃ E : CH.Digraph, QFree E (insert v R) 3 ∧
      (∀ x∈R, (outN E (insert v R) x).card =
        (outN D R x).card + (if x∈P then 1 else 0)) ∧
      outN E (insert v R) v=H ∧ ∀ x∈R, ∀ y∈R, E x y=D x y := by
  classical
  let E := relay D v P H
  have ne {x} (xr : x∈R) : x≠v := fun eq => fresh (eq ▸ xr)
  have loop : E v v≠true := by simp [E,relay,show v∉H from fun h => fresh (hr h)]
  have keep (x) (xr : x∈R) (y) (yr : y∈R) : E x y=D x y := by simp [E,relay,ne xr,ne yr]
  have incoming (x) (xr : x∈R) : E x v=true ↔ x∈P := by simp [E,relay,ne xr]
  have outgoing (x) : E v x=true ↔ x∈H := by simp [E,relay]
  have goes (x) (xr : x∈R) (y) (yr : y∈R) (vx : E v x=true) (xy : E x y=true)
      (yv : E y v=true) : False :=
    noReturn x ((outgoing x).mp vx) y ((incoming y yr).mp yv) ((keep x xr y yr) ▸ xy)
  refine ⟨E,DotOriginalStarReturn.qfree_three_of_tests ?_ ?_ ?_,?_,?_,keep⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | xr
    · exact loop
    · rw [keep x xr x xr]
      exact loopfree safe (by decide) xr
  · intro x hx y hy xy yx
    rcases mem_insert.mp hx with rfl | xr <;> rcases mem_insert.mp hy with rfl | yr
    · exact loop xy
    · exact disjoint_left.mp apart ((incoming _ yr).mp yx) ((outgoing _).mp xy)
    · exact disjoint_left.mp apart ((incoming _ xr).mp xy) ((outgoing _).mp yx)
    · exact digonfree safe (by decide) xr yr ((keep _ xr _ yr) ▸ xy) ((keep _ yr _ xr) ▸ yx)
  · intro x hx y hy z hz xy yz zx
    rcases mem_insert.mp hx with rfl | xr <;> rcases mem_insert.mp hy with rfl | yr <;>
      rcases mem_insert.mp hz with rfl | zr
    · exact loop xy
    · exact loop xy
    · exact loop zx
    · exact goes _ yr _ zr xy yz zx
    · exact loop yz
    · exact goes _ zr _ xr yz zx xy
    · exact goes _ xr _ yr zx xy yz
    · exact safe x 3 (by decide) (by decide) (.step yr ((keep _ xr _ yr) ▸ xy)
        (.step zr ((keep _ yr _ zr) ▸ yz) (.step xr ((keep _ zr _ xr) ▸ zx) (.refl _))))
  · intro x xr
    have eq : outN E R x=outN D R x := by
      ext y
      simp only [mem_outN]
      exact and_congr_right (fun yr => by rw [keep x xr y yr])
    have ins := delete_count (D:=E) (mem_insert_self v R) x
    rw [erase_insert fresh,eq] at ins
    rw [←ins]
    by_cases hit : x∈P <;> simp [E,relay,ne xr,hit]
  · ext x
    simp only [mem_outN,outgoing]
    exact ⟨And.right,fun h => ⟨mem_insert_of_mem (hr h),h⟩⟩

/-- Two spare labels suffice if the exact-floor rows can all feed one new
vertex with t safe heads. The other spare label copies one of those heads. -/
theorem relay_and_copy {D : CH.Digraph} {R P H : Finset ℕ} {a b t : ℕ}
    (safe : QFree D R 3) (ar : a∉R) (br : b∉R) (ab : a≠b) (positive : 0<t)
    (hr : H⊆R) (apart : Disjoint P H) (noReturn : ∀ h∈H, ∀ x∈P, D h x≠true)
    (heads : t≤H.card) (floor : ∀ x∈R, t≤(outN D R x).card)
    (paid : ∀ x∈R, (outN D R x).card=t → x∈P) :
    ∃ E : CH.Digraph, QFree E (insert b (insert a R)) 3 ∧
      ∀ x∈insert b (insert a R), t+1≤(outN E (insert b (insert a R)) x).card := by
  obtain ⟨F,clean,rows,row,_⟩ := insert_relay safe ar hr apart noReturn
  obtain ⟨h,hh⟩ := card_pos.mp (show 0<H.card by omega)
  have fh : F a h=true := (mem_outN.mp (row.symm ▸ hh)).2
  apply copy_one_head clean (show b∉insert a R from fun m => (mem_insert.mp m).elim ab.symm br)
    (mem_insert_of_mem (hr hh))
  intro x xm
  rcases mem_insert.mp xm with rfl | xr
  · rw [row]
    simp [fh,heads]
  · rw [rows x xr]
    have f := floor x xr
    by_cases exactRow : (outN D R x).card=t
    · simp [exactRow,paid x xr exactRow]
    · omega


/-- After two weak rows leave, every surviving shortfall is exactly one.
Every row with that shortfall pointed to both removed labels. -/
theorem weak_core {D : CH.Digraph} {U : Finset ℕ} {t a b : ℕ}
    (move : ¬LowTriple D U (t+1)) (au : a∈U) (bu : b∈U.erase a)
    (wa : (outN D U a).card<t+1) (wb : (outN D U b).card<t+1) :
    let R := (U.erase a).erase b
    (∀ x∈R, t≤(outN D R x).card) ∧ (∀ x∈R, t+1≤(outN D U x).card) ∧
    ∀ x∈R, (outN D R x).card=t → D x a=true ∧ D x b=true := by
  classical
  intro R
  have next := delete_count (D:=D) au b
  have shortB : (outN D (U.erase a) b).card<t+1 := by omega
  have amounts (x : ℕ) :
      (outN D R x).card + (if D x b=true then 1 else 0) +
        (if D x a=true then 1 else 0) = (outN D U x).card := by
    rw [show R=(U.erase a).erase b from rfl,delete_count bu,delete_count au]
  have ifLow (x) (xr : x∈R) (old : (outN D U x).card≤t+1) :
      t+1≤(outN D R x).card := by
    by_contra! small
    exact move ⟨a,au,b,bu,x,xr,wa,wb.le,shortB,old,small⟩
  have floor (x) (xr : x∈R) : t≤(outN D R x).card := by
    by_cases old : (outN D U x).card≤t+1
    · exact (ifLow x xr old).trans' (by omega)
    have v := amounts x
    split_ifs at v <;> omega
  have olds (x) (xr : x∈R) : t+1≤(outN D U x).card := by
    by_contra! small
    have v := amounts x
    have f := ifLow x xr small.le
    omega
  let P := R.filter (fun x => (outN D R x).card=t)
  have back (x) (xp : x∈P) : D x a=true ∧ D x b=true := by
    obtain ⟨xr,exactRow⟩ := mem_filter.mp xp
    have big : ¬(outN D U x).card≤t+1 := fun h => by have v := ifLow x xr h; omega
    have v := amounts x
    constructor <;> split_ifs at v <;> omega
  exact ⟨floor,olds,fun x xr eq => back x (mem_filter.mpr ⟨xr,eq⟩)⟩

/-- If a side cannot supply a low triple, induction forces exactly two weak
rows. Their combined heads among all other labels fit strictly below t. -/
theorem two_weak_union {D : CH.Digraph} {U : Finset ℕ} {t : ℕ}
    (safe : QFree D U 3) (pos : 0<t) (size : U.card=3*(t+1))
    (prior : BypassRepair.NoHost 3 (t+1)) :
    LowTriple D U (t+1) ∨ ∃ a∈U, ∃ b∈U.erase a,
      (outN D U a).card<t+1 ∧ (outN D U b).card<t+1 ∧
      let R := (U.erase a).erase b
      (∀ x∈R, t+1≤(outN D U x).card) ∧
      (outN D R a ∪ outN D R b).card<t := by
  classical
  by_cases move : LowTriple D U (t+1)
  · exact Or.inl move
  right
  have live : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,au,wa⟩ : ∃ a∈U, (outN D U a).card<t+1 := by
    by_contra! floor
    exact prior D U live size.le safe floor
  have second : ∃ b∈U.erase a, (outN D U b).card<t+1 := by
    by_contra! all
    have rem := card_erase_of_mem au
    obtain ⟨h,hu⟩ := card_pos.mp (show 0<(U.erase a).card by omega)
    obtain ⟨p,pu,ne,pa,tight,_⟩ := BypassCloneCover.misses_copy prior size.le safe au
      (mem_of_mem_erase hu) (mem_erase.mp hu).1 (fun x xu ne => all x (mem_erase.mpr ⟨ne,xu⟩))
    rcases guarded_clone_or_triple safe (by omega) au (mem_erase.mpr ⟨ne,pu⟩) wa tight pa
      with path | ⟨E,ok,rows⟩
    · exact move path
    · exact prior E U live size.le ok rows
  obtain ⟨b,bu,wb⟩ := second
  let R := (U.erase a).erase b
  have ru : R⊆U := (erase_subset ..).trans (erase_subset ..)
  have ar : a∉R := fun h => notMem_erase _ _ (mem_of_mem_erase h)
  have br : b∉R := notMem_erase _ _
  have ab : a≠b := (mem_erase.mp bu).1.symm
  obtain ⟨floor,olds,edges⟩ := weak_core move au bu wa wb
  let P := R.filter (fun x => (outN D R x).card=t)
  let H := outN D R a ∪ outN D R b
  have pr : P⊆R := filter_subset _ _
  have hr : H⊆R := union_subset outN_subset outN_subset
  have back (x) (xp : x∈P) : D x a=true ∧ D x b=true :=
    edges x (mem_filter.mp xp).1 (mem_filter.mp xp).2
  have meet (h) (hh : h∈H) : ∃ z∈U, D z h=true ∧ ∀ x∈P, D x z=true := by
    rcases mem_union.mp hh with ah | bh
    · exact ⟨a,au,(mem_outN.mp ah).2,fun x xp => (back x xp).1⟩
    · exact ⟨b,mem_of_mem_erase bu,(mem_outN.mp bh).2,fun x xp => (back x xp).2⟩
  have di : Disjoint P H := disjoint_left.mpr fun h hp hh => by
    obtain ⟨z,zu,zh,toZ⟩ := meet h hh
    exact digonfree safe (by decide) zu (ru (hr hh)) zh (toZ h hp)
  have no (h) (hh : h∈H) (x) (xp : x∈P) : D h x≠true := by
    obtain ⟨z,zu,zh,toZ⟩ := meet h hh
    exact fun hx => safe z 3 (by decide) (by decide)
      (.step (ru (hr hh)) zh (.step (ru (pr xp)) hx (.step zu (toZ x xp) (.refl _))))
  refine ⟨a,au,b,bu,wa,wb,olds,?_⟩
  by_contra! enough
  obtain ⟨E,ok,rows⟩ := relay_and_copy (safe.mono_set ru) ar br ab pos hr di no enough floor
    (fun x xr eq => mem_filter.mpr ⟨xr,eq⟩)
  have rebuild : insert b (insert a R)=U := by
    rw [insert_comm]
    dsimp [R]
    rw [insert_erase bu,insert_erase au]
  rw [rebuild] at ok rows
  exact prior E U live size.le ok rows


/-- At exact order, choose any three labels T, with a prescribed third label
allowed. If their complement will not transfer three low rows, two surviving
rows agree off at most one replacement. One hits all of T, and every other
surviving row hits T at most once. -/
theorem three_mark_donor {D : CH.Digraph} {W T : Finset ℕ} {t : ℕ}
    (safe : QFree D W 3) (pos : 0<t) (order : W.card=3*(t+2)) (regular : OutEq (t+2) D W)
    (tw : T⊆W) (three : T.card=3) (prior : BypassRepair.NoHost 3 (t+1)) :
    let U := W \ T
    LowTriple D U (t+1) ∨ ∃ x∈U, ∃ y∈U.erase x, T⊆outN D W x ∧ D x y≠true ∧
      (outN D U x).card<t+1 ∧ (outN D U y).card<t+1 ∧
      outN D W y ⊆ insert x (outN D W x) ∧
      ∀ z∈U, z≠x → z≠y → (outN D T z).card≤1 := by
  classical
  intro U
  have count := card_sdiff_add_card_eq_card tw
  have sz : U.card=3*(t+1) := by change (W \ T).card=_; omega
  have uw : U⊆W := sdiff_subset
  obtain move | ⟨a,au,b,bu,wa,wb,others,small⟩ :=
    two_weak_union (safe.mono_set uw) pos sz prior
  · exact Or.inl move
  right
  let R := (U.erase a).erase b
  let H := outN D R a ∪ outN D R b
  change H.card<t at small
  have both (z) (zw : z∈W) (edge : z≠a → z≠b → z∉T → D a z=true ∨ D b z=true) :
      z∈H∪T ∨ z=a ∨ z=b := by
    by_cases za : z=a
    · exact Or.inr (Or.inl za)
    by_cases zb : z=b
    · exact Or.inr (Or.inr zb)
    by_cases zt : z∈T
    · exact Or.inl (mem_union_right _ zt)
    have zr : z∈R := mem_erase.mpr ⟨zb,mem_erase.mpr ⟨za,mem_sdiff.mpr ⟨zw,zt⟩⟩⟩
    rcases edge za zb zt with az | bz
    · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨zr,az⟩)))
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_outN.mpr ⟨zr,bz⟩)))
  have cap := card_union_le H T
  have full (x) (xw : x∈W) (inc : outN D W x ⊆ H∪T) : outN D W x=H∪T := by
    have row := regular x xw
    exact eq_of_subset_of_card_le inc (by omega)
  have tail (z) (zu : z∈U) (za : z≠a) (zb : z≠b) : (outN D T z).card≤1 := by
    have h := others z (mem_erase.mpr ⟨zb,mem_erase.mpr ⟨za,zu⟩⟩)
    have split := card_outN_union (D:=D) (show Disjoint T U from disjoint_sdiff) z
    rw [show T∪U=W from union_sdiff_of_subset tw,regular z (uw zu)] at split
    omega
  have bw := uw (mem_of_mem_erase bu)
  have aw := uw au
  have aa := loopfree safe (by decide) aw
  have bb := loopfree safe (by decide) bw
  by_cases ab : D a b=true
  · have ba := digonfree safe (by decide) aw bw ab
    have eq := full b bw (by
      intro z hz
      rcases both z (mem_outN.mp hz).1 (fun _ _ _ => Or.inr (mem_outN.mp hz).2) with ok | rfl | rfl
      · exact ok
      · exact (ba (mem_outN.mp hz).2).elim
      · exact (bb (mem_outN.mp hz).2).elim)
    refine ⟨b,mem_of_mem_erase bu,a,mem_erase.mpr ⟨(mem_erase.mp bu).1.symm,au⟩,
      eq.symm ▸ subset_union_right,ba,wb,wa,?_,fun z zu zb za => tail z zu za zb⟩
    intro z hz
    rcases both z (mem_outN.mp hz).1 (fun _ _ _ => Or.inl (mem_outN.mp hz).2) with ok | rfl | rfl
    · exact mem_insert_of_mem (eq.symm ▸ ok)
    · exact (aa (mem_outN.mp hz).2).elim
    · exact mem_insert_self ..
  · have eq := full a aw (by
      intro z hz
      rcases both z (mem_outN.mp hz).1 (fun _ _ _ => Or.inl (mem_outN.mp hz).2) with ok | rfl | rfl
      · exact ok
      · exact (aa (mem_outN.mp hz).2).elim
      · exact (ab (mem_outN.mp hz).2).elim)
    refine ⟨a,au,b,bu,eq.symm ▸ subset_union_right,ab,wa,wb,?_,tail⟩
    intro z hz
    rcases both z (mem_outN.mp hz).1 (fun _ _ _ => Or.inr (mem_outN.mp hz).2) with ok | rfl | rfl
    · exact mem_insert_of_mem (eq.symm ▸ ok)
    · exact mem_insert_self ..
    · exact (bb (mem_outN.mp hz).2).elim


/-- In the exceptional three-mark case replace one of the original marks
by the second weak vertex. The actual induced child at the lower exact
order has only one deficient row, short by a single edge. -/
theorem single_defect_child {D : CH.Digraph} {W T : Finset ℕ} {t : ℕ}
    (safe : QFree D W 3) (pos : 0<t) (order : W.card=3*(t+2)) (regular : OutEq (t+2) D W)
    (tw : T⊆W) (three : T.card=3) (prior : BypassRepair.NoHost 3 (t+1)) :
    LowTriple D (W \ T) (t+1) ∨
    ∃ b∈W \ T, ∃ z∈T, ∃ a∈W \ T,
      let S := insert z ((W \ T).erase b)
      S.card=3*(t+1) ∧ a∈S ∧ (outN D S a).card=t ∧
      (∀ x∈S, x≠a → t+1≤(outN D S x).card) ∧
      ∀ x∈S, D x a=true → (outN D S x).card=t+1 → D x b=true := by
  classical
  let U := W \ T
  by_cases move : LowTriple D U (t+1)
  · exact Or.inl move
  obtain ⟨a,au,b,bu,hits,ab,wa,wb,_,_⟩ :=
    (three_mark_donor safe pos order regular tw three prior).resolve_left move
  obtain ⟨z,zt,sink⟩ := BRq3.exists_sink (safe.mono_set tw) (card_pos.mp (by omega)) three.le
  let V := U.erase b
  let S := insert z V
  let R := (U.erase a).erase b
  have uw : U⊆W := sdiff_subset
  have uf := card_sdiff_add_card_eq_card tw
  change U.card+T.card=W.card at uf
  change a∈U at au
  change b∈U.erase a at bu
  change (outN D U a).card<t+1 at wa
  change (outN D U b).card<t+1 at wb
  have bin : b∈U := mem_of_mem_erase bu
  have vw : V⊆W := (erase_subset ..).trans uw
  have zv : z∉V := fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 zt
  have av : a∈V := mem_erase.mpr ⟨(mem_erase.mp bu).1.symm,au⟩
  have sz : S.card=3*(t+1) := by
    rw [show S=insert z (U.erase b) from rfl,card_insert_of_notMem zv,card_erase_of_mem bin]
    omega
  have sum (x : ℕ) : (outN D W x).card=(outN D T x).card+(outN D U x).card := by
    have h := card_outN_union (D:=D) (show Disjoint T U from disjoint_sdiff) x
    simpa only [show T∪U=W from union_sdiff_of_subset tw] using h
  have remove (x : ℕ) := delete_count (D:=D) bin x
  have add (x : ℕ) : (outN D S x).card=(outN D V x).card+(if D x z=true then 1 else 0) := by
    have h := delete_count (D:=D) (mem_insert_self z V) x
    rw [erase_insert zv] at h
    exact h.symm
  have az := (mem_outN.mp (hits zt)).2
  have ta : outN D T a=T := eq_of_subset_of_card_le outN_subset (card_le_card (fun w wt =>
    mem_outN.mpr ⟨wt,(mem_outN.mp (hits wt)).2⟩ : T⊆outN D T a))
  have arow := sum a
  rw [ta,three,regular a (uw au)] at arow
  have delA := remove a
  simp [ab] at delA
  have defA : (outN D S a).card=t := by
    rw [add,az]
    change (outN D (U.erase b) a).card+1=t
    omega
  have rest (x) (xr : x∈R) : t+1≤(outN D V x).card := by
    by_contra! fail
    have cut := remove x
    change (outN D V x).card + _ = _ at cut
    have low : (outN D U x).card≤t+1 := by split_ifs at cut <;> omega
    have back := delete_count (D:=D) av x
    have same : V.erase a=R := by exact erase_right_comm ..
    rw [same] at back
    have first := delete_count (D:=D) au b
    exact move ⟨a,au,b,bu,x,xr,wa,wb.le,by omega,low,by change (outN D R x).card<t+1; omega⟩
  refine Or.inr ⟨b,bin,z,zt,a,au,sz,mem_insert_of_mem av,defA,?_,?_⟩
  · intro x xs ne
    rcases mem_insert.mp xs with rfl | xv
    · have empty : outN D T x=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        sink y (mem_outN.mp hy).1 (mem_outN.mp hy).2
      have eq := sum x
      rw [empty,card_empty,zero_add,regular x (tw zt)] at eq
      have cut := remove x
      rw [add]
      change t+1≤(outN D (U.erase b) x).card+_
      split_ifs at cut <;> omega
    · have xr : x∈R := mem_erase.mpr ⟨(mem_erase.mp xv).1,mem_erase.mpr ⟨ne,mem_of_mem_erase xv⟩⟩
      exact (rest x xr).trans ((add x).symm ▸ Nat.le_add_right _ _)
  · intro x xs xa tight
    rcases mem_insert.mp xs with rfl | xv
    · exact (digonfree safe (by decide) (uw au) (tw zt) az xa).elim
    have ne : x≠a := fun eq => loopfree safe (by decide) (uw au) (eq ▸ xa)
    have xr : x∈R := mem_erase.mpr ⟨(mem_erase.mp xv).1,mem_erase.mpr ⟨ne,mem_of_mem_erase xv⟩⟩
    have cut := remove x
    change (outN D V x).card + _ = _ at cut
    have old := delete_count (D:=D) au x
    have next := delete_count (D:=D) bu x
    have first := delete_count (D:=D) au b
    rw [add] at tight
    by_contra xb
    simp [xb] at cut
    simp only [xa,ite_true] at old
    exact move ⟨a,au,b,bu,x,xr,wa,wb.le,by omega,by omega,by omega⟩


/-- From any initial three marks, either their complement already admits
a funded low triple, or exchanging one mark with one survivor makes such
a triple available immediately. The other two marks can be retained. -/
theorem transfer_with_one_seed_exchange {D : CH.Digraph} {W T : Finset ℕ} {t : ℕ}
    (safe : QFree D W 3) (pos : 0<t) (order : W.card=3*(t+2)) (regular : OutEq (t+2) D W)
    (tw : T⊆W) (three : T.card=3) (prior : BypassRepair.NoHost 3 (t+1)) :
    LowTriple D (W \ T) (t+1) ∨
      ∃ b∈W \ T, ∃ z∈T, LowTriple D (W \ insert b (T.erase z)) (t+1) := by
  classical
  rcases single_defect_child safe pos order regular tw three prior with path |
    ⟨b,bu,z,zt,a,_,size,_,_,other,_⟩
  · exact Or.inl path
  let S := insert z ((W \ T).erase b)
  have sw : S⊆W := insert_subset (tw zt) ((erase_subset ..).trans sdiff_subset)
  have switch : W \ insert b (T.erase z)=S := by
    have zw := tw zt
    have bz : b≠z := fun e => (mem_sdiff.mp bu).2 (e ▸ zt)
    ext v
    simp only [S,mem_sdiff,mem_insert,mem_erase]
    grind
  refine Or.inr ⟨b,bu,z,zt,switch ▸ ?_⟩
  rcases two_weak_union (safe.mono_set sw) pos size prior with path | ⟨x,xs,y,ys,wx,wy,_⟩
  · exact path
  by_cases eq : x=a
  · have ne : y≠a := eq ▸ (mem_erase.mp ys).1
    exact (not_lt_of_ge (other y (mem_of_mem_erase ys) ne) wy).elim
  · exact (not_lt_of_ge (other x xs eq) wx).elim

end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.three_mark_donor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.three_mark_donor

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.single_defect_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.single_defect_child


/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.transfer_with_one_seed_exchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.transfer_with_one_seed_exchange
