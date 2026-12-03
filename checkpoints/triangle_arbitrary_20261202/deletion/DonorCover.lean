import checkpoints.triangle_arbitrary_20261202.deletion.MergedDonor

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 BR45

/-- All old labels that can safely receive an edge from a new vertex whose
incoming neighbours are exactly P. -/
def safeHeads (D : CH.Digraph) (R P : Finset ℕ) :=
  R.filter (fun h => h∉P ∧ ∀ x∈P, D h x≠true)

/-- Split the deficient rows between two new independent vertices. Each
receiver can simultaneously send to every safe head for its own parents. -/
theorem two_relays {D : CH.Digraph} {R P L : Finset ℕ} {a b t : ℕ}
    (safe : QFree D R 3) (ar : a∉R) (br : b∉R) (ab : a≠b) (lr : L⊆R)
    (floor : ∀ x∈R, t≤(outN D R x).card)
    (cover : ∀ x∈R, (outN D R x).card=t → x∈P ∨ x∈L)
    (hp : t+1 ≤ (safeHeads D R P).card) (hl : t+1 ≤ (safeHeads D R L).card) :
    ∃ E : CH.Digraph, QFree E (insert b (insert a R)) 3 ∧
      ∀ x∈insert b (insert a R), t+1≤(outN E (insert b (insert a R)) x).card := by
  classical
  let HP := safeHeads D R P
  let HL := safeHeads D R L
  have freeSet (S : Finset ℕ) : Disjoint S (safeHeads D R S) :=
    disjoint_left.mpr fun _ xs xh => (mem_filter.mp xh).2.1 xs
  obtain ⟨F,ok,first,fa,keep⟩ := insert_relay (v:=a) safe ar
    (show HP⊆R from filter_subset _ _) (freeSet P) (fun _ h => (mem_filter.mp h).2.2)
  have bf : b∉insert a R := fun h => (mem_insert.mp h).elim ab.symm br
  have secondSafe (h) (hh : h∈HL) (x) (xl : x∈L) : F h x≠true := by
    rw [keep h (mem_filter.mp hh).1 x (lr xl)]
    exact (mem_filter.mp hh).2.2 x xl
  obtain ⟨E,clean,second,eb,_⟩ := insert_relay ok bf
    ((show HL⊆R from filter_subset _ _).trans (subset_insert a R)) (freeSet L) secondSafe
  refine ⟨E,clean,?_⟩
  intro x xm
  rcases mem_insert.mp xm with rfl | old
  · simpa only [eb] using hl
  rw [second x old]
  rcases mem_insert.mp old with rfl | xr
  · rw [fa]
    exact hp.trans (Nat.le_add_right _ _)
  rw [first x xr]
  have f := floor x xr
  by_cases eq : (outN D R x).card=t
  · rcases cover x xr eq with xp | xl
    · simp [eq,xp]
    · simp [eq,xl]
  · omega

/-- Parents of any chosen label y can share a receiver paying t+1: y itself
and all its heads are safe destinations by exclusion of loops, digons and triangles. -/
theorem closed_row_safe {D : CH.Digraph} {R B : Finset ℕ} {y : ℕ}
    (safe : QFree D R 3) (br : B⊆R) (yr : y∈R) :
    insert y (outN D R y) ⊆ safeHeads D R (inN D B y) := by
  intro z hz
  rcases mem_insert.mp hz with rfl | yh
  · apply mem_filter.mpr
    refine ⟨yr,fun m => loopfree safe (by decide) yr (mem_inN.mp m).2,?_⟩
    intro x xp
    exact digonfree safe (by decide) (br (mem_inN.mp xp).1) yr (mem_inN.mp xp).2
  obtain ⟨zr,yz⟩ := mem_outN.mp yh
  refine mem_filter.mpr ⟨zr,fun m => digonfree safe (by decide) yr zr yz (mem_inN.mp m).2,?_⟩
  intro x xp zx
  exact safe y 3 (by decide) (by decide)
    (.step zr yz (.step (br (mem_inN.mp xp).1) zx (.step yr (mem_inN.mp xp).2 (.refl _))))

/-- If the lower-degree induction prohibits a completion, removing the
parents of any one label from the tight set still leaves at most t safe heads.
This tests all possible simultaneous reassignments to these two receivers. -/
theorem residual_safe_cap {D : CH.Digraph} {R B : Finset ℕ} {a b t : ℕ}
    (safe : QFree D R 3) (ar : a∉R) (br : b∉R) (ab : a≠b) (sub : B⊆R)
    (size : R.card=3*t+1) (floor : ∀ x∈R, t≤(outN D R x).card)
    (tight : ∀ x∈R, (outN D R x).card=t → x∈B)
    (prior : BypassRepair.NoHost 3 (t+1)) :
    ∀ y∈R, (safeHeads D R (B \ inN D B y)).card≤t := by
  classical
  intro y yr
  by_contra! high
  let P := inN D B y
  have he := card_le_card (closed_row_safe safe sub yr)
  have off : y∉outN D R y := fun h => loopfree safe (by decide) yr (mem_outN.mp h).2
  rw [card_insert_of_notMem off] at he
  have f := floor y yr
  have cap : t+1≤(safeHeads D R P).card := by dsimp [P]; omega
  have part (x) (xr : x∈R) (eq : (outN D R x).card=t) : x∈P ∨ x∈B \ P := by
    by_cases h : x∈P
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨tight x xr eq,h⟩)
  obtain ⟨E,ok,rows⟩ := two_relays safe ar br ab (sdiff_subset.trans sub) floor part cap high
  apply prior E (insert b (insert a R)) ⟨b,mem_insert_self ..⟩ _ ok rows
  rw [card_insert_of_notMem (by simpa [ab.symm] using br),card_insert_of_notMem ar,size]
  omega


private theorem safe_anti {D : CH.Digraph} {R A B : Finset ℕ} (sub : A⊆B) :
    safeHeads D R B ⊆ safeHeads D R A := by
  intro x hx
  obtain ⟨xr,off,no⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xr,fun h => off (sub h),fun b hb => no b (sub hb)⟩

/-- Count labels which become safe after dropping just one tight parent.
Each such label consumes at least t distinct columns; every column has
only one place beyond the common safe heads. -/
theorem singleton_conflicts {D : CH.Digraph} {R B : Finset ℕ} {t : ℕ}
    (tp : 2≤t) (size : R.card=3*t+1) (tight : ∀ g∈B, (outN D R g).card=t)
    (width : (safeHeads D R B).card+1=t)
    (cap : ∀ y∈R, (safeHeads D R (B \ inN D B y)).card≤t) :
    ((R \ safeHeads D R B).filter (fun z => ∃ g∈B, z∈safeHeads D R (B.erase g))).card≤3 := by
  classical
  let F := safeHeads D R B
  let Z := (R \ F).filter (fun z => ∃ g∈B, z∈safeHeads D R (B.erase g))
  let extra (y : ℕ) := safeHeads D R (B \ inN D B y) \ F
  have budget (y) (yr : y∈R) : (extra y).card≤1 := by
    have sub : F⊆safeHeads D R (B \ inN D B y) := safe_anti sdiff_subset
    have sum := card_sdiff_add_card_eq_card sub
    have lim := cap y yr
    change F.card+1=t at width
    change (extra y).card+F.card=_ at sum
    omega
  have use (z) (zz : z∈Z) : t ≤ (R.filter (fun y => z∈extra y)).card := by
    obtain ⟨zf,g,gb,zg⟩ := mem_filter.mp zz
    rw [←tight g gb]
    apply card_le_card
    intro y gy
    have hit := mem_outN.mp gy
    have gp : g∈inN D B y := mem_inN.mpr ⟨gb,hit.2⟩
    have smaller : B \ inN D B y ⊆ B.erase g := by
      intro b hb
      exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hb).2 (eq ▸ gp),(mem_sdiff.mp hb).1⟩
    exact mem_filter.mpr ⟨hit.1,mem_sdiff.mpr ⟨safe_anti smaller zg,(mem_sdiff.mp zf).2⟩⟩
  have upper (y) (yr : y∈R) : (Z.filter (fun z => z∈extra y)).card≤1 :=
    (card_le_card (fun z hz => (mem_filter.mp hz).2 : Z.filter (fun z => z∈extra y) ⊆ extra y)).trans (budget y yr)
  have sumRows : (∑ z∈Z, (R.filter (fun y => z∈extra y)).card) =
      ∑ y∈R, (Z.filter (fun z => z∈extra y)).card := by
    simp only [card_filter]
    exact sum_comm
  have low := sum_le_sum use
  have high := sum_le_sum upper
  rw [sumRows,sum_const,smul_eq_mul] at low
  rw [sum_const,smul_eq_mul,mul_one,size] at high
  change Z.card≤3
  by_contra! big
  have product := Nat.mul_le_mul_right t (show 4≤Z.card by omega)
  omega


/-- In the exceptional three-mark case the common safe heads are precisely
the surviving heads of a. Removing one tight parent can make at most three
distinct labels newly safe, over all choices of the parent. -/
theorem three_mark_safe_heads {D : CH.Digraph} {W T : Finset ℕ} {t : ℕ}
    (safe : QFree D W 3) (tp : 2≤t) (order : W.card=3*(t+2)) (regular : OutEq (t+2) D W)
    (tw : T⊆W) (three : T.card=3) (prior : BypassRepair.NoHost 3 (t+1)) :
    LowTriple D (W \ T) (t+1) ∨ ∃ a∈W \ T, ∃ b∈(W \ T).erase a,
      let R := ((W \ T).erase a).erase b
      let B := R.filter (fun x => (outN D R x).card=t)
      safeHeads D R B=outN D R a ∧ (safeHeads D R B).card+1=t ∧
      (∀ y∈R, (safeHeads D R (B \ inN D B y)).card≤t) ∧
      ((R \ safeHeads D R B).filter (fun z => ∃ g∈B, z∈safeHeads D R (B.erase g))).card≤3 := by
  classical
  let U := W \ T
  by_cases move : LowTriple D U (t+1)
  · exact Or.inl move
  obtain ⟨a,au,b,bu,hits,ab,wa,wb,_,_⟩ :=
    (three_mark_donor safe (by omega) order regular tw three prior).resolve_left move
  change a∈U at au
  change b∈U.erase a at bu
  let R := (U.erase a).erase b
  let B := R.filter (fun x => (outN D R x).card=t)
  let F := safeHeads D R B
  have uw : U⊆W := sdiff_subset
  have rw' : R⊆W := ((erase_subset ..).trans (erase_subset ..)).trans uw
  have ar : a∉R := fun h => notMem_erase _ _ (mem_of_mem_erase h)
  have br : b∉R := notMem_erase _ _
  have ne : a≠b := (mem_erase.mp bu).1.symm
  have base := card_sdiff_add_card_eq_card tw
  change U.card+T.card=W.card at base
  have us : U.card=3*(t+1) := by omega
  have size : R.card=3*t+1 := by
    rw [show R=(U.erase a).erase b from rfl,card_erase_of_mem bu,card_erase_of_mem au]
    omega
  have ta : outN D T a=T := Subset.antisymm outN_subset (fun z zt =>
    mem_outN.mpr ⟨zt,(mem_outN.mp (hits zt)).2⟩)
  have sum := card_outN_union (D:=D) (show Disjoint T U from disjoint_sdiff) a
  rw [show T∪U=W from union_sdiff_of_subset tw,regular a (uw au),ta,three] at sum
  have da := delete_count (D:=D) au a
  have db := delete_count (D:=D) bu a
  simp [loopfree safe (by decide) (uw au)] at da
  simp [ab] at db
  have widthA : (outN D R a).card+1=t := by dsimp [R]; omega
  obtain ⟨floor,_,back⟩ := weak_core move au bu wa wb
  have tight (x) (xr : x∈R) (eq : (outN D R x).card=t) : x∈B := mem_filter.mpr ⟨xr,eq⟩
  have parents : B⊆inN D W a := fun x hx => mem_inN.mpr
    ⟨rw' (mem_filter.mp hx).1,(back x (mem_filter.mp hx).1 (mem_filter.mp hx).2).1⟩
  have sub : outN D R a⊆F := by
    intro h hh
    obtain ⟨hr,ah⟩ := mem_outN.mp hh
    have hs := closed_row_safe (B:=W) safe (Subset.rfl) (uw au)
      (mem_insert_of_mem (mem_outN.mpr ⟨rw' hr,ah⟩))
    obtain ⟨_,off,avoid⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hr,fun m => off (parents m),fun x xb => avoid x (parents xb)⟩
  have upper : F.card<t := by
    by_contra! enough
    obtain ⟨E,clean,rows⟩ := relay_and_copy (safe.mono_set rw') ar br ne (by omega)
      (show F⊆R from filter_subset ..)
      (show Disjoint B F from disjoint_left.mpr fun _ xb xf => (mem_filter.mp xf).2.1 xb)
      (fun _ xf => (mem_filter.mp xf).2.2) enough floor tight
    have restore : insert b (insert a R)=U := by
      rw [insert_comm]; dsimp [R]; rw [insert_erase bu,insert_erase au]
    rw [restore] at clean rows
    exact prior E U ⟨a,au⟩ us.le clean rows
  have same : outN D R a=F := eq_of_subset_of_card_le sub (by omega)
  have width : F.card+1=t := same ▸ widthA
  have cap := residual_safe_cap (safe.mono_set rw') ar br ne (show B⊆R from filter_subset ..)
    size floor tight prior
  exact Or.inr ⟨a,au,b,bu,same.symm,width,cap,singleton_conflicts tp size
    (fun _ h => (mem_filter.mp h).2) width cap⟩

end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.three_mark_safe_heads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.three_mark_safe_heads
