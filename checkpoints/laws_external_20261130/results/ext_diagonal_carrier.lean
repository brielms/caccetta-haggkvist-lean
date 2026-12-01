import checkpoints.laws_external_20261130.results.ext_wide_top_core

namespace LeanCH.BR.ExtDiagonalCarrier
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS2 ClaudeLawS6

section Core
variable {D : CH.Digraph} {V Y A : Finset ℕ} {q r : ℕ} {h : ℕ → ℕ}
variable (free : QFree D V q) (yv : Y ⊆ V) (av : A ⊆ V)
variable (up : ∀ x ∈ Y, ∀ y ∈ Y, D x y=true → h x<h y)
variable (rows : ∀ x ∈ Y, outN D V x ⊆ Y ∪ A)
variable (deg : ∀ x ∈ Y, r ≤ (outN D V x).card)
variable (r6 : 6 ≤ r) (rq : r ≤ q) (ys : Y.card ≤ r+1) (aSize : A.card=r)
include free yv av up rows deg r6 rq ys aSize

omit ys in
private theorem position {b y} (bm : b ∈ A) (ym : y ∈ Y) (byE : D b y=true) :
    1 ≤ (outN D V y ∩ Y).card ∧ (outN D V y ∩ Y).card+(r-2) ≤ (above h Y y).card := by
  have no (v : ℕ) (_ : v ∈ Y) (n : ℕ) (near : Near D V y n v) (budget : n+1 ≤ r-1) :
      D v b≠true := by
    obtain ⟨j,jn,w⟩ := near
    intro vb
    exact free b _ (by omega) (by omega) (.step (yv ym) byE (w.snoc (av bm) vb))
  have start : Near D V y 0 y := ⟨0,le_rfl,.refl _⟩
  exact ⟨Y_in_pos rows deg aSize ym bm (no y ym 0 start (by omega)),
    Y_chain rows deg aSize up bm no (r-2) y ym 0 start (by omega)⟩

/-- A return can land on at most two vertices of a closed acyclic core. -/
theorem at_most_two_heads {b} (bm : b ∈ A) : (outN D V b ∩ Y).card ≤ 2 := by
  classical
  by_contra! many
  obtain ⟨y,ym,cap⟩ := exists_top h (S := outN D V b ∩ Y) (X := Y) inter_subset_right
    (card_pos.mp (by omega))
  obtain ⟨yo,yY⟩ := mem_inter.mp ym
  obtain ⟨p,c⟩ := position free yv av up rows deg r6 rq aSize bm yY (mem_outN.mp yo).2
  omega

omit free yv av rq in
private theorem two_targets {b c y} (bm : b ∈ A) (cm : c ∈ A) (ym : y ∈ Y)
    (ne : b ≠ c)
    (toB : ∀ v ∈ Y, ∀ n, Near D V y n v → n+3 ≤ r → D v b≠true)
    (toC : ∀ v ∈ Y, ∀ n, Near D V y n v → n+4 ≤ r → D v c≠true) : False := by
  have lb := Y_chain2 rows deg aSize up (by omega) bm cm ne toB toC (r-3) y ym 0
    ⟨0,le_rfl,.refl _⟩ (by omega)
  have cap := above_card_lt (h := h) ym
  omega

/-- No other vertex of the flat layer can reach a returning source in one
or two steps. In particular its in-layer ancestor set is a singleton. -/
theorem isolated_source {b c y t} (bm : b ∈ A) (cm : c ∈ A) (ym : y ∈ Y)
    (byE : D b y=true) (ne : b ≠ c) (walk : Walk D V c b t) (t2 : t ≤ 2) : False := by
  apply two_targets up rows deg r6 ys aSize bm cm ym ne
  · rintro v _ n ⟨j,jn,yv'⟩ budget vb
    exact free b _ (by omega) (by omega) (.step (yv ym) byE (yv'.snoc (av bm) vb))
  · rintro v _ n ⟨j,jn,yv'⟩ budget vc
    exact free b _ (by omega) (by omega) (.step (yv ym) byE ((yv'.snoc (av cm) vc).append walk))

/-- On the diagonal a second head is possible, but all returns have the
same source in the flat layer. -/
theorem unique_source {b c y z} (bm : b ∈ A) (cm : c ∈ A) (ym : y ∈ Y) (zm : z ∈ Y)
    (byE : D b y=true) (cz : D c z=true) : b=c := by
  classical
  by_contra ne
  by_cases eq : y=z
  · subst z
    apply two_targets up rows deg r6 ys aSize bm cm ym ne
    · rintro v _ n ⟨j,jn,yv'⟩ budget vb
      exact free b _ (by omega) (by omega) (.step (yv ym) byE (yv'.snoc (av bm) vb))
    · rintro v _ n ⟨j,jn,yv'⟩ budget vc
      exact free c _ (by omega) (by omega) (.step (yv ym) cz (yv'.snoc (av cm) vc))
  have chooseFan {a t b' z'} (am : a ∈ A) (tm : t ∈ A) (hm : b' ∈ Y) (zm' : z' ∈ Y)
      (edge : D a b'=true) (zt : z'≠b') (lower : h z' ≤ h b') (ta : t≠a) :
      Walk D V a t 2 := by
    have cap : above h Y b' ⊆ (Y.erase b').erase z' := by
      intro w wm
      obtain ⟨wy,gt⟩ := mem_filter.mp wm
      exact mem_erase.mpr ⟨fun e => by subst w; omega,
        mem_erase.mpr ⟨fun e => by subst w; omega,wy⟩⟩
    have high := card_le_card cap
    rw [card_erase_of_mem (mem_erase.mpr ⟨zt,zm'⟩),card_erase_of_mem hm] at high
    obtain ⟨_,cnt⟩ := position free yv av up rows deg r6 rq aSize am hm edge
    have miss (back : D b' a=true) : False :=
      free a 2 (by decide) (by omega) (.step (yv hm) edge (.step (av am) back (.refl _)))
    have fan := Y_fan rows deg aSize hm am miss (by omega) t tm ta
    exact .step (yv hm) edge (.step (av tm) fan (.refl _))
  rcases le_total (h y) (h z) with le | le
  · exact isolated_source free yv av up rows deg r6 rq ys aSize bm cm ym byE ne
      (chooseFan cm bm zm ym cz eq le ne) (by decide)
  · exact isolated_source free yv av up rows deg r6 rq ys aSize cm bm zm cz (Ne.symm ne)
      (chooseFan bm cm ym zm byE (Ne.symm eq) le (Ne.symm ne)) (by decide)
end Core

/-- Raw BFS instance: if the width of the preceding wide layer is r+1
and its closure core is acyclic, its return edges into the
core have a common source and at most two destinations. -/
theorem bfs_acyclic_returns {D : CH.Digraph} {V : Finset ℕ} {u q r j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r6 : 6 ≤ r) (rq : r ≤ q) (wide : (bfs D V u j).card ≤ r+1)
    (flat : (bfs D V u (j+1)).card=r)
    (acyclic : QFree D (Yc D V (bfs D V u) j) (r+1)) :
    (∀ b ∈ bfs D V u (j+1), (outN D V b ∩ Yc D V (bfs D V u) j).card ≤ 2) ∧
    ∀ b ∈ bfs D V u (j+1), ∀ c ∈ bfs D V u (j+1), ∀ y ∈ Yc D V (bfs D V u) j,
      ∀ z ∈ Yc D V (bfs D V u) j, D b y=true → D c z=true → b=c := by
  let Y := Yc D V (bfs D V u) j
  have sub : Y ⊆ bfs D V u j := sdiff_subset
  have ys := (card_le_card sub).trans wide
  have yv := sub.trans (ExtTightDipAndWindow.bfs_sub hu _)
  obtain ⟨h,up⟩ := ExtTightDipAndWindow.exists_rank Y acyclic ys
  have row (x : ℕ) (xm : x ∈ Y) := Yc_closed xm
  have yd (x : ℕ) (xm : x ∈ Y) := deg x (yv xm)
  have av := ExtTightDipAndWindow.bfs_sub (D := D) hu (j+1)
  exact ⟨fun _ bm => at_most_two_heads free yv av up row yd r6 rq ys flat bm,
    fun _ bm _ cm _ ym _ zm byE cz => unique_source free yv av up row yd r6 rq ys flat bm cm ym zm byE cz⟩

/-- On every flat layer following a shell of width at most r+1, all
edges returning to the preceding closure core have one source and at
most two heads, even if the preceding shell contains an (r+1)-cycle. -/
theorem bfs_returns {D : CH.Digraph} {V : Finset ℕ} {u q r j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r6 : 6 ≤ r) (rq : r ≤ q) (j1 : 1 ≤ j) (wide : (bfs D V u j).card ≤ r+1)
    (flat : (bfs D V u (j+1)).card=r) :
    (∀ b ∈ bfs D V u (j+1), (outN D V b ∩ Yc D V (bfs D V u) j).card ≤ 2) ∧
    ∀ b ∈ bfs D V u (j+1), ∀ c ∈ bfs D V u (j+1), ∀ y ∈ Yc D V (bfs D V u) j,
      ∀ z ∈ Yc D V (bfs D V u) j, D b y=true → D c z=true → b=c := by
  classical
  let L := bfs D V u
  let Y := Yc D V L j
  let A := L (j+1)
  have yl : Y ⊆ L j := sdiff_subset
  have yv := yl.trans (bfs_sub hu _)
  have av : A ⊆ V := bfs_sub hu _
  have small := (card_le_card yl).trans wide
  by_cases ac : QFree D Y (r+1)
  · exact bfs_acyclic_returns free hu deg r6 rq wide flat ac
  obtain ⟨c,g,g1,gr,cl⟩ : ∃ c g, 1 ≤ g ∧ g ≤ r+1 ∧ Walk D Y c c g := by
    by_contra! no
    exact ac (fun c g g1 gr => no c g g1 gr)
  have size : g=r+1 := by
    by_contra ne
    exact free c g g1 (by omega) (cl.mono yv)
  obtain ⟨F,_,per,arc⟩ := ExtTightDipAndWindow.periodic_of_closed (by omega) cl
  have arcV (i : ℕ) : F (i+1) ∈ V ∧ D (F i) (F (i+1))=true := ⟨yv (arc i).1,(arc i).2⟩
  have minV (c n : ℕ) (n1 : 1 ≤ n) (ng : n<g) := free c n n1 (by omega)
  have minY (c n : ℕ) (n1 : 1 ≤ n) (ng : n<g) (w : Walk D Y c c n) : False :=
    minV c n n1 ng (w.mono yv)
  have sub : (range g).image F ⊆ Y := by
    intro v vm
    obtain ⟨i,_,rfl⟩ := mem_image.mp vm
    have fm := (arc (i+g-1)).1
    rwa [show i+g-1+1=i+g by omega,per] at fm
  have order := ExtTightDipAndWindow.cycle_card arc minY per (by omega)
  have eq : (range g).image F = L j := eq_of_subset_of_card_le (sub.trans yl) (by
    change (bfs D V u j).card ≤ _
    omega)
  have index {y} (ym : y ∈ L j) : ∃ i, i<g ∧ F i=y := by
    rw [← eq] at ym
    obtain ⟨i,im,iy⟩ := mem_image.mp ym
    exact ⟨i,mem_range.mp im,iy⟩
  have fan {b y} (bm : b ∈ A) (ym : y ∈ Y) (byE : D b y=true) :
      ∀ a ∈ A, a≠b → D y a=true := by
    obtain ⟨i,ig,fi⟩ := index (yl ym)
    have one : outN D V y ∩ Y ⊆ {F (i+1)} := by
      intro z zm
      obtain ⟨zo,zy⟩ := mem_inter.mp zm
      have path : Walk D V (F i) z 1 := fi ▸ Walk.step (yv zy) (mem_outN.mp zo).2 (.refl z)
      obtain ⟨d,d1,dmax,fd⟩ := ExtTightDipAndWindow.F_reach arcV minV per ig (index (yl zy)) path (by decide)
      obtain rfl : d=1 := by omega
      exact mem_singleton.mpr fd.symm
    have cap := card_le_card one
    rw [card_singleton] at cap
    exact Y_fan (fun _ ym => Yc_closed ym) (fun v vm => deg v (yv vm)) flat ym bm
      (fun yb => free b 2 (by decide) (by omega)
        (.step (yv ym) byE (.step (av bm) yb (.refl b)))) cap
  constructor
  · intro b bm
    obtain ⟨p,pm,pb⟩ := ExtFlatTopTail.bfs_parent hu j1 bm
    obtain ⟨i,ig,fi⟩ := index pm
    have inc : outN D V b ∩ Y ⊆ {F (i+1), F (i+2)} := by
      intro z zm
      obtain ⟨zo,zy⟩ := mem_inter.mp zm
      have pb' : D (F i) b=true := fi ▸ pb
      have path : Walk D V (F i) z 2 := .step (av bm) pb' (.step (yv zy) (mem_outN.mp zo).2 (.refl z))
      obtain ⟨d,d1,d2,fd⟩ := ExtTightDipAndWindow.F_reach arcV minV per ig (index (yl zy)) path (by decide)
      rcases (show d=1 ∨ d=2 by omega) with rfl | rfl <;> simp [← fd]
    exact (card_le_card inc).trans (by simpa using card_insert_le (F (i+1)) {F (i+2)})
  · intro b bm a am y ym z zm byE az
    by_contra ne
    have ya := fan bm ym byE a am (Ne.symm ne)
    have zb := fan am zm az b bm ne
    exact free b 4 (by decide) (by omega)
      (.step (yv ym) byE (.step (av am) ya (.step (yv zm) az (.step (av bm) zb (.refl b)))))

#print axioms bfs_returns
#print axioms at_most_two_heads
#print axioms isolated_source
#print axioms unique_source
#print axioms bfs_acyclic_returns
end LeanCH.BR.ExtDiagonalCarrier
