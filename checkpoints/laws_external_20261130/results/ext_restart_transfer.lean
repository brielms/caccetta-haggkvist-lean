import checkpoints.laws_external_20261130.results.ext_adjacent_dip

namespace LeanCH.BR.ExtRestartTransfer
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtWideTopCore
open DotTwoPassShellTransport ShapeClimbRoot

private theorem transfer_data {D : CH.Digraph} {V : Finset ℕ} {u q r a h : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (half : a + 2 ≤ (r + 1) / 2) (h1 : 1 ≤ h)
    (range : a + 2 + h+2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i < a + 2 → (bfs D V u i).card = r)
    (wide : (bfs D V u (a + 2)).card = r + 1) (dip : (bfs D V u (a + 3)).card + 1 ≤ r)
    : (bfs D V u (a+3)).card+1=r ∧
      (∀ w ∈ bfs D V u (a+2), ∀ z ∈ bfs D V u (a+3), D w z=true) ∧
      (∀ i, 1 ≤ i → i ≤ h → ∀ v ∈ bfs D V u (a+2+i), ∀ x ∈ outN D V v,
        ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ x ∈ bfs D V u (a+2+j)) := by
  classical
  let L := bfs D V u
  obtain ⟨_, exactDip, fan⟩ := ExtAdjacentDip.adjacent_dip_fan free hu deg r10 rq (by omega) half flat wide dip
  change (bfs D V u (a+3)).card+1=r at exactDip
  have down (i : ℕ) (i1 : 1 ≤ i) (w : ℕ) (wm : w ∈ L (a+2))
      (z : ℕ) (zm : z ∈ L (a+2+i)) : Walk D V w z i := by
    induction i generalizing z with
    | zero => omega
    | succ i ih =>
      by_cases zero : i=0
      · subst i
        exact .step (bfs_sub hu _ zm) (fan w wm z zm) (.refl _)
      obtain ⟨y, ym, yz⟩ := ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ a+2+i) zm
      exact (ih (by omega) y ym).snoc (bfs_sub hu _ zm) yz
  have heads (i : ℕ) (i1 : 1 ≤ i) (ih : i ≤ h) (v : ℕ) (vm : v ∈ L (a+2+i))
      (x : ℕ) (xo : x ∈ outN D V v) : ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ x ∈ L (a+2+j) := by
    obtain ⟨j, jmax, xj⟩ := bfs_step free hu (a+2+i) (by omega) (by omega) v vm x xo
    have old : a+2 < j := by
      by_contra! low
      by_cases zero : j=0
      · subst j
        rw [bfs_zero, mem_singleton] at xj
        subst x
        exact free u _ (by omega) (by omega) ((bfs_depth _ v vm).snoc hu (mem_outN.mp xo).2)
      by_cases eq : j=a+2
      · subst j
        exact free x _ (by omega) (by omega)
          ((down i i1 x xj v vm).snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)
      obtain ⟨w, wm, n, nt, xw⟩ := flat_prefix_exit free hu deg (by omega) rq (by omega)
        flat (by omega) (by omega) xj
      exact free x _ (by omega) (by omega)
        ((xw.append (down i i1 w wm v vm)).snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)
    exact ⟨j-(a+2), by omega, by omega, by rwa [show a+2+(j-(a+2))=j by omega]⟩
  exact ⟨exactDip, fan, heads⟩

private theorem layers_unique {F : CH.Digraph} {U : Finset ℕ} {g K : ℕ} {P : ℕ → Finset ℕ}
    (zero : P 0 = {g}) (sub : ∀ i, P i ⊆ U)
    (dis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (attain : ∀ i, i ≤ K → ∀ x ∈ P i, Walk F U g x i)
    (step : ∀ i, i < K → ∀ v ∈ P i, ∀ x ∈ outN F U v, ∃ j, j ≤ i + 1 ∧ x ∈ P j) :
    ∀ i, i ≤ K → bfs F U g i=P i := by
  have lands : ∀ n, n ≤ K → ∀ {x}, Walk F U g x n → ∃ j, j ≤ n ∧ x ∈ P j := by
    intro n
    induction n with
    | zero =>
      intro _ x walk
      obtain rfl := BRq3.walk_zero walk
      exact ⟨0, le_rfl, by simp [zero]⟩
    | succ n ih =>
      intro bound x walk
      obtain ⟨v, path, xu, vx⟩ := walk.unsnoc
      obtain ⟨j, jn, vj⟩ := ih (by omega) path
      obtain ⟨i, ij, xi⟩ := step j (by omega) v vj x (mem_outN.mpr ⟨xu, vx⟩)
      exact ⟨i, by omega, xi⟩
  intro i ik
  by_cases iz : i=0
  · simp [iz, zero, bfs_zero]
  ext x
  constructor
  · intro xb
    obtain ⟨j, ji, xj⟩ := lands i ik (bfs_depth i x xb)
    by_cases eq : j=i
    · exact eq ▸ xj
    rw [bfs_pos iz] at xb
    exact ((mem_layer.mp xb).2 (mem_ball.mpr ⟨sub j xj, j, by omega, attain j (by omega) x xj⟩)).elim
  · intro xi
    rw [bfs_pos iz]
    refine mem_layer.mpr ⟨mem_ball.mpr ⟨sub i xi, i, le_rfl, attain i ik x xi⟩,?_⟩
    intro short
    obtain ⟨_, n, ni, path⟩ := mem_ball.mp short
    obtain ⟨j, jn, xj⟩ := lands n (by omega) path
    exact disjoint_left.mp (dis i j (by omega)) xi xj

private def enc (x : ℕ) := x+2
private def embed (A : Finset ℕ) := A.image enc
private def host (V : Finset ℕ) := insert 0 (insert 1 (embed V))
private def graft (D : CH.Digraph) (A : Finset ℕ) (s : ℕ) : CH.Digraph
  | 0, 0 => false
  | 0, 1 => true
  | 0, y+2 => decide (y ∈ A)
  | _+1, 0 => false
  | _+1, 1 => false
  | 1, y+2 => D s y
  | x+2, y+2 => D x y

private def proj (g s : ℕ) : ℕ → ℕ
  | 0 => g
  | 1 => s
  | x+2 => x

private theorem enc_inj : Function.Injective enc := fun _ _ h => Nat.add_right_cancel h

private theorem enc_embed {x : ℕ} {A : Finset ℕ} : enc x ∈ embed A ↔ x ∈ A := by
  simp [embed, Finset.mem_image, enc_inj.eq_iff]

private theorem embed_size (A : Finset ℕ) : (embed A).card=A.card :=
  card_image_of_injective _ enc_inj

private theorem graft_map {D : CH.Digraph} {A V : Finset ℕ} {g s : ℕ}
    (gv : g ∈ V) (av : A ⊆ V) (sa : s ∈ A) (fan : ∀ y ∈ A, D g y = true) :
    ∀ {x y n}, Walk (graft D A s) (host V) x y n → Walk D V (proj g s x) (proj g s y) n := by
  have pv : ∀ y ∈ host V, proj g s y ∈ V := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact gv
    rcases mem_insert.mp hy with rfl | hy
    · exact av sa
    obtain ⟨a, am, rfl⟩ := mem_image.mp hy
    exact am
  have pe : ∀ x y, graft D A s x y=true → D (proj g s x) (proj g s y)=true := by
    intro x y
    match x, y with
    | 0, 0 => simp [graft]
    | 0, 1 => exact fun _ => fan _ sa
    | 0, y+2 => exact fun h => fan y (of_decide_eq_true h)
    | x+1, 0 => simp [graft]
    | x+1, 1 => simp [graft]
    | 1, y+2 => exact id
    | x+2, y+2 => exact id
  intro x y n walk
  induction walk with
  | refl => exact .refl _
  | step hy arc _ ih => exact .step (pv _ hy) (pe _ _ arc) ih

/-- The rooted graph on the nominal suffix is an ordinary q-free graph of the
same minimum degree. Its first layer has width r and every subsequent width
through the horizon agrees with the original suffix, including a failed floor. -/
theorem restart_profile {D : CH.Digraph} {V : Finset ℕ} {u q r a h : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (half : a + 2 ≤ (r + 1) / 2) (h1 : 1 ≤ h)
    (budget : a + 2 + h+2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i < a + 2 → (bfs D V u i).card = r)
    (wide : (bfs D V u (a + 2)).card = r + 1) (dip : (bfs D V u (a + 3)).card + 1 ≤ r) :
    ∃ F U g, QFree F U q ∧ g ∈ U ∧ (∀ x ∈ U, r ≤ (outN F U x).card) ∧
      (bfs F U g 1).card=r ∧ ∀ i, 2 ≤ i → i ≤ h+1 → (bfs F U g i).card=(bfs D V u (a+2+i)).card := by
  classical
  let L := bfs D V u
  let w := a+2
  let A := L (w+1)
  obtain ⟨size, fan, heads⟩ := transfer_data free hu deg r10 rq half h1 budget flat wide dip
  change A.card+1=r at size
  obtain ⟨s, sa⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨g, gw⟩ := card_pos.mp (show 0 < (L w).card by change 0 < (bfs D V u (a+2)).card; omega)
  let F := graft D A s
  let U := host V
  have old {v} (vm : v ∈ V) : enc v ∈ U :=
    mem_insert_of_mem (mem_insert_of_mem (enc_embed.mpr vm))
  let P (i : ℕ) := if i=0 then {0} else (if i=1 then {1} else ∅) ∪ embed (L (w+i))
  have pzero : P 0={0} := by simp [P]
  have pmem {i x} (i1 : 1 ≤ i) : x ∈ P i ↔ (i=1 ∧ x=1) ∨ ∃ y ∈ L (w+i), enc y=x := by
    by_cases eq : i=1 <;> simp [P, show i ≠ 0 by omega, eq, embed]
  have own {i y} (i1 : 1 ≤ i) (ym : y ∈ L (w+i)) : enc y ∈ P i := (pmem i1).2 (Or.inr ⟨y, ym, rfl⟩)
  have pj {i x} (i1 : 1 ≤ i) (xm : x ∈ P i) : proj g s x ∈ L (w+i) := by
    rcases (pmem i1).1 xm with ⟨rfl, rfl⟩ | ⟨y, yl, rfl⟩
    · exact sa
    · exact yl
  have pu (i : ℕ) : P i ⊆ U := by
    intro x xm
    by_cases z : i=0
    · subst i; rw [pzero, mem_singleton] at xm; subst x; exact mem_insert_self _ _
    rcases (pmem (show 1 ≤ i by omega)).1 xm with ⟨_, rfl⟩ | ⟨y, ym, rfl⟩
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact old (bfs_sub hu _ ym)
  have nz {i x} (i1 : 1 ≤ i) (xm : x ∈ P i) : x ≠ 0 := by
    rcases (pmem i1).1 xm with ⟨_, rfl⟩ | ⟨y,_, rfl⟩ <;> simp [enc]
  have dis (i j : ℕ) (ne : i ≠ j) : Disjoint (P i) (P j) := by
    apply disjoint_left.mpr
    intro x xi xj
    by_cases iz : i=0
    · subst i; rw [pzero, mem_singleton] at xi; exact nz (by omega) xj xi
    by_cases jz : j=0
    · subst j; rw [pzero, mem_singleton] at xj; exact nz (by omega) xi xj
    exact disjoint_left.mp (bfs_disj (w+i) (w+j) (by omega)) (pj (by omega) xi) (pj (by omega) xj)
  have step {i} (ih : i ≤ h) : ∀ v ∈ P i, ∀ x ∈ outN F U v, ∃ j, j ≤ i+1 ∧ x ∈ P j := by
    intro v vi x xo
    have edge := (mem_outN.mp xo).2
    by_cases iz : i=0
    · subst i; rw [pzero, mem_singleton] at vi; subst v
      refine ⟨1, le_rfl,(pmem le_rfl).2 ?_⟩
      match x with
      | 0 => simp [F, graft] at edge
      | 1 => exact Or.inl ⟨rfl, rfl⟩
      | y+2 => exact Or.inr ⟨y, of_decide_eq_true edge, rfl⟩
    have vpos := nz (by omega) vi
    have ov : ∃ y, x=enc y ∧ D (proj g s v) y=true := by
      match v, x with
      | 0,_ => exact (vpos rfl).elim
      | n+1, 0 => simp [F, graft] at edge
      | n+1, 1 => simp [F, graft] at edge
      | 1, y+2 => exact ⟨_, rfl, edge⟩
      | n+2, y+2 => exact ⟨_, rfl, edge⟩
    obtain ⟨y, rfl, vy⟩ := ov
    have yv : y ∈ V := by
      have := (mem_outN.mp xo).1
      change enc y ∈ insert 0 (insert 1 (embed V)) at this
      simpa [enc, embed, Finset.mem_image] using this
    obtain ⟨j, j1, jmax, yj⟩ := heads i (by omega) ih _ (pj (by omega) vi) y (mem_outN.mpr ⟨yv, vy⟩)
    exact ⟨j, jmax, own j1 yj⟩
  have reach : ∀ i, 1 ≤ i → ∀ y ∈ L (w+i), Walk F U 0 (enc y) i := by
    intro i i1
    induction i, i1 using Nat.le_induction with
    | base => exact fun y ym => .step (old (bfs_sub hu _ ym)) (decide_eq_true ym) (.refl _)
    | succ i i1 ih =>
      intro y ym
      obtain ⟨b, bm, byEdge⟩ := ExtFlatTopTail.bfs_parent hu (show 1 ≤ w+i by omega)
        (show y ∈ bfs D V u ((w+i)+1) from ym)
      exact (ih b bm).snoc (old (bfs_sub hu _ ym)) byEdge
  have eq := layers_unique (K := h+1) pzero pu dis (F := F) (by
    intro i _ x xm
    by_cases iz : i=0
    · subst i; rw [pzero, mem_singleton] at xm; subst x; exact .refl _
    rcases (pmem (show 1 ≤ i by omega)).1 xm with ⟨rfl, rfl⟩ | ⟨y, ym, rfl⟩
    · exact .step (mem_insert_of_mem (mem_insert_self _ _)) rfl (.refl _)
    · exact reach _ (by omega) _ ym) (fun i ih => step (i := i) (by omega))
  refine ⟨F, U, 0,?_, mem_insert_self _ _,?_,?_,?_⟩
  · intro x n n1 nq path
    exact free _ n n1 nq (graft_map (bfs_sub hu _ gw) (bfs_sub hu _) sa (fan g gw) path)
  · intro x xm
    have rootRow : insert 1 (embed A) ⊆ outN F U 0 := by
      intro y ym
      rcases mem_insert.mp ym with rfl | ym
      · exact mem_outN.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), rfl⟩
      obtain ⟨v, va, rfl⟩ := mem_image.mp ym
      exact mem_outN.mpr ⟨old (bfs_sub hu _ va), decide_eq_true va⟩
    have fresh : 1 ∉ embed A := by simp [embed, enc]
    rcases mem_insert.mp xm with rfl | xm
    · simpa [card_insert_of_notMem fresh, embed_size, size] using card_le_card rootRow
    have liftRow {v z} (vm : v ∈ V) (edges : ∀ y, D v y=true → F z (enc y)=true) :
        r ≤ (outN F U z).card := by
      exact (by simpa only [embed_size] using deg v vm : r ≤ (embed (outN D V v)).card).trans (card_le_card (by
        intro y ym
        obtain ⟨b, bm, rfl⟩ := mem_image.mp ym
        exact mem_outN.mpr ⟨old (mem_outN.mp bm).1, edges _ (mem_outN.mp bm).2⟩))
    rcases mem_insert.mp xm with rfl | xm
    · exact liftRow (bfs_sub hu _ sa) (fun _ => id)
    obtain ⟨v, vm, rfl⟩ := mem_image.mp xm
    exact liftRow vm (fun _ => id)
  · rw [eq 1 (by omega)]
    have fresh : 1 ∉ embed A := by simp [embed, enc]
    simpa [P, A, embed_size, card_insert_of_notMem fresh] using size
  · intro i i2 ih
    rw [eq i ih]
    simp [P, show i ≠ 0 by omega, show i ≠ 1 by omega, embed_size, w, L]

/-- Consider an arbitrary flat run, an adjacent unit excursion, another
flat run, a second adjacent unit excursion, and a final flat run. A narrow
last shell has its full successor floor independently of both rise depths. -/
theorem two_excursions_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a b j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (half : a + 2 ≤ (r + 1) / 2)
    (half2 : b + 2 ≤ (r + 1) / 2) (j1 : 1 ≤ j) (budget : a + 2 + (b + 2 + j) + 2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i < a + 2 → (bfs D V u i).card = r)
    (wide : (bfs D V u (a + 2)).card = r + 1) (dip : (bfs D V u (a + 3)).card + 1 ≤ r)
    (middle : ∀ i, 2 ≤ i → i < b + 2 → (bfs D V u (a + 2 + i)).card = r)
    (wide2 : (bfs D V u (a + 2 + (b + 2))).card = r + 1)
    (dip2 : (bfs D V u (a + 2 + (b + 3))).card + 1 ≤ r)
    (endFlat : ∀ i, 2 ≤ i → i < j → (bfs D V u (a + 2 + (b + 2 + i))).card = r)
    (top : (bfs D V u (a + 2 + (b + 2 + j))).card ≤ r) :
    r ≤ (bfs D V u (a+2+(b+2+j+1))).card := by
  obtain ⟨F,U,g,fq,gu,fd,first,shift⟩ := restart_profile (h := b+2+j)
    free hu deg r10 rq half (by omega) budget flat wide dip
  rw [← shift (b+2+j+1) (by omega) le_rfl]
  apply ExtAdjacentDip.adjacent_dip_suffix_floor fq gu fd r10 rq half2 j1 (by omega)
  · intro i i1 iend
    by_cases one : i=1
    · simpa only [one] using first
    · rw [shift i (by omega) (by omega)]
      exact middle i (by omega) iend
  · exact (shift (b+2) (by omega) (by omega)).trans wide2
  · rw [shift (b+3) (by omega) (by omega)]
    exact dip2
  · intro i i2 ij
    exact (shift _ (by omega) (by omega)).trans (endFlat _ i2 ij)
  · exact (shift _ (by omega) (by omega)).le.trans top

#print axioms two_excursions_floor

#print axioms restart_profile
end LeanCH.BR.ExtRestartTransfer

