import checkpoints.subdiagonal.ExteriorExcursion
import checkpoints.shen_extension.ConsecutiveBlockerPool

/-! A shortcut through a deleted shortest cycle either funds a lower-degree
graph or ties the length of an arc of that cycle. In the latter case the
exterior route replaces that arc. Two possible heads of its last row divide
the old cycle into complementary half-open segments. Choosing the segment
with fewer marked labels makes the exchange drop at least half the marks.
Protected banks track which replacement vertices are genuinely new.
-/

namespace LeanCH.BR.FanRing.CycleSplice
open Finset BRq2 BRq3 ShenCycleSuccessor Closure Closure.MandatoryExcursion

/-- The exterior segment replaces exactly its own number of vertices of the old cycle.
Both attachment arcs and the complementary segment are present on the new cycle. -/
structure Exchange (D : CH.Digraph) (V M U : Finset ℕ) (q i j z p k : ℕ) : Prop where
  length_eq : span D V q i j = k+2
  outside_walk : Walk D U z p k
  replacement : ∃ N, Cycle D V q N ∧ N ⊆ M ∪ U ∧ i ∈ N ∧ j ∈ N ∧ z ∈ N ∧ p ∈ N ∧
    Walk D (M ∩ N) j i (q+1-(k+2)) ∧
    (∀ x ∈ M ∩ N, ∃ h ≤ q+1-(k+2), Walk D M j x h) ∧ (N \ M).card = k+1 ∧ (M \ N).card = k+1

private theorem trace {D W a b k} (ha : a ∈ W) (w : Walk D W a b k) :
    ∃ T ⊆ W, T.card ≤ k+1 ∧ a ∈ T ∧ b ∈ T ∧ Walk D T a b k ∧
      ∀ v ∈ T, ∃ h ≤ k, Walk D W a v h := by
  induction w with
  | refl t => exact ⟨{t}, singleton_subset_iff.mpr ha, by simp, by simp, by simp, .refl _,
      fun v hv => ⟨0, le_rfl, (mem_singleton.mp hv) ▸ .refl _⟩⟩
  | @step u v _ l hv edge _ ih =>
    obtain ⟨T, sub, small, vT, bT, tail, reach⟩ := ih hv
    refine ⟨insert u T, insert_subset ha sub, (card_insert_le ..).trans (by omega),
      mem_insert_self .., mem_insert_of_mem bT,
      .step (mem_insert_of_mem vT) edge (tail.mono (subset_insert ..)), ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ⟨0, Nat.zero_le _, .refl _⟩
    · obtain ⟨l, le, path⟩ := reach x h
      exact ⟨l+1, by omega, .step hv edge path⟩

private theorem make_exchange {D V M U q i j z p k} (hq : 1 ≤ q) (free : QFree D V q)
    (C : Cycle D V q M) (sub : U ⊆ V \ M) (im : i ∈ M) (jm : j ∈ M) (zu : z ∈ U)
    (iz : D i z = true) (pj : D p j = true) (w : Walk D U z p k)
    (eq : span D V q i j = k + 2) : Exchange D V M U q i j z p k := by
  obtain ⟨_, bound, _, back⟩ := segments hq free C im jm
  obtain ⟨A, au, ac, za, pa, front, _⟩ := trace zu w
  obtain ⟨B, bm, bc, jb, ib, ret, reach⟩ := trace jm back
  let N := A ∪ B
  have na : A ⊆ N := subset_union_left
  have nb : B ⊆ N := subset_union_right
  have ns : N ⊆ M ∪ U := union_subset (au.trans subset_union_right) (bm.trans subset_union_left)
  have nv := ns.trans (union_subset C.sub (sub.trans sdiff_subset))
  have sum : k+1+(q+1-span D V q i j+1)=q+1 := by omega
  have room : N.card ≤ q+1 := (card_union_le A B).trans (by omega)
  have loop := ((front.mono na).snoc (nb jb) pj).append ((ret.mono nb).snoc (na za) iz)
  rw [sum] at loop
  obtain ⟨K, kn, size, deg⟩ := boundary_closed_walk_support (free.mono_set nv) loop
  obtain rfl : K=N := eq_of_subset_of_card_le kn (size ▸ room)
  have reg := BR45.dt_reg hq (BR45.ball_q_one q hq) (free.mono_set nv) deg (by simpa using size)
  have total := card_union_le A B
  change N.card ≤ A.card+B.card at total
  have outside : N \ M = A := by
    ext v
    constructor
    · intro h
      exact (mem_union.mp (mem_sdiff.mp h).1).resolve_right (fun hb => (mem_sdiff.mp h).2 (bm hb))
    · intro h
      exact mem_sdiff.mpr ⟨na h, (mem_sdiff.mp (sub (au h))).2⟩
  have same := Finset.card_sdiff_add_card_inter N M
  have other := Finset.card_sdiff_add_card_inter M N
  rw [inter_comm M N, C.size] at other
  rw [outside] at same
  refine ⟨eq, w, N, ⟨nv, size, reg.1, reg.2⟩, ns, nb ib, nb jb, na za, na pa, ?_, ?_, ?_, ?_⟩
  · rw [← eq]
    exact ret.mono (subset_inter bm nb)
  · intro x hx
    rw [← eq]
    apply reach x
    exact (mem_union.mp (mem_inter.mp hx).2).resolve_left (fun h => (mem_sdiff.mp (sub (au h))).2 (mem_inter.mp hx).1)
  · rw [outside]; omega
  · omega

/-- If simultaneous shortcuts through eligible cycle vertices destroy q-freeness,
one exterior route ties the forward segment exactly. The relation `P j p`
selects the allowable relay vertices for each row. -/
theorem free_or_exchange {D V M U q} (hq : 1 ≤ q) (free : QFree D V q)
    (C : Cycle D V q M) (sub : U ⊆ V \ M) (P : ℕ → ℕ → Prop)
    (arc : ∀ j ∈ M, ∀ p ∈ U, P j p → D p j = true) :
    QFree (MultiPivotRepair.edited D U M P (fun i z => D i z = true)) U q ∨
    ∃ i ∈ M, ∃ j ∈ M, ∃ z ∈ U, ∃ p ∈ U, ∃ k, D i z = true ∧ P j p ∧
      Exchange D V M U q i j z p k := by
  classical
  by_cases safe : MultiPivotRepair.SafeGaps D V U M P (fun i z => D i z = true)
  · exact Or.inl (MultiPivotRepair.safe free (sub.trans sdiff_subset) safe)
  right
  unfold MultiPivotRepair.SafeGaps at safe
  push Not at safe
  obtain ⟨i, im, j, jm, z, zu, p, pu, iz, jp, k, w, fail⟩ := safe
  obtain ⟨lo, hi, front, back⟩ := segments hq free C im jm
  have lb : k+2 ≤ span D V q i j := by
    by_contra! short
    exact fail _ lo (by omega) (front.mono C.sub)
  have detour : Walk D V i j (k+2) :=
    .step (mem_sdiff.mp (sub zu)).1 iz ((w.mono (sub.trans sdiff_subset)).snoc (C.sub jm) (arc j jm p pu jp))
  have eq : span D V q i j = k+2 := by
    by_contra ne
    exact free i _ (by omega) (by omega) (detour.append (back.mono C.sub))
  exact ⟨i, im, j, jm, z, zu, p, pu, k, iz, jp, make_exchange hq free C sub im jm zu iz (arc j jm p pu jp) w eq⟩


private theorem degree_split {D : CH.Digraph} {V M : Finset ℕ} (sub : M ⊆ V) (x : ℕ) :
    (outN D (V \ M) x).card + (outN D M x).card = (outN D V x).card := by
  have apart : outN D V x ∩ M = outN D M x := by
    ext z
    simp only [mem_inter, mem_outN]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  simpa only [apart, ← RigidHost.outN_sdiff] using card_sdiff_add_card_inter (outN D V x) M


/-- The half-open segment of the named cycle starting at j and ending just
before the vertex at forward distance l. -/
noncomputable def segment (D : CH.Digraph) (M : Finset ℕ) (j l : ℕ) : Finset ℕ := by
  classical exact M.filter fun x => ∃ h < l, Walk D M j x h

private theorem mem_segment {D M j l x} :
    x ∈ segment D M j l ↔ x ∈ M ∧ ∃ h < l, Walk D M j x h := by
  classical exact mem_filter

private theorem complementary_disjoint {D V M q a b u v} (free : QFree D V q) (C : Cycle D V q M)
    (bm : b ∈ M) (total : u + v = q + 1) (back : Walk D M b a v) :
    Disjoint (segment D M a u) (segment D M b v) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨_, t, tu, ax⟩ := mem_segment.mp hx
  obtain ⟨_, s, sv, bx⟩ := mem_segment.mp hy
  obtain ⟨f, first, last, edges⟩ := back.toFun
  have pref := walk_of_edges (f := f) (m := s) (fun h hh => edges h (by omega))
  rw [first] at pref
  have same := ConsecutiveBlockerPool.same_end C bm pref bx
  have tail := walk_between edges (i := s) (j := v) sv.le le_rfl
  rw [same, last] at tail
  exact free a _ (by omega) (by omega) ((ax.append tail).mono C.sub)

/-- The return row can use j as a relay. The unused head a caps the marked
mass of the retained arc from j, independently of the eventual ingress. -/
def Port (D : CH.Digraph) (M S : Finset ℕ) (L j p : ℕ) : Prop :=
  D p j = true ∧ ∃ a ∈ outN D M p, a ≠ j ∧ ∃ l, Walk D M j a l ∧ ((segment D M j l) ∩ S).card ≤ L

private theorem half_port {D V M q p} (hq : 1 ≤ q) (free : QFree D V q)
    (C : Cycle D V q M) (S : Finset ℕ) {H : Finset ℕ} (heads : H ⊆ outN D M p) (two : 2 ≤ H.card) :
    ∃ j ∈ H, Port D M S (S.card/2) j p := by
  obtain ⟨a, aH, b, bH, ne⟩ := one_lt_card.mp two
  have ha := heads aH
  have hb := heads bH
  obtain ⟨am, pa⟩ := mem_outN.mp ha
  obtain ⟨bm, pb⟩ := mem_outN.mp hb
  obtain ⟨_, len, ab, ba⟩ := segments hq free C am bm
  let u := span D V q a b
  let v := q+1-u
  let A := segment D M a u ∩ S
  let B := segment D M b v ∩ S
  have dis : Disjoint A B := (complementary_disjoint free C bm (by dsimp [u,v]; omega) ba).mono
    inter_subset_left inter_subset_left
  have bound : A.card+B.card ≤ S.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  by_cases small : A.card ≤ S.card/2
  · exact ⟨a, aH, pa, b, hb, ne.symm, u, ab, small⟩
  · exact ⟨b, bH, pb, a, ha, ne, v, ba, show B.card ≤ S.card/2 by omega⟩

private theorem overlap_le {D V M S q i j p k L N} (C : Cycle D V q M)
    (cN : Cycle D V q N) (jm : j ∈ M) (jn : j ∈ N) (pn : p ∈ N)
    (port : Port D M S L j p) (back : Walk D (M ∩ N) j i (q + 1 - (k + 2)))
    (reach : ∀ x ∈ M ∩ N, ∃ h ≤ q + 1 - (k + 2), Walk D M j x h) : ((M ∩ N) ∩ S).card ≤ L := by
  obtain ⟨pj, a, ha, different, l, toA, short⟩ := port
  have absent : a ∉ N := fun an => different (card_le_one.mp (cN.heads p pn).le _
    (mem_outN.mpr ⟨an,(mem_outN.mp ha).2⟩) _ (mem_outN.mpr ⟨jn,pj⟩))
  have stop : q+1-(k+2) < l := by
    by_contra! fits
    obtain ⟨f, start, _, edges⟩ := back.toFun
    have pref := walk_of_edges (f := f) (m := l) (fun n hn => edges n (by omega))
    rw [start] at pref
    have same := ConsecutiveBlockerPool.same_end C jm (pref.mono inter_subset_left) toA
    have kept : f l ∈ M ∩ N := pref.end_mem_or.elim (fun e => e ▸ mem_inter.mpr ⟨jm,jn⟩) id
    exact absent (same ▸ (mem_inter.mp kept).2)
  have sub : M ∩ N ⊆ segment D M j l := by
    intro x hx
    obtain ⟨h, le, path⟩ := reach x hx
    exact mem_segment.mpr ⟨(mem_inter.mp hx).1,h,by omega,path⟩
  exact (card_le_card (inter_subset_inter sub (Subset.rfl : S ⊆ S))).trans short

/-- Delete the old cycle and offer shortcuts only through designated relay heads.
Either the smaller carrier supports the requested degree, or a genuine shortest
cycle retains at most L marked vertices of the old cycle. The exterior walk, both arcs,
and the discarded alternative head are retained on their original labels. -/
theorem host_or_splice {D V M U S q d L} (hq : 1 ≤ q) (free : QFree D V q)
    (C : Cycle D V q M) (sub : U ⊆ V \ M)
    (fund : ∀ p ∈ U, (outN D U p).card < d →
      ∃ j ∈ M, Port D M S L j p ∧ d ≤ (outN D U j).card) :
    (∃ E, QFree E U q ∧ ∀ p ∈ U, d ≤ (outN E U p).card) ∨
    ∃ N, Cycle D V q N ∧ ((M ∩ N) ∩ S).card ≤ L ∧
      ∃ i ∈ M, ∃ j ∈ M, ∃ z ∈ U, ∃ p ∈ U, ∃ k, ∃ a ∈ M \ N,
        D i z = true ∧ D p j = true ∧ D p a = true ∧
        i ∈ N ∧ j ∈ N ∧ p ∈ N ∧ z ∈ N ∧ Walk D U z p k ∧
        (N \ M).card = k+1 ∧ (M \ N).card = k+1 ∧ N ⊆ M ∪ U := by
  let P (j p : ℕ) := Port D M S L j p ∧ (outN D U p).card < d
  let E := MultiPivotRepair.edited D U M P (fun i z => D i z = true)
  rcases free_or_exchange hq free C sub P (fun _ _ _ _ e => e.1.1) with safe | witness
  · left
    refine ⟨E, safe, ?_⟩
    intro p pu
    by_cases low : (outN D U p).card < d
    · obtain ⟨j, jm, port, enough⟩ := fund p pu low
      apply enough.trans (card_le_card ?_)
      intro z hz
      have ⟨zu,jz⟩ := mem_outN.mp hz
      exact mem_outN.mpr ⟨zu, DeleteRepair.repair_new pu
        (MultiPivotRepair.target_mem.mpr ⟨zu,j,jm,⟨port,low⟩,jz⟩)⟩
    · apply (le_of_not_gt low).trans (card_le_card ?_)
      exact fun z h => mem_outN.mpr ⟨(mem_outN.mp h).1, DeleteRepair.repair_old (mem_outN.mp h).2⟩
  · right
    obtain ⟨i, im, j, jm, z, zu, p, pu, k, iz, port, _, path, N, cN, near,
      iN, jN, zN, pN, back, reach, outside, lost⟩ := witness
    have overlap := overlap_le C cN jm jN pN port.1 back reach
    obtain ⟨pj, a, ha, neq, _⟩ := port.1
    have off : a ∉ N := fun an => neq (card_le_one.mp (cN.heads p pN).le _
      (mem_outN.mpr ⟨an,(mem_outN.mp ha).2⟩) _ (mem_outN.mpr ⟨jN,pj⟩))
    exact ⟨N, cN, overlap, i, im, j, jm, z, zu, p, pu, k, a, mem_sdiff.mpr ⟨(mem_outN.mp ha).1,off⟩,
      iz,pj,(mem_outN.mp ha).2,iN,jN,pN,zN,path,outside,lost,near⟩


/-- This edge records an actual splice on the original graph and the marks
that survive it. A removed mark is excluded from every later mark set. -/
structure MarkedStep (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (A B : Finset ℕ × Finset ℕ) : Prop where
  cycle : Cycle D V q B.1
  marks : B.2 = A.2 ∩ B.1
  half : 2*B.2.card ≤ A.2.card
  route : ∃ i ∈ A.1, ∃ j ∈ A.1, ∃ z ∈ V \ A.1, ∃ p ∈ V \ A.1, ∃ k, ∃ a ∈ A.1 \ B.1,
    D i z = true ∧ D p j = true ∧ D p a = true ∧ i ∈ B.1 ∧ j ∈ B.1 ∧ p ∈ B.1 ∧ z ∈ B.1 ∧
    Walk D (V \ A.1) z p k ∧ (B.1 \ A.1).card = k+1 ∧ (A.1 \ B.1).card = k+1

/-- At critical order the smaller-degree induction excludes the funded child.
For any marks on any native cycle, the other outcome at least halves the
number of surviving marks on a new shortest cycle. -/
theorem marked_successor {q r} (X : ShenMinimumOrder.Source q r) (hq : 2 ≤ q) (hr : 0 < r)
    (critical : X.V.card ≤ q * r) (lower : BypassRepair.NoHost q (r - 1))
    {M S} (C : Cycle X.D X.V q M) (sm : S ⊆ M) :
    ∃ N, MarkedStep X.D X.V q (M,S) (N,S ∩ N) := by
  let U := X.V \ M
  have budget : U.card ≤ q*(r-1) := by
    have count := card_sdiff_add_card_eq_card C.sub
    rw [C.size] at count
    have prod : q*(r-1)+q=q*r := by
      rw [← Nat.mul_succ]
      exact congrArg (q * ·) (by omega)
    dsimp [U]; omega
  have fund (p) (pu : p ∈ U) (low : (outN X.D U p).card < r-1) :
      ∃ j ∈ M, Port X.D M S (S.card/2) j p ∧ r-1 ≤ (outN X.D U j).card := by
    have split := degree_split (D := X.D) C.sub p
    have quota := X.degree p (mem_sdiff.mp pu).1
    change (outN X.D U p).card + _ = _ at split
    obtain ⟨j,jh,port⟩ := half_port (by omega : 1 ≤ q) X.free C S Subset.rfl (by omega : 2 ≤ (outN X.D M p).card)
    have jm := (mem_outN.mp jh).1
    have pays := degree_split (D := X.D) C.sub j
    rw [C.heads j jm] at pays
    have dj := X.degree j (C.sub jm)
    exact ⟨j,jm,port,by dsimp [U]; omega⟩
  rcases host_or_splice (by omega : 1 ≤ q) X.free C (U := U) Subset.rfl fund with child | swap
  · obtain ⟨z,zu,_⟩ := (successors X hq hr critical C).1
    obtain ⟨E,safe,degree⟩ := child
    exact False.elim (lower E U ⟨z,zu⟩ budget safe degree)
  · obtain ⟨N,cN,small,i,im,j,jm,z,zu,p,pu,k,a,off,iz,pj,pa,iN,jN,pN,zN,w,outside,lost,_⟩ := swap
    have eq : (M ∩ N) ∩ S = S ∩ N := by
      ext x
      simp only [mem_inter]
      exact ⟨fun v => ⟨v.2,v.1.2⟩, fun v => ⟨⟨sm v.1,v.2⟩,v.1⟩⟩
    rw [eq] at small
    exact ⟨N,cN,rfl,by change 2*(S ∩ N).card ≤ S.card; omega,
      i,im,j,jm,z,zu,p,pu,k,a,off,iz,pj,pa,iN,jN,pN,zN,w,outside,lost⟩

/-- The cycle selected by a native successor step is available to the splice rule. -/
theorem of_native_step {q r M N} {X : ShenMinimumOrder.Source q r} (step : Step X M N) :
    Cycle X.D X.V q N := by
  obtain ⟨_, _, _, _, via⟩ := step
  exact via_cycle via

/-- The same labelled rule iterates. After t exchanges at most the original
number of marks divided by 2^t remain common to the visited cycles. -/
theorem successive_halving {q r} (X : ShenMinimumOrder.Source q r) (hq : 2 ≤ q) (hr : 0 < r)
    (critical : X.V.card ≤ q * r) (lower : BypassRepair.NoHost q (r - 1))
    {M S} (C : Cycle X.D X.V q M) (sm : S ⊆ M) :
    ∃ f : ℕ → Finset ℕ × Finset ℕ, f 0 = (M,S) ∧
      (∀ t, MarkedStep X.D X.V q (f t) (f (t+1))) ∧ ∀ t, 2^t*(f t).2.card ≤ S.card := by
  classical
  let State := {A : Finset ℕ × Finset ℕ // Cycle X.D X.V q A.1 ∧ A.2 ⊆ A.1}
  have next (A : State) : ∃ B : State, MarkedStep X.D X.V q A.val B.val := by
    obtain ⟨N, edge⟩ := marked_successor X hq hr critical lower A.property.1 A.property.2
    exact ⟨⟨(N,A.val.2 ∩ N),edge.cycle,inter_subset_right⟩,edge⟩
  let seq : ℕ → State := Nat.rec ⟨(M,S),C,sm⟩ (fun _ A => (next A).choose)
  have step (t) : MarkedStep X.D X.V q (seq t).val (seq (t+1)).val := (next (seq t)).choose_spec
  refine ⟨fun t => (seq t).val,rfl,step,?_⟩
  intro t
  induction t with
  | zero => simp [seq]
  | succ t ih =>
    rw [pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (step t).half).trans ih


/-- In a bank that already contains the cycle, the relay must still have
enough heads outside the entire bank. These are the row's eligible heads. -/
def fundedHeads (D : CH.Digraph) (M U : Finset ℕ) (d p : ℕ) : Finset ℕ :=
  (outN D M p).filter fun j => d ≤ (outN D U j).card

/-- With a protected bank, a successful splice adds half a cycle in fresh
labels. A failed attempt locates one deficient row for which at most one
of its cycle heads can fund the lower degree on the same complement. -/
theorem protected_growth {D V M B q d} (hq : 1 ≤ q) (free : QFree D V q)
    (C : Cycle D V q M) (mb : M ⊆ B) (live : (V \ B).Nonempty)
    (room : (V \ B).card ≤ q * d) (lower : BypassRepair.NoHost q d) :
    (∃ p ∈ V \ B, (outN D (V \ B) p).card < d ∧ (fundedHeads D M (V \ B) d p).card ≤ 1) ∨
    ∃ N, Cycle D V q N ∧ N ⊆ M ∪ (V \ B) ∧ q+1 ≤ 2*(N \ B).card ∧
      MarkedStep D V q (M,M) (N,M ∩ N) := by
  classical
  let U := V \ B
  have sub : U ⊆ V \ M := fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
    fun h => (mem_sdiff.mp hx).2 (mb h)⟩
  by_cases enough : ∀ p ∈ U, (outN D U p).card < d → 2 ≤ (fundedHeads D M U d p).card
  · right
    have fund (p) (pu : p ∈ U) (low : (outN D U p).card < d) :
        ∃ j ∈ M, Port D M M (M.card/2) j p ∧ d ≤ (outN D U j).card := by
      have incl : fundedHeads D M U d p ⊆ outN D M p := filter_subset _ _
      obtain ⟨j,hj,port⟩ := half_port hq free C M incl (enough p pu low)
      exact ⟨j,(mem_outN.mp (incl hj)).1,port,(mem_filter.mp hj).2⟩
    rcases host_or_splice hq free C sub fund with ⟨E,safe,degree⟩ | swap
    · exact False.elim (lower E U live room safe degree)
    obtain ⟨N,cN,overlap,i,im,j,jm,z,zu,p,pu,k,a,off,iz,pj,pa,iN,jN,pN,zN,path,outside,lost,near⟩ := swap
    have half : 2*(M ∩ N).card ≤ M.card := by
      rw [inter_eq_left.mpr inter_subset_left] at overlap
      omega
    have same : N \ B = N \ M := by
      apply Subset.antisymm (fun x h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun xm => (mem_sdiff.mp h).2 (mb xm)⟩)
      intro x h
      have xu := (mem_union.mp (near (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp xu).2⟩
    have cnt := card_sdiff_add_card_inter N M
    rw [inter_comm N M,cN.size] at cnt
    refine ⟨N,cN,near,?_,cN,rfl,half,i,im,j,jm,z,sub zu,p,sub pu,k,a,off,iz,pj,pa,iN,jN,pN,zN,
      path.mono sub,outside,lost⟩
    rw [same]; rw [C.size] at half; omega
  · push Not at enough
    obtain ⟨p,pu,low,h⟩ := enough
    exact Or.inl ⟨p,pu,low,show (fundedHeads D M U d p).card ≤ 1 by omega⟩


private theorem room_for_three {q r} (X : ShenMinimumOrder.Source q r) (hq : 2 ≤ q)
    (hr : 6 ≤ r) (critical : X.V.card ≤ q * r) : 3*(q+1) < X.V.card := by
  by_cases small : q ≤ 3
  · have bound := BRsGen.digon_bound (X.free.mono_bound hq) X.degree X.nonempty
    omega
  have qr : q ≤ r := by
    by_contra! smallDegree
    exact critical.not_gt (LeanCH.Results.above_diagonal_all smallDegree.le X.D X.V X.nonempty X.degree X.free)
  have big := LeanCH.Results.above_diagonal_all (le_refl q) X.D X.V X.nonempty
    (fun p hp => qr.trans (X.degree p hp)) X.free
  have prod := Nat.mul_le_mul_right q (show 4 ≤ q by omega)
  omega

private theorem two_quota {q r : ℕ} (hr : 2 ≤ r) : q*(r-2)+2*q=q*r := by
  rw [Nat.mul_comm 2 q, ← Nat.mul_add, Nat.sub_add_cancel hr]

/-- Half overlap pays for two units of degree whenever the order has the
indicated slack. This includes critical order itself at cutoffs three and four.
The complement is nonempty and all its starting labels have a triple return. -/
theorem pair_forces_triple {q r} (X : ShenMinimumOrder.Source q r) (hq : 2 ≤ q) (hr : 6 ≤ r)
    (critical : X.V.card ≤ q * r) (slack : 2 * X.V.card + q ≤ 2 * (q * r) + 4)
    (lower : BypassRepair.NoHost q (r - 1)) (lowerTwo : BypassRepair.NoHost q (r - 2))
    {M} (C : Cycle X.D X.V q M) :
    ∃ N, MarkedStep X.D X.V q (M,M) (N,M ∩ N) ∧ (X.V \ (M ∪ N)).Nonempty ∧
      ∀ z ∈ X.V \ (M ∪ N), ∃ y ∈ X.V \ (M ∪ N), ∃ h ≤ q,
        Walk X.D (X.V \ (M ∪ N)) z y h ∧ 3 ≤ (outN X.D (M ∪ N) y).card := by
  obtain ⟨N,edge⟩ := marked_successor X hq (by omega) critical lower C (Subset.rfl : M ⊆ M)
  have sub : M ∪ N ⊆ X.V := union_subset C.sub edge.cycle.sub
  have tally := card_union_add_card_inter M N
  have half := edge.half
  change 2*(M ∩ N).card ≤ M.card at half
  rw [C.size,edge.cycle.size] at tally
  rw [C.size] at half
  have total := card_sdiff_add_card_eq_card sub
  have quota := two_quota (q:=q) (show 2 ≤ r by omega)
  have other := room_for_three X hq hr critical
  refine ⟨N,edge,sdiff_nonempty_of_card_lt_card (by omega),?_⟩
  intro z hz
  exact reach_return_row (d:=r-2) (t:=2) X.free (fun x hx => by
    simpa only [Nat.sub_add_cancel (show 2 ≤ r by omega)] using X.degree x hx) sub (by omega) lowerTwo hz

/-- From an arbitrary native cycle, either a specific row blocks the next
protected replacement, or three named cycles enclose a bank of size at least
2q. Every exterior vertex then reaches a row with three heads in that bank. -/
theorem two_exchanges {q r} (X : ShenMinimumOrder.Source q r) (hq : 2 ≤ q) (hr : 6 ≤ r)
    (critical : X.V.card ≤ q * r) (lower : BypassRepair.NoHost q (r - 1))
    (lowerTwo : BypassRepair.NoHost q (r - 2)) {M} (C : Cycle X.D X.V q M) :
    ∃ N, MarkedStep X.D X.V q (M,M) (N,M ∩ N) ∧
      let B := M ∪ N
      ((∃ p ∈ X.V \ B, (outN X.D (X.V \ B) p).card < r-1 ∧
        (fundedHeads X.D N (X.V \ B) (r-1) p).card ≤ 1) ∨
      ∃ K, MarkedStep X.D X.V q (N,N) (K,N ∩ K) ∧ K ⊆ N ∪ (X.V \ B) ∧
        2*q ≤ (B ∪ K).card ∧ (X.V \ (B ∪ K)).Nonempty ∧ ∀ z ∈ X.V \ (B ∪ K),
          ∃ y ∈ X.V \ (B ∪ K), ∃ h ≤ q, Walk X.D (X.V \ (B ∪ K)) z y h ∧
            3 ≤ (outN X.D (B ∪ K) y).card) := by
  classical
  obtain ⟨N,edge⟩ := marked_successor X hq (by omega) critical lower C (Subset.rfl : M ⊆ M)
  refine ⟨N,edge,?_⟩
  let B := M ∪ N
  have bv : B ⊆ X.V := union_subset C.sub edge.cycle.sub
  have other := room_for_three X hq hr critical
  have tally := card_union_add_card_inter M N
  have half := edge.half
  change 2*(M ∩ N).card ≤ M.card at half
  rw [C.size,edge.cycle.size] at tally
  rw [C.size] at half
  have live : (X.V \ B).Nonempty := sdiff_nonempty_of_card_lt_card (by dsimp [B]; omega)
  have left := card_sdiff_add_card_eq_card bv
  have mul1 : q*(r-1)+q=q*r := by rw [← Nat.mul_succ]; congr 1; omega
  have room : (X.V \ B).card ≤ q*(r-1) := by dsimp [B] at left ⊢; omega
  rcases protected_growth (by omega : 1 ≤ q) X.free edge.cycle (B := B) subset_union_right live room lower with fail | grow
  · exact Or.inl fail
  right
  obtain ⟨K,cK,near,fresh,ek⟩ := grow
  have av : B ∪ K ⊆ X.V := union_subset bv cK.sub
  have add : (K \ B).card + B.card = (B ∪ K).card := by
    have h := card_sdiff_add_card_eq_card (subset_union_left : B ⊆ B ∪ K)
    simpa only [union_sdiff_left] using h
  have mass : 2*q ≤ (B ∪ K).card := by change B.card+_=_ at tally; omega
  have capK := card_union_le B K
  rw [cK.size] at capK
  have proper : (X.V \ (B ∪ K)).Nonempty := sdiff_nonempty_of_card_lt_card (by change B.card+_=_ at tally; omega)
  refine ⟨K,ek,near,mass,proper,?_⟩
  have balance := card_sdiff_add_card_eq_card av
  have mul2 := two_quota (q:=q) (show 2 ≤ r by omega)
  have capU : (X.V \ (B ∪ K)).card ≤ q*(r-2) := by omega
  intro z hz
  exact reach_return_row (d:=r-2) (t:=2) X.free (fun x hx => by
    simpa only [Nat.sub_add_cancel (show 2 ≤ r by omega)] using X.degree x hx) av capU lowerTwo hz


private theorem common_head_bound {D V q M N T y} (C : Cycle D V q M) (F : Cycle D V q N)
    (ym : y ∈ M ∩ N) (sub : T ⊆ M ∪ N) : (outN D T y).card ≤ 2 := by
  have le : (outN D T y).card ≤ (outN D (M ∪ N) y).card :=
    card_le_card fun x hx => mem_outN.mpr ⟨sub (mem_outN.mp hx).1,(mem_outN.mp hx).2⟩
  rw [BR45.outN_union] at le
  have sum := card_union_le (outN D M y) (outN D N y)
  rw [C.heads y (mem_inter.mp ym).1,F.heads y (mem_inter.mp ym).2] at sum
  omega

/-- Keep selected common vertices of two cycles when lowering the degree by two.
A common vertex has at most two heads in the union, so the row forced to send
three heads into the deleted set really is outside both cycles. -/
theorem retained_returns {D V q r} (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card) (hr : 2 ≤ r)
    (lower : BypassRepair.NoHost q (r - 2)) {M N A : Finset ℕ} (C : Cycle D V q M)
    (F : Cycle D V q N) (keep : A ⊆ M ∩ N)
    (pay : V.card + (M ∩ N).card + A.card ≤ q * r + 2) :
    let T := (M ∪ N) \ A
    ∀ z ∈ V \ T, ∃ y ∈ V \ (M ∪ N), ∃ h ≤ q,
      Walk D (V \ T) z y h ∧ 3 ≤ (outN D T y).card := by
  intro T z zv
  have bv := union_subset C.sub F.sub
  have tv : T ⊆ V := sdiff_subset.trans bv
  have ab : A ⊆ M ∪ N := keep.trans (inter_subset_left.trans subset_union_left)
  have bsize := card_union_add_card_inter M N
  rw [C.size,F.size] at bsize
  have cut := card_sdiff_add_card_eq_card ab
  change T.card + A.card = _ at cut
  have rest := card_sdiff_add_card_eq_card tv
  have quota := two_quota (q := q) hr
  obtain ⟨y,yv,h,le,path,three⟩ := reach_return_row (d:=r-2) (t:=2) free
    (fun x hx => by simpa only [Nat.sub_add_cancel hr] using degree x hx) tv (by omega) lower zv
  have off : y ∉ M ∪ N := by
    intro yb
    have ya : y ∈ A := by
      by_contra miss
      exact (mem_sdiff.mp yv).2 (mem_sdiff.mpr ⟨yb,miss⟩)
    exact (common_head_bound C F (keep ya) (show T ⊆ M ∪ N from sdiff_subset)).not_gt three
  exact ⟨y,mem_sdiff.mpr ⟨(mem_sdiff.mp yv).1,off⟩,h,le,path,three⟩

/-- If the cycles meet only at a, the entire critical order is affordable
with a retained. From a itself the walk enters the exterior immediately;
its three return labels all differ from a. -/
theorem single_anchor {D V q r} (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card) (hr : 2 ≤ r)
    (critical : V.card ≤ q * r) (lower : BypassRepair.NoHost q (r - 2))
    {M N : Finset ℕ} {a} (C : Cycle D V q M) (F : Cycle D V q N)
    (single : M ∩ N = {a}) :
    ∃ y ∈ V \ (M ∪ N), ∃ h, 1 ≤ h ∧ h ≤ q ∧ Walk D (V \ (M ∪ N)) a y h ∧
      3 ≤ (outN D ((M ∪ N) \ {a}) y).card := by
  have ai : a ∈ M ∩ N := single ▸ mem_singleton_self _
  have av := C.sub (mem_inter.mp ai).1
  let U := V \ ((M ∪ N) \ {a})
  have start : a ∈ U := mem_sdiff.mpr ⟨av, fun h => (mem_sdiff.mp h).2 (mem_singleton_self _)⟩
  obtain ⟨y,yv,h,le,w,three⟩ := retained_returns free degree hr lower C F (A:={a})
    (by rw [single]) (by rw [single,card_singleton]; omega) a start
  have w' : Walk D U a y h := w
  rcases DeleteRepair.split_or_avoid {a} w' with clean | ⟨x,xa,i,j,pos,sum,loop,_⟩
  · have sub : U \ {a} ⊆ V \ (M ∪ N) := by
      intro v hv
      obtain ⟨vu,va⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp vu).1,fun vb => (mem_sdiff.mp vu).2 (mem_sdiff.mpr ⟨vb,va⟩)⟩
    have positive : 0 < h := by
      by_contra! zero
      obtain rfl : h=0 := by omega
      cases w'
      exact (mem_sdiff.mp yv).2 (mem_union_left _ (mem_inter.mp ai).1)
    exact ⟨y,yv,h,positive,le,clean.mono sub,three⟩
  · obtain rfl := mem_singleton.mp xa
    exact False.elim (free _ _ pos (by omega) (loop.mono (show U ⊆ V from sdiff_subset)))


/-- On any original graph up to two degrees below the diagonal, a single-anchor
pair with at most two private targets per exterior row forces order above qr. -/
theorem anchored_order {D V q r} (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hr : 2 ≤ r) (range : r ≤ q + 2) {M N : Finset ℕ} {a} (C : Cycle D V q M) (F : Cycle D V q N)
    (single : M ∩ N = {a}) (cap : ∀ y ∈ V \ (M ∪ N), (outN D ((M ∪ N) \ {a}) y).card ≤ 2) :
    q*r < V.card := by
  by_contra! critical
  have lower : BypassRepair.NoHost q (r-2) := by
    intro E W live small safe quotas
    exact small.not_gt (LeanCH.Results.above_diagonal_all (by omega : r-2 ≤ q) E W live quotas safe)
  obtain ⟨y,yv,_,_,_,_,many⟩ := single_anchor free degree hr critical lower C F single
  exact (cap y yv).not_gt many


/-- When all exterior rows have at most two targets in the private parts,
keep the common vertices and delete the private parts. The child uses the
original induced arcs, costs two units of degree and carries the enumeration
back to the original vertex labels. -/
theorem private_arm_child (p : CHRuleCatalog.Input) {D V M N} (hr : 3 ≤ p.s)
    (hq : 1 ≤ CHRuleCatalog.cutoff p) (free : QFree D V (CHRuleCatalog.cutoff p))
    (degree : ∀ y ∈ V, p.s ≤ (outN D V y).card)
    (C : Cycle D V (CHRuleCatalog.cutoff p) M) (F : Cycle D V (CHRuleCatalog.cutoff p) N)
    (common : (M ∩ N).Nonempty)
    (budget : V.card + 2 * (M ∩ N).card ≤ CHRuleCatalog.cutoff p * p.s + 2)
    (cap : ∀ y ∈ V \ (M ∪ N), (outN D ((M ∪ N) \ (M ∩ N)) y).card ≤ 2) :
    let W := V \ ((M ∪ N) \ (M ∩ N))
    ∃ c : CHRuleCatalog.Input, CHRuleCatalog.Child p c ∧ c.s+2=p.s ∧ c.n=W.card ∧
      c.n+2*(CHRuleCatalog.cutoff p+1)=V.card+2*(M ∩ N).card ∧ CHRuleCatalog.cutoff c ≤ CHRuleCatalog.cutoff p ∧
      ∃ e : ℕ → ℕ, (∀ i<c.n, e i ∈ W) ∧ (∀ x ∈ W, ∃ i<c.n, e i=x) ∧
        (∀ i<c.n, ∀ j<c.n, e i=e j → i=j) ∧ ∀ i<c.n, ∀ j<c.n, c.D i j=D (e i) (e j) := by
  intro W
  let T := (M ∪ N) \ (M ∩ N)
  have tv : T ⊆ V := sdiff_subset.trans (union_subset C.sub F.sub)
  have commonSub : M ∩ N ⊆ M ∪ N := inter_subset_left.trans subset_union_left
  obtain ⟨a,ai⟩ := common
  have live : W.Nonempty := ⟨a,mem_sdiff.mpr ⟨C.sub (mem_inter.mp ai).1,fun h => (mem_sdiff.mp h).2 ai⟩⟩
  have full := card_union_add_card_inter M N
  rw [C.size,F.size] at full
  have cut := card_sdiff_add_card_eq_card commonSub
  change T.card + (M ∩ N).card = _ at cut
  have count := card_sdiff_add_card_eq_card tv
  change W.card + T.card = _ at count
  have quota := two_quota (q := CHRuleCatalog.cutoff p) (show 2 ≤ p.s by omega)
  have pay : W.card ≤ CHRuleCatalog.cutoff p*(p.s-2) := by omega
  have funded (y) (yw : y ∈ W) : p.s-2 ≤ (outN D W y).card := by
    have yv := (mem_sdiff.mp yw).1
    have lost : (outN D T y).card ≤ 2 := by
      by_cases inside : y ∈ M ∪ N
      · have both : y ∈ M ∩ N := by
          by_contra miss
          exact (mem_sdiff.mp yw).2 (mem_sdiff.mpr ⟨inside,miss⟩)
        exact common_head_bound C F both sdiff_subset
      · exact cap y (mem_sdiff.mpr ⟨yv,inside⟩)
    have split := degree_split (D := D) tv y
    change (outN D W y).card + _ = _ at split
    have dy := degree y yv
    omega
  obtain ⟨c,e,edge,deg,ord,limit,into,onto,inj,arcs⟩ :=
    BypassDegreeDescent.host_child p (by omega : 0<p.s-2) hq live pay (free.mono_set sdiff_subset) funded
  exact ⟨c,edge,by omega,ord,by omega,limit,e,into,onto,inj,arcs⟩

/-- info: 'LeanCH.BR.FanRing.CycleSplice.private_arm_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms private_arm_child

/-- info: 'LeanCH.BR.FanRing.CycleSplice.anchored_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_order

/-- info: 'LeanCH.BR.FanRing.CycleSplice.single_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_anchor

/-- info: 'LeanCH.BR.FanRing.CycleSplice.pair_forces_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_forces_triple
/-- info: 'LeanCH.BR.FanRing.CycleSplice.two_exchanges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_exchanges

/-- info: 'LeanCH.BR.FanRing.CycleSplice.successive_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successive_halving
/-- info: 'LeanCH.BR.FanRing.CycleSplice.host_or_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms host_or_splice

end LeanCH.BR.FanRing.CycleSplice
