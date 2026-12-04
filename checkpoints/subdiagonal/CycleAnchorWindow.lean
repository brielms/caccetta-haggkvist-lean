import checkpoints.subdiagonal.CycleSpliceDescent
import checkpoints.shen_extension.CycleSquareTensor

namespace LeanCH.BR.FanRing.CycleSplice
open Finset BRq2 BRq3 ShenCycleSuccessor

/-- More than half the vertices of an induced directed cycle contain a consecutive pair. -/
private theorem consecutive {D V M q} (C : Cycle D V q M) {H : Finset ℕ}
    (sub : H ⊆ M) (many : M.card < 2*H.card) : ∃ j ∈ H, ∃ a ∈ H, D j a = true := by
  classical
  have heads (x) (hx : x ∈ H) : (outN D M x).Nonempty :=
    card_pos.mp (by rw [C.heads x (sub hx)]; decide)
  let f (x : ℕ) := if h : x ∈ H then (heads x h).choose else x
  have spec (x) (hx : x ∈ H) : f x ∈ outN D M x := by simpa [f,hx] using (heads x hx).choose_spec
  have inj : Set.InjOn f H := by
    intro x hx y hy eq
    have ex := mem_outN.mp (spec x hx)
    have ey := mem_outN.mp (spec y hy)
    exact card_le_one.mp (C.incoming (f x) ex.1).le _
      (mem_filter.mpr ⟨sub hx,ex.2⟩) _ (mem_filter.mpr ⟨sub hy,eq ▸ ey.2⟩)
  by_contra! no
  have apart : Disjoint H (H.image f) := by
    apply disjoint_left.mpr
    rintro b bh hit
    obtain ⟨x,xh,rfl⟩ := mem_image.mp hit
    exact no x xh (f x) bh (mem_outN.mp (spec x xh)).2
  have covered : H ∪ H.image f ⊆ M := by
    apply union_subset sub
    intro b hit
    obtain ⟨x,xh,rfl⟩ := mem_image.mp hit
    exact (mem_outN.mp (spec x xh)).1
  have count := card_le_card covered
  rw [card_union_of_disjoint apart,card_image_of_injOn inj] at count
  omega

private theorem adjacent_port {D V M q p j a} (C : Cycle D V q M) (free : QFree D V q)
    (hq : 1 ≤ q) (jh : j ∈ outN D M p) (ah : a ∈ outN D M p) (ja : D j a = true) :
    ∃ j ∈ M, Port D M M 1 j p := by
  classical
  obtain ⟨jm,pj⟩ := mem_outN.mp jh
  obtain ⟨am,_⟩ := mem_outN.mp ah
  have ne : a ≠ j := by rintro rfl; exact loopfree free hq (C.sub jm) ja
  refine ⟨j,jm,pj,a,ah,ne,1,.step am ja (.refl _),?_⟩
  have sub : segment D M j 1 ∩ M ⊆ {j} := by
    intro x hx
    have hit := (mem_inter.mp hx).1
    change x ∈ M.filter _ at hit
    obtain ⟨_,h,lt,w⟩ := mem_filter.mp hit
    obtain rfl : h=0 := by omega
    cases w
    exact mem_singleton_self _
  simpa only [card_singleton] using card_le_card sub

def Anchored (D : CH.Digraph) (V M : Finset ℕ) (q : ℕ) : Prop :=
  ∃ N a, Cycle D V q N ∧ M ∩ N = {a} ∧
    ∃ z ∈ V \ M, ∃ p ∈ V \ M, D a z = true ∧ D p a = true ∧
      Walk D (V \ M) z p (q-1) ∧ z ∈ N ∧ p ∈ N

private theorem split_row {D : CH.Digraph} {V M : Finset ℕ} (sub : M ⊆ V) (p : ℕ) :
    (outN D V p).card = (outN D (V \ M) p).card + (outN D M p).card := by
  simpa only [sdiff_union_of_subset sub] using
    BR45.card_outN_union (D:=D) (disjoint_sdiff_self_left : Disjoint (V \ M) M) p

private theorem anchor_of_ports {D V M q r d} (C : Cycle D V q M) (hq : 1 ≤ q) (hr : 2 ≤ r)
    (free : QFree D V q) (degree : ∀ p ∈ V, r ≤ (outN D V p).card)
    (lower : BypassRepair.NoHost q d) (less : d < r) (room : V.card ≤ q*d+(q+1))
    (relays : ∀ p ∈ V \ M, (outN D (V \ M) p).card < d → ∃ j ∈ M, Port D M M 1 j p) :
    Anchored D V M q := by
  classical
  let U := V \ M
  have tally := card_sdiff_add_card_eq_card C.sub
  rw [C.size] at tally
  change U.card+_=V.card at tally
  have live : U.Nonempty := by
    obtain ⟨j,jm⟩ := card_pos.mp (show 0<M.card by rw [C.size]; omega)
    have pays := split_row (D:=D) C.sub j
    rw [C.heads j jm] at pays
    change _ = (outN D U j).card+1 at pays
    have dj := degree j (C.sub jm)
    exact (card_pos.mp (by omega : 0<(outN D U j).card)).mono outN_subset
  have fund (p) (pu : p ∈ U) (low : (outN D U p).card < d) :
      ∃ j ∈ M, Port D M M 1 j p ∧ d ≤ (outN D U j).card := by
    obtain ⟨j,jm,port⟩ := relays p pu low
    have pays := split_row (D:=D) C.sub j
    rw [C.heads j jm] at pays
    change _ = (outN D U j).card+1 at pays
    have dj := degree j (C.sub jm)
    exact ⟨j,jm,port,by omega⟩
  rcases host_or_splice hq free C (U:=U) Subset.rfl fund with ⟨E,safe,full⟩ | swap
  · exact False.elim (lower E U live (by omega) safe full)
  obtain ⟨N,cN,small,i,im,j,jm,z,zu,p,pu,k,_,_,iz,pj,_,iN,jN,pN,zN,w,outside,_,_⟩ := swap
  rw [inter_eq_left.mpr inter_subset_left] at small
  have ji : j = i := card_le_one.mp small _ (mem_inter.mpr ⟨jm,jN⟩) _ (mem_inter.mpr ⟨im,iN⟩)
  subst j
  have single : M ∩ N = {i} := eq_singleton_iff_unique_mem.mpr
    ⟨mem_inter.mpr ⟨im,iN⟩,fun _ h => card_le_one.mp small _ h _ (mem_inter.mpr ⟨im,iN⟩)⟩
  have length := card_sdiff_add_card_inter N M
  rw [inter_comm N M,single,card_singleton,cN.size,outside] at length
  exact ⟨N,i,cN,single,z,zu,p,pu,iz,pj,by simpa only [show k=q-1 by omega] using w,zN,pN⟩

/-- A deficient exterior row with no parent on M and no arc between any two of its cycle heads. -/
def SpacedHole (D : CH.Digraph) (V M : Finset ℕ) (q r d : ℕ) : Prop :=
  ∃ p ∈ V \ M, (outN D (V \ M) p).card < d ∧
      ShenKernelHead.parents D M p = ∅ ∧ r+1-d ≤ (outN D M p).card ∧
      2*(outN D M p).card ≤ q+1 ∧ ∀ a ∈ outN D M p, ∀ b ∈ outN D M p, D a b ≠ true

/-- At exact critical order the alternative to a single-anchor splice is an
actual deficient row missed by the entire cycle. Its heads on the cycle form
an independent set. A lower quota d retains its exact head-count deficit. -/
theorem anchor_or_hole {D V M q r d} (C : Cycle D V q M) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (free : QFree D V q) (degree : ∀ p ∈ V, r ≤ (outN D V p).card)
    (lower : BypassRepair.NoHost q d) (less : d < r) (room : V.card ≤ q*d+(q+1)) :
    Anchored D V M q ∨ SpacedHole D V M q r d := by
  classical
  by_cases all : ∀ p ∈ V \ M, (outN D (V \ M) p).card < d →
      ∃ a ∈ outN D M p, ∃ b ∈ outN D M p, D a b = true
  · left
    apply anchor_of_ports C (by omega) hr free degree lower less room
    intro p pu low
    obtain ⟨a,ha,b,hb,ab⟩ := all p pu low
    exact adjacent_port C free (by omega) ha hb ab
  right
  push Not at all
  obtain ⟨p,pu,low,spaced⟩ := all
  have dp := degree p (mem_sdiff.mp pu).1
  have split := split_row (D:=D) C.sub p
  have many : r+1-d ≤ (outN D M p).card := by omega
  have noEdge (a) (ha : a ∈ outN D M p) (b) (hb : b ∈ outN D M p) : D a b ≠ true := by
    simpa using spaced a ha b hb
  have few : 2*(outN D M p).card ≤ q+1 := by
    by_contra! big
    obtain ⟨a,ha,b,hb,ab⟩ := consecutive C (outN_subset : outN D M p ⊆ M) (C.size ▸ big)
    exact noEdge a ha b hb ab
  refine ⟨p,pu,low,?_,many,few,noEdge⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨xm,xp⟩ := mem_filter.mp hx
  have reverse : Cycle (fun u v => D v u) V q M := ⟨C.sub,C.size,C.incoming,C.heads⟩
  obtain ⟨a,u,_,sh,_,pair,_⟩ := Closure.CycleSquareTensor.replacement hq free.reverse reverse
    pu (show 2 ≤ (outN D M p).card by omega) xm xp
  change outN D M p = {a,u} at pair
  exact noEdge u (pair ▸ mem_insert_of_mem (mem_singleton_self _)) a (pair ▸ mem_insert_self ..) sh.before₁

/-- Spending a quota at which every deficient row has a strict majority of
cycle heads forces a single-anchor splice on the original graph. -/
theorem forced_anchor {D V M q r d} (C : Cycle D V q M) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (free : QFree D V q) (degree : ∀ p ∈ V, r ≤ (outN D V p).card)
    (lower : BypassRepair.NoHost q d) (less : d < r) (room : V.card ≤ q*d+(q+1))
    (majority : q+1 < 2*(r+1-d)) : Anchored D V M q := by
  rcases anchor_or_hole C hq hr free degree lower less room with win | ⟨_,_,_,_,many,few,_⟩
  · exact win
  · omega

/-- Both branches through the shared anchor are physical walks, as is the third return. -/
def ReturnedAnchor (D : CH.Digraph) (V M : Finset ℕ) (q : ℕ) : Prop :=
  ∃ N a, Cycle D V q N ∧ M ∩ N = {a} ∧
      (∃ z ∈ V \ M, ∃ p ∈ V \ M, D a z = true ∧ D p a = true ∧
        Walk D (V \ M) z p (q-1) ∧ z ∈ N ∧ p ∈ N) ∧
      ∃ y ∈ V \ (M ∪ N), ∃ h, 1 ≤ h ∧ h ≤ q ∧ Walk D (V \ (M ∪ N)) a y h ∧
        3 ≤ (outN D ((M ∪ N) \ {a}) y).card

/-- A single-anchor pair and its three private targets are both forced on the
same labels whenever the minimal source can spend half a cycle in degree. -/
theorem anchor_and_private_return {q r} (X : ShenMinimumOrder.Source q r) (hq : 2 ≤ q)
    (hr : 2 ≤ r) (below : q < r) (critical : X.V.card ≤ q*r)
    (room : X.V.card ≤ q*(r-(q+1)/2)+(q+1)) (lower : ∀ d, d<r → BypassRepair.NoHost q d)
    {M} (C : Cycle X.D X.V q M) :
    ReturnedAnchor X.D X.V M q := by
  let d := r-(q+1)/2
  have less : d < r := by dsimp [d]; omega
  obtain ⟨N,a,cN,one,route⟩ := forced_anchor C (by omega) hr X.free X.degree
    (lower d less) less room (by dsimp [d]; omega)
  exact ⟨N,a,cN,one,route,single_anchor X.free X.degree hr critical (lower (r-2) (by omega)) C cN one⟩


/-- At every critical order, the successor selected through the original
double ingress either supports the private three-head return or has a
deficient, entirely unparented exterior row with separated return targets. -/
theorem successor_fork {q r} (X : ShenMinimumOrder.Source q r) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (critical : X.V.card ≤ q*r) (lower : BypassRepair.NoHost q (r-1))
    (lowerTwo : BypassRepair.NoHost q (r-2)) {M N} (step : Step X M N) :
    ReturnedAnchor X.D X.V N q ∨ SpacedHole X.D X.V N q r (r-1) := by
  have prod : q*(r-1)+q=q*r := by rw [← Nat.mul_succ]; congr 1; omega
  have C := of_native_step step
  rcases anchor_or_hole C hq hr X.free X.degree lower (by omega) (by omega) with win | miss
  · obtain ⟨K,a,cK,one,branch⟩ := win
    exact Or.inl ⟨K,a,cK,one,branch,single_anchor X.free X.degree hr critical lowerTwo C cK one⟩
  · exact Or.inr miss

/-- Full CH reduces to the two obstructions on the actual successor of a
two-parent exterior vertex. The original exterior return is retained on that
same labelled vertex. The minimal child supplies both lower-degree laws. -/
theorem ch_of_successor_fork
    (resolve : ∀ p : CHRuleCatalog.Input, CHRuleCatalog.Bad p → BypassDegreeDescent.MinimalChild p →
      let q := CHRuleCatalog.cutoff p
      q < p.s → ∀ X : ShenMinimumOrder.Source q p.s, X.V.card ≤ p.n → OutEq p.s X.D X.V →
      ∀ M z N, Cycle X.D X.V q M → z ∈ X.V \ M → 2 ≤ (ShenKernelHead.parents X.D M z).card →
        Step X M N → z ∈ N →
        (∃ y ∈ X.V \ M, ∃ h ≤ q, Walk X.D (X.V \ M) z y h ∧ 2 ≤ (outN X.D M y).card) →
        (ReturnedAnchor X.D X.V N q ∨ SpacedHole X.D X.V N q p.s (p.s-1)) → False) :
    CH.CaccettaHaggkvistConjecture := by
  apply BypassDegreeDescent.from_root_minimal
  intro _ _ p _ bad _ _ lower least
  let q := CHRuleCatalog.cutoff p
  by_cases diag : p.s ≤ q
  · exact LeanCH.Results.ch_of_deg_le_ceilDiv p.D bad.order bad.degree_pos diag bad.loopless bad.degree
  exfalso
  have hq : 3 ≤ q := (CHRuleCatalog.remaining_from_run p bad).1
  have hr : 6 ≤ p.s := (CHRuleCatalog.remaining_from_run p bad).2.1
  have cap : p.n ≤ q*p.s := by
    have mod := Nat.mod_lt (p.n+p.s-1) bad.degree_pos
    have div := Nat.mod_add_div (p.n+p.s-1) p.s
    rw [Nat.mul_comm p.s] at div
    dsimp [q,CHRuleCatalog.cutoff,CH.ceilDiv]
    omega
  obtain ⟨X,order,regular,M,cM,_⟩ := from_candidate (qfree_of_noShort bad.loopless bad.missing)
    (fun u hu => Compose.FloorSix.out_card bad.degree (mem_range.mp hu)) ⟨0,mem_range.mpr bad.order⟩
    (by omega : 2 ≤ q) bad.degree_pos
  rw [card_range] at order
  obtain ⟨z,zv,parents,⟨N,step,zN⟩,route⟩ := source_excursion X (by omega) bad.degree_pos (order.trans cap) lower cM
  have two := ReachDescentCatalog.lower_quotas least (show 0<q by omega) (p.s-2) (by omega)
  exact resolve p bad least (lt_of_not_ge diag) X order regular M z N cM zv parents step zN route
    (successor_fork X (by omega) (by omega) (order.trans cap) lower two step)

/-- info: 'LeanCH.BR.FanRing.CycleSplice.ch_of_successor_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ch_of_successor_fork

/-- info: 'LeanCH.BR.FanRing.CycleSplice.anchor_or_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchor_or_hole
/-- info: 'LeanCH.BR.FanRing.CycleSplice.forced_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forced_anchor
/-- info: 'LeanCH.BR.FanRing.CycleSplice.anchor_and_private_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchor_and_private_return

end LeanCH.BR.FanRing.CycleSplice
