import checkpoints.triangle_arbitrary_20261202.cofinal.VoltageCompression
import checkpoints.triangle_arbitrary_20261202.deletion.NearRegular

namespace LeanCH.BR.VoltageCompression
open Finset BRq2 BRq3 GraphCover LexPower NearRegular

/-- Four terminals that can each reach all three others in two steps obstruct
every nontrivial cyclic cover with the proposed threefold girth target. -/
theorem four_terminals {D : CH.Digraph} {V S : Finset ℕ} (sub : S⊆V) (four : S.card=4)
    (reach : ∀a∈S,∀b∈S,a≠b → Walk D V a b 2) (M : ℕ) (two : 2≤M) :
    ¬ Windable D V M 3 := by
  intro wind
  let E : CH.Digraph := fun a b => decide (a≠b)
  have live : S.Nonempty := card_pos.mp (by omega)
  have degree (a : ℕ) (ha : a∈S) : 3≤(outN E S a).card := by
    have equal : outN E S a=S.erase a := by ext b; simp [outN,E,ne_comm, and_comm]
    rw [equal,card_erase_of_mem ha,four]
  have paths (a : ℕ) (ha : a∈S) (b : ℕ) (hb : b∈outN E S a) :=
    reach a ha b (mem_outN.mp hb).1 (of_decide_eq_true (mem_outN.mp hb).2)
  have bad := compressed_order (q:=3) (k:=2) (by omega) (by decide) live sub degree
    (fun a ha b hb => ⟨2,by decide,le_rfl,paths a ha b hb⟩) wind
    (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))
  rw [four] at bad
  omega

/-- The four labels 0 through 3 and four intermediate labels 4 through 7
form an orientation of the complete bipartite graph with two heads per row.
Both orientations have degree two. -/
def blockHeads : ℕ → Finset ℕ
  | 0 => {4,5}
  | 1 => {5,6}
  | 2 => {6,7}
  | 3 => {7,4}
  | 4 => {1,2}
  | 5 => {2,3}
  | 6 => {3,0}
  | 7 => {0,1}
  | _ => ∅

def octagon : CH.Digraph := fun a b => decide (b∈blockHeads a)

theorem oct_safe : QFree octagon (range 8) 3 := by
  have lo : ∀a : Fin 8, octagon a a=false := by decide
  have di : ∀a b : Fin 8, octagon a b=true → octagon b a=false := by decide
  have tr : ∀a b c : Fin 8, octagon a b=true → octagon b c=true → octagon c a=false := by decide
  intro a l pos cap walk
  rcases (show l=1 ∨ l=2 ∨ l=3 by omega) with rfl|rfl|rfl
  · cases walk with | step hb e tail =>
      cases tail
      exact Bool.noConfusion ((lo ⟨a,mem_range.mp hb⟩).symm.trans e)
  · cases walk with | step hb e tail =>
      cases tail with | step ha f final =>
        cases final
        exact Bool.noConfusion ((di ⟨a,mem_range.mp ha⟩ ⟨_,mem_range.mp hb⟩ e).symm.trans f)
  · cases walk with | step hb e tail =>
      cases tail with | step hc f tail' =>
        cases tail' with | step ha g final =>
          cases final
          exact Bool.noConfusion ((tr ⟨a,mem_range.mp ha⟩ ⟨_,mem_range.mp hb⟩
            ⟨_,mem_range.mp hc⟩ e f).symm.trans g)

theorem card_to_floor {D : CH.Digraph} {n d : ℕ}
    (floor : ∀a<n,d≤(outN D (range n) a).card) : CH.MinOutdegreeAtLeast D n d := by
  intro a ha
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (floor a ha)
  exact ⟨T.toList,by simpa using card,T.nodup_toList,fun b hb =>
    ⟨mem_range.mp (mem_outN.mp (sub (mem_toList.mp hb))).1,(mem_outN.mp (sub (mem_toList.mp hb))).2⟩⟩

private theorem product_regular {G H : CH.Digraph} {K m s e : ℕ} (mp : 0 < m)
    (loop : CH.Loopless G K) (outer : ∀a<K,(outN G (range K) a).card=s)
    (inner : ∀a < m,(outN H (range m) a).card=e) (a : ℕ) (ha : a<K*m) :
    (outN (product G H m) (range (K*m)) a).card=s*m+e := by
  have floor := product_degree mp loop (card_to_floor (fun x hx => (outer x hx).ge))
    (card_to_floor (fun x hx => (inner x hx).ge))
  have bound := product_row_upper (G:=G) (H:=H) (K:=K) (a:=a) mp
  rw [outer _ ((Nat.div_lt_iff_lt_mul mp).mpr ha),inner _ (Nat.mod_lt _ mp)] at bound
  exact bound.antisymm (Compose.FloorSix.out_card floor ha)

/-- Arbitrarily high, exactly regular, triangle-free graphs at order 3r+2
admit no successful M-sheet cyclic winding, for every M≥2. -/
theorem two_above_boundary (t : ℕ) :
    ∃D : CH.Digraph, let r := 8*t+2; let n := 3*r+2
      QFree D (range n) 3 ∧ (∀a<n, (outN D (range n) a).card=r ∧ (parents D n a).card=r) ∧
      ∀M,2≤M → ¬ Windable D (range n) M 3 := by
  let G := ClosedNeighborhoodRepair.graph 3 t
  let K := 3*t+1
  let D := product G octagon 8
  have pop : 3*(8*t+2)+2=K*8 := by dsimp [K]; ring
  have sf : QFree G (range K) 3 := ClosedNeighborhoodRepair.free 3 t
  have lo : CH.Loopless G K := fun a ha => Bool.eq_false_iff.mpr (loopfree sf (by decide) (mem_range.mpr ha))
  have go (a : ℕ) (ha : a<K) : (outN G (range K) a).card=t := by
    rw [show outN G (range K) a=ClosedNeighborhoodRepair.heads 3 t a from
      ClosedNeighborhoodRepair.outN_heads (mem_range.mpr ha)]
    exact ClosedNeighborhoodRepair.heads_card (by decide) _
  have gi (a : ℕ) (ha : a<K) : (outN (fun x y => G y x) (range K) a).card=t :=
    circulant_parents (q:=3) (by decide) ha
  have oo : ∀ a : Fin 8, (outN octagon (range 8) a).card=2 := by decide
  have oi : ∀ a : Fin 8, (outN (fun x y => octagon y x) (range 8) a).card=2 := by decide
  refine ⟨D,?_⟩
  dsimp only
  rw [pop]
  refine ⟨product_free (by decide) sf oct_safe,?_,?_⟩
  · intro a ha
    have out := product_regular (m:=8) (by decide) lo go (fun x hx => oo ⟨x,hx⟩) a ha
    have rin := product_regular (G:=fun x y => G y x) (m:=8) (by decide) lo gi (fun x hx => oi ⟨x,hx⟩) a ha
    have rev : (fun x y => D y x)=product (fun x y => G y x) (fun x y => octagon y x) 8 := by
      funext x y
      by_cases same : x/8=y/8
      · simp only [D,product,ite_eq_left same,ite_eq_left same.symm]
      · simp only [D,product,ite_eq_right same,ite_eq_right (Ne.symm same)]
    change _ ∧ (outN (fun x y => D y x) (range (K*8)) a).card=_
    rw [rev]
    exact ⟨by simpa only [Nat.mul_comm t] using out,by simpa only [Nat.mul_comm t] using rin⟩
  · intro M hM
    have total : 8≤K*8 := by dsimp [K]; omega
    have eq (x y : ℕ) (hx : x<8) (hy : y<8) : D x y=octagon x y := by
      simp [D,product,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
    have routes : ∀a b : Fin 4, a≠b → ∃c : Fin 8, octagon a c=true ∧ octagon c b=true := by decide
    apply four_terminals (S:=range 4) (range_mono (by omega)) (card_range 4) _ M hM
    intro a ha b hb ne
    have ab := mem_range.mp ha
    have bb := mem_range.mp hb
    obtain ⟨c,ac,cb⟩ := routes ⟨a,ab⟩ ⟨b,bb⟩ (fun h => ne (congrArg Fin.val h))
    exact .step (mem_range.mpr (c.isLt.trans_le total)) (by rw [eq _ _ (by omega) c.isLt]; exact ac)
      (.step (mem_range.mpr (by omega)) (by rw [eq _ _ c.isLt (by omega)]; exact cb) (.refl _))

end LeanCH.BR.VoltageCompression

/-- info: 'LeanCH.BR.VoltageCompression.two_above_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.VoltageCompression.two_above_boundary
