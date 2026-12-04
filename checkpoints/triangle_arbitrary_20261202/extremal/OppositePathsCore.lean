import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.TriangleExtremal.OppositePaths
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} [DecidableRel A] {d : ℕ}

omit [Fintype V] in
private theorem split_inter (S K A : Finset V) (sub : A⊆K) :
    (S∩A).card+(S∩(K\A)).card=(S∩K).card := by
  have e : S∩(K\A)=(S∩K)\A := by ext x; simp [and_assoc]
  have f : (S∩K)∩A=S∩A := by ext x; simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,sub h.2⟩,h.2⟩⟩
  have eq:=card_sdiff_add_card_inter (S∩K) A
  rw [f,←e] at eq
  omega

private theorem root_parts {adj : V → V → Prop} [DecidableRel adj] (lo : ∀ u, ¬adj u u) (di : ∀ u v, adj u v → ¬adj v u) (y : V) (S : Finset V) :
    (S∩outN adj y).card+(S∩neutral adj y).card+(S∩inN adj y).card+(if y∈S then 1 else 0)=S.card := by
  have py : inN adj y ⊆ univ.erase y := by
    intro x hx; exact mem_erase.mpr ⟨by rintro rfl; exact lo _ ((mem_inN ..).mp hx),mem_univ _⟩
  have eq:=split_inter S (univ.erase y) (inN adj y) py
  have eq' := split_inter S (available adj y) (outN adj y) (rows_available di y)
  have inter : S∩univ.erase y=S.erase y := by ext x; simp [and_comm]
  rw [inter] at eq
  change (S∩inN adj y).card+(S∩available adj y).card=(S.erase y).card at eq
  change (S∩outN adj y).card+(S∩neutral adj y).card=(S∩available adj y).card at eq'
  by_cases member : y∈S
  · rw [card_erase_of_mem member] at eq; simp only [ite_eq_left member]; have := card_pos.mpr ⟨y,member⟩; omega
  · rw [erase_eq_of_notMem member] at eq; simp only [ite_eq_right member]; omega

/-- The intermediate vertices on two-step paths from u to v. -/
def via (A : V → V → Prop) [DecidableRel A] (u v : V) := outN A u ∩ inN A v

/-- Common parents are counted on the same pair as its two directional path counts. -/
def joint (A : V → V → Prop) [DecidableRel A] (u v : V) := inN A u ∩ inN A v

/-- Every two-step path from a root either closes a transitive triple or
ends at a neutral vertex. The first class uses at most one internal arc
per unordered pair in the outgoing row. -/
theorem neutral_path_mass (g : RowReplacement.Regular A d) (u : V) :
    d*(d+1)+(∑ a∈outN A u,(outN A u∩neutral A a).card) =
      2*∑ v∈neutral A u, (via A u v).card := by
  let R := outN A u
  let Z := neutral A u
  have size : R.card=d := g.degree u
  have parts (a : V) (ha : a∈R) : (outN A a∩R).card+(outN A a∩Z).card=d := by
    have h := split_inter (outN A a) (available A u) R (rows_available g.digon u)
    change (outN A a∩R).card+(outN A a∩Z).card=(outN A a∩available A u).card at h
    rwa [inter_eq_left.mpr (row_heads_available g.digon g.triangle u ha),g.degree] at h
  have total := sum_congr (s₁:=R) rfl parts
  simp only [sum_add_distrib,sum_const,smul_eq_mul,size] at total
  have pairs (a : V) (ha : a∈R) :
      (outN A a∩R).card+(R∩neutral A a).card+(inN A a∩R).card+1=d := by
    have h := root_parts (fun x e => g.digon x x e e) g.digon a R
    rwa [ite_eq_left ha,inter_comm R (outN A a),inter_comm R (inN A a),size] at h
  have oriented := sum_congr (s₁:=R) rfl pairs
  simp only [sum_add_distrib,sum_const,smul_eq_mul,size,Nat.mul_one] at oriented
  rw [←double_count A R R] at oriented
  have count : (∑ a∈R,(outN A a∩Z).card)=∑ v∈Z,(via A u v).card := by
    rw [double_count]
    exact sum_congr rfl (fun v _ => congrArg card (inter_comm (inN A v) R))
  change d*(d+1)+(∑ a∈R,(R∩neutral A a).card)=2*∑ v∈Z,(via A u v).card
  rw [←count]
  nlinarith only [total,oriented]

private theorem joint_mass :
    (∑ u, ∑ a∈outN A u,(outN A u∩neutral A a).card)=
      ∑ a, ∑ v∈neutral A a,(joint A a v).card := by
  have trans (f : V → V → ℕ) :
      (∑ u, ∑ a∈outN A u,f u a)=∑ a, ∑ u∈inN A a,f u a := by
    simp only [outN,inN,sum_filter]
    exact sum_comm
  rw [trans]
  apply sum_congr rfl
  intro a _
  rw [double_count]
  exact sum_congr rfl (fun v _ => congrArg card (inter_comm (inN A v) (inN A a)))

private theorem swap_mass :
    (∑ u, ∑ v∈neutral A u,(via A v u).card)=∑ u, ∑ v∈neutral A u,(via A u v).card := by
  classical
  have symm (u v : V) : v∈neutral A u ↔ u∈neutral A v := by
    simp only [RowReplacement.neutral_iff,ne_comm]; tauto
  have expansion (S : Finset V) (f : V → ℕ) :
      (∑ z∈S,f z)=∑ z, if z∈S then f z else 0 := by rw [←sum_filter]; simp
  calc
    _ = ∑ u, ∑ v, if v∈neutral A u then (via A v u).card else 0 :=
      sum_congr rfl (fun _ _ => expansion ..)
    _ = ∑ v, ∑ u, if v∈neutral A u then (via A v u).card else 0 := sum_comm
    _ = _ := sum_congr rfl (fun v _ => by
      rw [expansion (neutral A v)]
      exact sum_congr rfl (fun u _ => by
        by_cases h : v∈neutral A u
        · simp [h,(symm u v).mp h]
        · have other : u∉neutral A v := fun e => h ((symm u v).mpr e)
          rw [ite_eq_right h,ite_eq_right other]))

/-- A common cap k on the total of both directional path counts at every
neutral pair forces a quantitative order bound. -/
theorem order_of_pair_cap [Nonempty V] (g : RowReplacement.Regular A d) {k : ℕ}
    (cap : ∀ u, ∀ v∈neutral A u, (via A u v).card+(via A v u).card≤k+(joint A u v).card) :
    d*(d+1)≤k*(Fintype.card V-1-2*d) := by
  let n := Fintype.card V
  have np : 0<n := Fintype.card_pos
  have row (u : V) : 1+d+(inN A u).card+(neutral A u).card=n := by
    obtain ⟨left,right⟩ := partition_sizes (fun x h => g.digon x x h h) g.digon u
    rw [g.degree] at left
    dsimp [n]; omega
  have all := sum_congr (s₁:=(univ : Finset V)) rfl (fun u _ => row u)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,total_indegree A d g.degree,Nat.mul_one] at all
  change n+n*d+n*d+(∑ u,(neutral A u).card)=n*n at all
  have fits : 1+2*d≤n := by
    have h : n*(1+2*d)≤n*n := by
      rw [show n*(1+2*d)=n+n*d+n*d by ring]
      omega
    exact Nat.le_of_mul_le_mul_left h np
  have slots : (∑ u,(neutral A u).card)=n*(n-1-2*d) := by
    have h := congrArg (fun t => n*t) (show (n-1-2*d)+(1+2*d)=n by omega)
    change n*((n-1-2*d)+(1+2*d))=n*n at h
    nlinarith only [all,h]
  have load (u : V) :
      (∑ v∈neutral A u,(via A u v).card)+(∑ v∈neutral A u,(via A v u).card)≤
        (neutral A u).card*k+∑ v∈neutral A u,(joint A u v).card := by
    have h := sum_le_sum (s:=neutral A u) (fun v hv => cap u v hv)
    simpa only [sum_add_distrib,sum_const,smul_eq_mul] using h
  have top := sum_le_sum (s:=(univ : Finset V)) (fun u _ => load u)
  simp only [sum_add_distrib,swap_mass,←sum_mul,slots] at top
  have low := sum_congr (s₁:=(univ : Finset V)) rfl (fun u _ => neutral_path_mass g u)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,←mul_sum,joint_mass] at low
  change n*(d*(d+1))+_= _ at low
  exact Nat.le_of_mul_le_mul_left (show n*(d*(d+1))≤n*(k*(n-1-2*d)) by nlinarith only [low,top]) np

/-- At the one-below order a single neutral pair carries at least d+4
two-step paths in the two directions combined. -/
theorem large_opposite_pair [Nonempty V] (g : RowReplacement.Regular A d)
    (order : Fintype.card V+1=3*d) :
    ∃ u v, v∈neutral A u ∧ d+4+(joint A u v).card≤(via A u v).card+(via A v u).card := by
  by_contra! bad
  have cap := order_of_pair_cap g (k:=d+3) (fun u v hv => by have := bad u v hv; omega)
  have np := Fintype.card_pos (α:=V)
  have dd : 0<d := by omega
  have rest : Fintype.card V-1-2*d=d-2 := by omega
  rw [rest] at cap
  by_cases two : 2≤d
  · obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le two
    rw [eq] at cap
    simp only [Nat.add_sub_cancel_left] at cap
    nlinarith only [cap]
  · have : d=1 := by omega
    simp [this] at cap

/-- Two-step paths in opposite directions have disjoint intermediate
sets. More strongly, every cross pair of intermediates is nonadjacent. -/
theorem opposite_cross_neutral (g : RowReplacement.Regular A d) {u v a b : V}
    (ap : a∈via A u v) (bp : b∈via A v u) : b∈neutral A a := by
  obtain ⟨ua,av⟩ := mem_inter.mp ap
  obtain ⟨vb,bu⟩ := mem_inter.mp bp
  have e₁ := (mem_outN ..).mp ua
  have e₂ := (mem_inN ..).mp av
  have e₃ := (mem_outN ..).mp vb
  have e₄ := (mem_inN ..).mp bu
  exact (RowReplacement.neutral_iff ..).mpr ⟨by rintro rfl; exact g.digon _ _ e₃ e₂,
    g.triangle _ _ _ e₂ e₃,g.triangle _ _ _ e₄ e₁⟩

/-- All four-cycle intermediates and all shared heads are counted at the
original two anchors. At the heavy pair the shared-head count can spend
at most half the degree left after its common parents are counted. -/
theorem rectangle_budget [Nonempty V] (g : RowReplacement.Regular A d)
    (order : Fintype.card V+1=3*d) :
    ∃ u v, v∈neutral A u ∧
      d+4+(joint A u v).card≤(via A u v).card+(via A v u).card ∧
      2*(outN A u∩outN A v).card+(joint A u v).card+4≤d ∧
      4+(joint A u v).card≤(via A u v).card ∧ 4+(joint A u v).card≤(via A v u).card ∧
      ∀ a∈via A u v, ∀ b∈via A v u, b∈neutral A a := by
  obtain ⟨u,v,z,many⟩ := large_opposite_pair g order
  have cap (x y : V) :
      (via A x y).card+(outN A x∩outN A y).card≤d := by
    have dis : Disjoint (via A x y) (outN A x∩outN A y) := disjoint_left.mpr (by
      intro b hb hb'
      exact g.digon _ _ ((mem_inN ..).mp (mem_inter.mp hb).2) ((mem_outN ..).mp (mem_inter.mp hb').2))
    have cut := card_le_card (union_subset (show via A x y⊆outN A x from inter_subset_left)
      (show outN A x∩outN A y⊆outN A x from inter_subset_left))
    rwa [card_union_of_disjoint dis,g.degree] at cut
  have left := cap u v
  have right := cap v u
  rw [inter_comm (outN A v)] at right
  exact ⟨u,v,z,many,by omega,by omega,by omega,fun _ ap _ bp => opposite_cross_neutral g ap bp⟩

end CH.TriangleExtremal.OppositePaths

/-- info: 'CH.TriangleExtremal.OppositePaths.large_opposite_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleExtremal.OppositePaths.large_opposite_pair

/-- info: 'CH.TriangleExtremal.OppositePaths.rectangle_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleExtremal.OppositePaths.rectangle_budget
