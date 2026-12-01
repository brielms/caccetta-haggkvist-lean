import checkpoints.shen_extension.ParentIntersection
import LeanCH.BR.BRWeightedCycleInterface

namespace LeanCH.BR.ExtDenseBinaryControl
open Finset BRq2 BRq3 BRsub ShenPrimeTransition ShenParentIntersection

abbrev V : Finset ℕ := range 15

def D (a b : ℕ) : Bool :=
  let t := (b + 15 - a % 15) % 15
  t == 1 || t == 2 || t == 4 || t == 8

private theorem bounded {a : ℕ} (ha : a ∈ V) : a < 15 := mem_range.mp ha

private theorem girth_check : ∀ a b c : Fin 15,
    D a a=false ∧ (D a b=true → D b a=false) ∧
    (D a b=true → D b c=true → D c a=false) := by decide

theorem free : QFree D V 3 := by
  intro a n hp hn w
  have av : a ∈ V := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ((Walk.unsnoc w).choose_spec).2.1
  let A : Fin 15 := ⟨a,bounded av⟩
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl | rfl | rfl
  · cases w with | step _ e p => cases p; exact Bool.noConfusion ((girth_check A A A).1.symm.trans e)
  · cases w with | step hb e p =>
      cases p with | step _ f t =>
        cases t
        exact Bool.noConfusion (((girth_check A ⟨_,bounded hb⟩ A).2.1 e).symm.trans f)
  · cases w with | step hb e p =>
      cases p with | step hc f t =>
        cases t with | step _ g z =>
          cases z
          exact Bool.noConfusion (((girth_check A ⟨_,bounded hb⟩ ⟨_,bounded hc⟩).2.2 e f).symm.trans g)

private theorem short_check : ∀ a b : Fin 15, a=b ∨ D a b=true ∨
    (∃ c : Fin 15, D a c=true ∧ D c b=true) ∨ D b a=true := by decide

theorem saturated : Sat 3 D V := by
  intro a av b bv no
  let A : Fin 15 := ⟨a,bounded av⟩
  let B : Fin 15 := ⟨b,bounded bv⟩
  rcases short_check A B with eq | e | ⟨c,f,g⟩ | h
  · have eq' : a=b := congrArg Fin.val eq
    subst b
    exact mem_ball.mpr ⟨av,0,by decide,.refl _⟩
  · exact mem_ball.mpr ⟨bv,1,by decide,.step bv e (.refl _)⟩
  · exact mem_ball.mpr ⟨bv,2,by decide,.step (mem_range.mpr c.isLt) f (.step bv g (.refl _))⟩
  exact (no h).elim

theorem separated : Separated D V V := by
  have h : ∀ a b : Fin 15, a ≠ b → ∃ c : Fin 15, D c b=true ∧ D c a=false := by decide
  intro b bv a av neq
  obtain ⟨c,h1,h2⟩ := h ⟨a,bounded av⟩ ⟨b,bounded bv⟩ (fun eq => neq (congrArg Fin.val eq))
  exact ⟨c,mem_range.mpr c.isLt,h1,h2⟩

theorem regular_and_overlap : ∀ a ∈ V, (outN D V a).card=4 ∧
    (outN (fun x y => D y x) V a).card=4 ∧
    ∀ b ∈ outN D V a, ((outN D V a) ∩ (outN D V b)).card=1 := by
  have h : ∀ a : Fin 15, (outN D V a).card=4 ∧ (outN (fun x y => D y x) V a).card=4 ∧
      ∀ b : Fin 15, D a b=true → ((outN D V a) ∩ (outN D V b)).card=1 := by decide
  intro a av
  let A : Fin 15 := ⟨a,bounded av⟩
  exact ⟨(h A).1,(h A).2.1,fun b bb => (h A).2.2 ⟨b,bounded (mem_outN.mp bb).1⟩ (mem_outN.mp bb).2⟩

private theorem reach (a b : Fin 15) : ∃ n, Walk D V a b n := by
  have h : ∀ i j : Fin 15, i=j ∨ D i j=true ∨ (∃ x : Fin 15, D i x=true ∧ D x j=true) ∨
      ∃ x y : Fin 15, D i x=true ∧ D x y=true ∧ D y j=true := by decide
  rcases h a b with rfl | e | ⟨x,e,f⟩ | ⟨x,y,e,f,g⟩
  · exact ⟨0,.refl _⟩
  · exact ⟨1,.step (mem_range.mpr b.isLt) e (.refl _)⟩
  · exact ⟨2,.step (mem_range.mpr x.isLt) e (.step (mem_range.mpr b.isLt) f (.refl _))⟩
  exact ⟨3,.step (mem_range.mpr x.isLt) e (.step (mem_range.mpr y.isLt) f
    (.step (mem_range.mpr b.isLt) g (.refl _)))⟩

private theorem enter {a b n : ℕ} {M : Finset ℕ} (p : Walk D V a b n) (av : a∈V) (out : a∉M) (ins : b∈M) :
    ∃ x ∈ V, x∉M ∧ ∃ y∈M, D x y=true := by
  induction p with
  | refl => exact (out ins).elim
  | @step a b c k hv e _ ih =>
    by_cases hm : b ∈ M
    · exact ⟨_,av,out,_,hm,e⟩
    exact ih hv hm ins

theorem prime : Prime D V := by
  classical
  intro M MV two proper
  rintro ⟨_,inc⟩
  obtain ⟨a,am,b,bm,ab⟩ := one_lt_card.mp (by omega : 1<M.card)
  obtain ⟨o,ov,om⟩ := not_subset.mp (show ¬V⊆M from fun k => proper (Subset.antisymm MV k))
  obtain ⟨n,p⟩ := reach ⟨o,bounded ov⟩ ⟨a,bounded (MV am)⟩
  obtain ⟨x,xv,xm,y,ym,xy⟩ := enter p ov om am
  have all (v) (vm : v∈M) : D x v=true := (inc v vm y ym x xv xm).trans xy
  have h : ∀ x y : Fin 15, D x y=true → ∃ z w : Fin 15, z≠w ∧ D z y=true ∧ D w y=true ∧
      D x z=false ∧ D x w=false := by decide
  obtain ⟨z,w,ne,zy,wy,ez,ew⟩ := h ⟨x,bounded xv⟩ ⟨y,bounded (MV ym)⟩ xy
  have outside {v : Fin 15} (e : D x v=false) : v.val∉M := fun vm => Bool.noConfusion (e.symm.trans (all _ vm))
  have zt (v) (vm : v∈M) : D z v=true := (inc v vm y ym z (mem_range.mpr z.isLt) (outside ez)).trans zy
  have wt (v) (vm : v∈M) : D w v=true := (inc v vm y ym w (mem_range.mpr w.isLt) (outside ew)).trans wy
  have sidon : ∀ z w a b : Fin 15, z≠w → D z a=true → D w a=true →
      D z b=true → D w b=true → a=b := by decide
  exact ab (congrArg Fin.val (sidon z w ⟨a,bounded (MV am)⟩ ⟨b,bounded (MV bm)⟩ ne
    (zt a am) (wt a am) (zt b bm) (wt b bm)))

theorem cycle_at_every_root (u : ℕ) (uv : u∈V) :
    ∃ a ∈ outN D V u, Walk D (outN D V u) a a 4 := by
  let z (j : ℕ) := (u+j)%15
  have table : ∀ i : Fin 15,
      let f := fun j : ℕ => (i.val+j)%15
      D i (f 1)=true ∧ D i (f 2)=true ∧ D i (f 4)=true ∧ D i (f 8)=true ∧
      D (f 1) (f 2)=true ∧ D (f 2) (f 4)=true ∧ D (f 4) (f 8)=true ∧ D (f 8) (f 1)=true := by decide
  obtain ⟨a,b,c,d,e,f,g,h⟩ := table ⟨u,bounded uv⟩
  have inside (j : ℕ) (edge : D u (z j)=true) : z j ∈ outN D V u :=
    mem_outN.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),edge⟩
  exact ⟨z 1,inside 1 a,.step (inside 2 b) e (.step (inside 4 c) f
    (.step (inside 8 d) g (.step (inside 1 a) h (.refl _))))⟩

open WeightedSD BR45 in
theorem smallRow_of_indegree_cap {E : CH.Digraph} {U : Finset ℕ} {q k : ℕ}
    (order : q*k+1 ≤ U.card) (cap : ∀ v∈U, (inN E U v).card ≤ k) : SmallRow q E U := by
  intro w hw live
  by_contra contra
  have strict (v) (hv : v∈U) : mass U w < row q E U w v :=
    lt_of_not_ge (fun lo => contra ⟨v,hv,lo⟩)
  have total := Finset.sum_lt_sum_of_nonempty live strict
  have outs : (∑ a∈U, outW E U w a) ≤ (k:ℚ)*mass U w := by
    rw [sum_outW_cycle_incidence, mass, Finset.mul_sum]
    exact Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_right (by exact_mod_cast cap v hv) (hw v hv))
  simp only [Finset.sum_const,nsmul_eq_mul,row,Finset.sum_add_distrib,← Finset.mul_sum] at total
  change (U.card:ℚ)*mass U w < mass U w + (q:ℚ)*(∑ a∈U, outW E U w a) at total
  have ordQ : (q:ℚ)*k+1≤U.card := by exact_mod_cast order
  have weight : 0≤mass U w := Finset.sum_nonneg hw
  have bound := mul_le_mul_of_nonneg_right ordQ weight
  have scale := mul_le_mul_of_nonneg_left outs (Nat.cast_nonneg q)
  nlinarith

theorem smallRow : WeightedSD.SmallRow 3 D V := by
  apply smallRow_of_indegree_cap (k:=4) (by decide)
  intro v hv
  exact (regular_and_overlap v hv).2.1.le

#print axioms cycle_at_every_root
#print axioms smallRow_of_indegree_cap
#print axioms smallRow
#print axioms free
#print axioms saturated
#print axioms separated
#print axioms regular_and_overlap
#print axioms prime
end LeanCH.BR.ExtDenseBinaryControl


