module

public import OrdinaryDesigns.Regular
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {A L R κ M r : ℕ} {V W : Family n t} {Q : Family n k} {v : Face n t}

variable {U : Family n t} {X Z : Family n k} {Y : ℕ}

theorem legal_rows (h : Q ⊆ legal G F) : covered t Q ⊆ G := by
  intro e he
  obtain ⟨T,hT,s⟩ := cover_mem.mp he
  exact (mem_filter.mp (h hT)).2.2 _ s

theorem partial_pack (h : Q ⊆ legal G F) (inc : Q ⊆ Z) (pack : IsPacking t Q) :
    Partial (loadOf G) (loadOf (G \ covered t Q)) F Z := by
  refine ⟨Q,disjoint_left.mpr (fun _ hT => (mem_filter.mp (h hT)).2.1),inc,?_⟩
  intro e
  by_cases p : 0 < degree Q e.val
  · have mem : e ∈ covered t Q := mem_filter.mpr ⟨mem_univ _,p⟩
    have eq : degree Q e.val = 1 := le_antisymm ((degree_le_delta Q e).trans pack) p
    simp [eq,loadOf,mem,legal_rows h mem]
  have no : e ∉ covered t Q := fun h => p (mem_filter.mp h).2
  simp [loadOf,no,Nat.eq_zero_of_not_pos p]

theorem combine (ht : t ≤ k) (h : Partial (loadOf G) (loadOf W) F Z)
    (step : Partial (loadOf W) (loadOf U) F X) :
    Partial (loadOf G) (loadOf U) F (X ∪ Z) := by
  obtain ⟨D,clean,inc,eq⟩ := h
  obtain ⟨P,ok,sub,done⟩ := step
  have dj : Disjoint P D := by
    apply disjoint_left.mpr
    intro T hp hd
    let e := Sampling.root ht T
    have p : 0 < degree P e.val := card_pos.mpr
      ⟨T,mem_filter.mpr ⟨hp,Sampling.incident ht T⟩⟩
    have d : 0 < degree D e.val := card_pos.mpr
      ⟨T,mem_filter.mpr ⟨hd,Sampling.incident ht T⟩⟩
    have le : loadOf G e ≤ 1 := by unfold loadOf; split <;> omega
    have := eq e
    have := done e
    omega
  refine ⟨P ∪ D,disjoint_union_left.mpr ⟨ok,clean⟩,union_subset_union sub inc,?_⟩
  intro e
  rw [degree_union dj,Nat.add_right_comm,done,Nat.add_comm,eq]

theorem finish (ht : t ≤ k) (h : Q ⊆ legal G F) (inc : Q ⊆ Z) (pack : IsPacking t Q)
    (law : Leftovers Y (G \ covered t Q) F X) : Leftovers Y G F (X ∪ Z) := by
  obtain ⟨ι,inst,U,weights,pos,norm,surv,done⟩ := law
  refine ⟨ι,inst,U,weights,pos,norm,surv,fun i =>
    ⟨(done i).1.trans sdiff_subset,combine ht (partial_pack h inc pack) (done i).2⟩⟩

theorem mono {Z' : Family n k} (sub : Z ⊆ Z') (h : Leftovers Y G F Z) : Leftovers Y G F Z' := by
  obtain ⟨ι,inst,U,weights,pos,norm,surv,done⟩ := h
  refine ⟨ι,inst,U,weights,pos,norm,surv,fun i => ?_⟩
  obtain ⟨inc,P,ok,hP,eq⟩ := done i
  exact ⟨inc,P,ok,hP.trans sub,eq⟩

end
end Designs.Repair
