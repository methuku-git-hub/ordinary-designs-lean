module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι]

/-- A fractional choice at each input with an upper bound on total use of each label. -/
structure Feasible (E : α → ι → Prop) (b : ι → ℝ) (u : α → ι → ℝ) : Prop where
  pos : ∀ x i, 0 ≤ u x i
  legal : ∀ x i, 0 < u x i → E x i
  row : ∀ x, ∑ i, u x i ≤ 1
  col : ∀ i, ∑ x, u x i ≤ b i

/-- Process the pairs once. Whenever possible fill the smaller unused capacity.
Previously full rows and columns stay full. -/
theorem allocate_on (E : α → ι → Prop) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (S : Finset (α × ι)) :
    ∃ u : α → ι → ℝ, Feasible E b u ∧
      ∀ z ∈ S, E z.1 z.2 → (∑ i, u z.1 i) = 1 ∨ (∑ x, u x z.2) = b z.2 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0,⟨by simp,by simp,by simp,by simpa using hb⟩,by simp⟩
  | @insert z S fresh ih =>
    obtain ⟨u,ok,done⟩ := ih
    by_cases h : E z.1 z.2
    · let d := min (1 - ∑ i, u z.1 i) (b z.2 - ∑ x, u x z.2)
      have hd : 0 ≤ d := le_min (sub_nonneg.mpr (ok.row _)) (sub_nonneg.mpr (ok.col _))
      let v := fun x i => u x i + if x = z.1 ∧ i = z.2 then d else 0
      have up (x : α) (i : ι) : u x i ≤ v x i :=
        le_add_of_nonneg_right (by split <;> first | exact hd | exact le_rfl)
      have row (x : α) : ∑ i, v x i = (∑ i, u x i) + if x = z.1 then d else 0 := by
        by_cases he : x = z.1 <;> simp [v,sum_add_distrib,he]
      have col (i : ι) : ∑ x, v x i = (∑ x, u x i) + if i = z.2 then d else 0 := by
        by_cases he : i = z.2 <;> simp [v,sum_add_distrib,he]
      have val : Feasible E b v := by
        refine ⟨fun x i => (ok.pos x i).trans (up x i),?_,?_,?_⟩
        · intro x i pos
          by_cases ha : x = z.1 ∧ i = z.2
          · rwa [ha.1,ha.2]
          exact ok.legal x i (by simpa only [v,ite_eq_right ha,add_zero] using pos)
        · intro x
          rw [row]
          split
          · rename_i eq; rw [eq]
            exact add_le_of_le_sub_left (min_le_left _ _)
          simpa using ok.row x
        intro i
        rw [col]
        split
        · rename_i eq; rw [eq]
          exact add_le_of_le_sub_left (min_le_right _ _)
        simpa using ok.col i
      refine ⟨v,val,?_⟩
      intro a ha e
      rcases mem_insert.mp ha with rfl | old
      · rw [row,col,ite_eq_left rfl,ite_eq_left rfl]
        unfold d
        rcases le_total (1 - ∑ i, u a.1 i) (b a.2 - ∑ x, u x a.2) with le | le
        · left; rw [min_eq_left le,add_sub_cancel]
        right; rw [min_eq_right le,add_sub_cancel]
      rcases done a old e with full | full
      · exact .inl (le_antisymm (val.row _) (full ▸ sum_le_sum (fun i _ => up a.1 i)))
      exact .inr (le_antisymm (val.col _) (full ▸ sum_le_sum (fun x _ => up x a.2)))
    refine ⟨u,ok,?_⟩
    intro a ha e
    rcases mem_insert.mp ha with rfl | old
    · exact (h e).elim
    exact done _ old e

end
end Designs.Sampling
