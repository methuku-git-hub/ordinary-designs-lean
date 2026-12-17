module

public import OrdinaryDesigns.PolymerSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Polymer
open Finset Real
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
/-- Sum over all encodings of the objects. It suffices to have one
encoding per object and a single decoder. -/
theorem mass_bound {U : Finset α} {B : Finset β} {a : α → ℝ} {b : β → ℝ}
    (nb : ∀ x ∈ B, 0 ≤ b x) (read : β → α)
    (cover : ∀ u ∈ U, ∃ x ∈ B, read x = u ∧ a u ≤ b x) :
    ∑ u ∈ U, a u ≤ ∑ x ∈ B, b x := by
  calc
    _ ≤ ∑ u ∈ U, ∑ x ∈ B with read x = u, b x := by
      apply sum_le_sum
      intro u hu
      obtain ⟨x,m,e,c⟩ := cover _ hu
      exact c.trans (single_le_sum (fun y h => nb y (mem_filter.mp h).1)
        (mem_filter.mpr ⟨m,e⟩))
    _ ≤ _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro x h
      by_cases e : read x ∈ U
      · simp [e]
      simp [e,nb x h]

omit [DecidableEq α] in
theorem all_subsets (B : Finset α) (a : α → ℝ) (pos : ∀ p, 0 ≤ a p) :
    (∑ U ∈ B.powerset, ∏ p ∈ U, a p) ≤ exp (∑ p ∈ B, a p) := by
  rw [← prod_one_add,exp_sum]
  exact prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (pos _))
    (fun p _ => by rw [add_comm]; exact add_one_le_exp _)

def atRoots (B : Finset β) (s : β → Finset α) (J : Finset α) :=
  B.filter fun p => ¬ Disjoint (s p) J

omit [DecidableEq β] in
theorem rooted {B : Finset β} {s : β → Finset α} {w : β → ℝ} {δ : ℝ}
    (pos : ∀ p, 0 ≤ w p)
    (one : ∀ i, ∑ p ∈ B with i ∈ s p, w p ≤ δ) (J : Finset α) :
    ∑ U ∈ (atRoots B s J).powerset, ∏ p ∈ U, w p ≤ exp (J.card * δ) := by
  refine (all_subsets _ _ pos).trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ ∑ p ∈ atRoots B s J, ∑ i ∈ J with i ∈ s p, w p := by
      apply sum_le_sum
      intro p h
      obtain ⟨i,a,b⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
      exact single_le_sum (fun _ _ => pos p) (mem_filter.mpr ⟨b,a⟩)
    _ ≤ _ := by
      simp_rw [sum_filter (s := J)]
      rw [sum_comm,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      apply le_trans _ (one i)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
        (fun p _ _ => pos p)

end
end Designs.Polymer
