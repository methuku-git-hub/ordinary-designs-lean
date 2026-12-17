module

public import OrdinaryDesigns.RootedMass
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

variable {γ : Type} [DecidableEq γ]

omit [DecidableEq α] in
theorem nonempty_subsets (B : Finset α) (v : α → ℝ)
    (pos : ∀ p, 0 ≤ v p) (small : exp (∑ p ∈ B, v p) < 2) :
    (∑ S ∈ B.powerset with S.Nonempty, ∏ p ∈ S, v p) < 1 := by
  have a := (all_subsets B v pos).trans_lt small
  have eq : (B.powerset.filter fun S => S.Nonempty) = B.powerset.erase ∅ := by
    ext S
    simp only [mem_filter,mem_erase,nonempty_iff_ne_empty,and_comm]
  rw [eq]
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _)),prod_empty] at a
  linarith

omit [DecidableEq α] in
/-- Sum over all possible collections of roots. The weight v pays for the
choice of their indices. Extra components that share roots are allowed. -/
theorem indexed {B : Finset β} {s : β → Finset γ} {w : β → ℝ} {δ : ℝ}
    (pos : ∀ p, 0 ≤ w p)
    (one : ∀ i, ∑ p ∈ B with i ∈ s p, w p ≤ δ)
    {J : Finset α} (roots : Finset α → Finset γ) {v : α → ℝ}
    (vp : ∀ i, 0 ≤ v i) (small : exp (∑ i ∈ J, v i) < 2)
    {X : Finset (Finset β)} {a : Finset β → ℝ}
    (enc : ∀ U ∈ X, ∃ S ∈ J.powerset, S.Nonempty ∧ U ⊆ atRoots B s (roots S) ∧
      a U ≤ ((∏ i ∈ S, v i) * exp (-((roots S).card * δ))) * ∏ p ∈ U, w p) :
    ∑ U ∈ X, a U < 1 := by
  let L := J.powerset.filter fun S => S.Nonempty
  let Y (S) := (atRoots B s (roots S)).powerset
  let d (S : Finset α) := (∏ i ∈ S, v i) * exp (-((roots S).card * δ))
  have nn (S) : 0 ≤ d S := mul_nonneg (prod_nonneg fun _ _ => vp _) (exp_pos _).le
  let b (S : Finset α) (U : Finset β) :=
    if U ∈ Y S then d S * ∏ p ∈ U, w p else 0
  have bn (S U) : 0 ≤ b S U := by
    unfold b
    split
    · exact mul_nonneg (nn S) (prod_nonneg fun _ _ => pos _)
    exact le_rfl
  have step (U) (h : U ∈ X) : a U ≤ ∑ S ∈ L, b S U := by
    obtain ⟨S,m,p,sub,e⟩ := enc _ h
    apply le_trans _ (single_le_sum (fun i _ => bn i U) (mem_filter.mpr ⟨m,p⟩ : S ∈ L))
    simpa only [b,ite_eq_left (show U ∈ Y S from mem_powerset.mpr sub)] using e
  apply lt_of_le_of_lt (sum_le_sum step)
  rw [sum_comm]
  refine lt_of_le_of_lt (sum_le_sum ?_) (nonempty_subsets J v vp small)
  intro S _
  have cnt : ∑ U ∈ X, b S U ≤ d S * ∑ U ∈ Y S, ∏ p ∈ U, w p := by
    unfold b
    rw [← sum_filter,mul_sum]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun U _ _ => mul_nonneg (nn S) (prod_nonneg fun _ _ => pos _))
  apply cnt.trans
  apply (mul_le_mul_of_nonneg_left (rooted pos one (roots S)) (nn S)).trans
  unfold d
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

end
end Designs.Polymer
