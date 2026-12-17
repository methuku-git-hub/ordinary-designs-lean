module

public import OrdinaryDesigns.PolymerRecursion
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

namespace Model
variable {D : Model α β} {U V : Finset β} {I J : Finset α} {p q : β}

variable {w : β → ℂ} {c : ℝ}

/-- A finite weighted bound at a single site. One may take c = exp a. -/
def Light (D : Model α β) (w : β → ℂ) (c : ℝ) :=
  ∀ i : α, c * (∑ p ∈ D.parts with i ∈ D.sites p, ‖w p‖ * c^(D.ban p).card) ≤ c-1

def Ratio (D : Model α β) (w : β → ℂ) (c : ℝ) (I : Finset α) :=
  D.Z w I ≠ 0 ∧ ∀ J, ‖D.Z w (I \ J)‖ ≤ c^J.card * ‖D.Z w I‖

theorem remove_one (hc : 1 ≤ c) (a : D.Light w c)
    {i : α} (small : D.Ratio w c (I.erase i)) :
    ‖D.Z w (I.erase i)‖ ≤ c * ‖D.Z w I‖ := by
  have cp : 0 ≤ c := zero_le_one.trans hc
  let q := ‖D.Z w (I.erase i)‖
  let f (p : β) := ‖w p‖ * c^(D.ban p).card
  have sum : c * (∑ p ∈ D.through I i, f p) ≤ c-1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ cp) (a i)
    exact sum_le_sum_of_subset_of_nonneg
      (fun p h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)
      (by intros; unfold f; positivity)
  have step (p : β) (h : p ∈ D.through I i) :
      ‖w p * D.Z w (I \ D.ban p)‖ ≤ f p * q := by
    have b := D.self p (mem_filter.mp h).1 (mem_filter.mp h).2.2
    have e : I \ D.ban p = (I.erase i) \ D.ban p := by
      ext x
      by_cases eq : x = i
      · simp [eq,b]
      simp [eq]
    rw [norm_mul,e,show f p = ‖w p‖ * c^(D.ban p).card from rfl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (small.2 _) (norm_nonneg _)
  have bound := (norm_sum_le _ _).trans (sum_le_sum step)
  rw [← sum_mul] at bound
  have diff : D.Z w I - D.Z w (I.erase i) =
      ∑ p ∈ D.through I i, w p * D.Z w (I \ D.ban p) := by
    rw [recurse D w I i,add_sub_cancel_left]
  rw [← diff,norm_sub_rev] at bound
  have e := (norm_sub_norm_le (D.Z w (I.erase i)) (D.Z w I)).trans bound
  have h : c * (q - ‖D.Z w I‖) ≤ (c-1)*q := (mul_le_mul_of_nonneg_left e cp).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right sum (norm_nonneg _))
  change q ≤ c * _
  linarith

/-- The partition sum is nonzero on every region. Removing any set of
sites increases its norm by a factor of at most c per site removed. -/
theorem deletion (hc : 1 ≤ c) (a : D.Light w c) (I : Finset α) : D.Ratio w c I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have one (i) (h : i ∈ I) := remove_one hc a (ih _ (erase_ssubset h))
    constructor
    · rcases eq_empty_or_nonempty I with rfl|⟨i,h⟩
      · simp
      have b := one i h
      intro z
      rw [z,norm_zero,mul_zero] at b
      exact (norm_pos_iff.mpr (ih _ (erase_ssubset h)).1).not_ge b
    intro J
    rcases eq_empty_or_nonempty (I ∩ J) with e|⟨i,b⟩
    · rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr e)]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hc)
    obtain ⟨hi,hj⟩ := mem_inter.mp b
    have eq : I \ J = (I.erase i) \ (J.erase i) := by
      ext x
      by_cases h : x = i
      · simp [h,hj]
      simp [h]
    rw [eq]
    apply ((ih _ (erase_ssubset hi)).2 (J.erase i)).trans
    have cp := zero_le_one.trans hc
    apply (mul_le_mul_of_nonneg_left (one _ hi)
      (pow_nonneg cp (J.erase i).card)).trans
    rw [← mul_assoc,← pow_succ,card_erase_add_one hj]

end Model

end
end Designs.Polymer
