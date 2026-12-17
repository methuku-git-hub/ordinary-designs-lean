module

public import OrdinaryDesigns.UniqueComponents
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

theorem cross (a : U ∈ clusters M tiles A Q) (b : S ⊆ U) :
    apart tiles Q (supp (total S)) (supp (total (U \ S))) := by
  apply sep_total (cluster_down a sdiff_subset)
  intro g hg
  apply apart.symm
  apply sep_total (cluster_down a b)
  intro f hf
  obtain ⟨m,no⟩ := mem_sdiff.mp hg
  exact (cluster_iff.mp a).2 g m f (b hf) (fun e => no (e.symm ▸ hf))

theorem allowed_down (a : U ∈ clusters M tiles A Q) (b : S ⊆ U)
    (ok : allowed M k tiles A U) : allowed M k tiles A S := by
  have eq : total S + total (U \ S) = total U := by
    unfold total
    rw [← sum_union sdiff_disjoint.symm,union_sdiff_of_subset b]
  unfold allowed at ok
  rw [← eq] at ok
  exact ok.heredity (cross a b).1

def cost (Q : Family n k) (r : ℝ) (f : Word n t M) := r^(detects Q f).card

def SiteBound (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (Q : Family n k) (r c : ℝ) :=
  ∀ i, c * (∑ f ∈ (model M tiles A Q).parts with i ∈ supp f,
    cost Q r f * c^(hood tiles Q (supp f)).card) ≤ c-1

def CorrBound (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (Q : Family n k) (r c : ℝ) :=
  ∑ U ∈ (model M tiles A Q).corrections (allowed M k tiles A) A,
    (2:ℝ)^U.card * (∏ f ∈ U, cost Q r f) * c^((model M tiles A Q).zone U).card < 1

/-- A finite, quantitative sufficient criterion for the third sample.
Both bounds are independent of the divisible set V that is to be corrected. -/
theorem criterion {r c : ℝ} (b : Base k t M)
    (hr : ∀ x : ZMod M, x ≠ 0 → ‖factor x‖ ≤ r) (hc : 1 ≤ c)
    (sep : SeparateTiles tiles) (pack : IsPacking t Q)
    (site : SiteBound M tiles A Q r c) (corr : CorrBound M tiles A Q r c) :
    Adjust tiles A Q := by
  refine adjust_reps b pack ?_
  intro V _ _ _
  rw [cluster_sum sep]
  have cp : 0 ≤ c := zero_le_one.trans hc
  refine Model.nonvanishing hc ?_ allowed_empty ?_
  · intro e
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) cp) (site e)
    exact fun f _ => mul_le_mul_of_nonneg_right (decay hr V Q f) (pow_nonneg cp _)
  refine lt_of_le_of_lt (sum_le_sum ?_) corr
  intro U _
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg cp _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun f _ => decay hr V Q f)

end
end Designs.Fourier
