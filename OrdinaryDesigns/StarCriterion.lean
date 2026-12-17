module

public import OrdinaryDesigns.LocalShift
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

open Real
variable {r c l δ : ℝ}

variable {ι : Type} {I : Finset ι} {stars : ι → Family n t} {scale : ι → ℝ} {L : ℝ}

variable {C₀ b : ℝ}

def Closure (A : Family n t) (I : Finset ι) (stars : ι → Family n t)
    (scale : ι → ℝ) (L C₀ : ℝ) :=
  ∀ W ⊆ A, ∃ R ⊆ I, (∑ i ∈ R, scale i) ≤ C₀*W.card ∧
    LightOutside I stars scale L W (R.biUnion stars)

theorem correct (lp : 0 < L)
    (short : Short M k tiles A I stars scale L)
    (close : Closure A I stars scale L C₀) (count : ∀ i ∈ I, (stars i).card ≤ 2*scale i)
    (dp : 0 ≤ δ) (d : 2*δ ≤ b) (budget : 2*b*C₀ ≤ l)
    (small : exp (∑ i ∈ I, exp (-(b*scale i))) < 2)
    (hc : 1 ≤ c) (rp : 0 ≤ r)
    (mass : RootMass M tiles A Q l δ) (dec : Decays M tiles A Q r c l) :
    CorrBound M tiles A Q r c := by
  have sp (i) (h : i ∈ I) : 0 ≤ scale i := by
    linarith [count i h,Nat.cast_nonneg (α := ℝ) (stars i).card]
  refine correction_bound (fun R => R.biUnion stars) (fun i => b*scale i)
    small hc rp mass dec ?_
  intro U h
  have a : U ∈ clusters M tiles A Q := (mem_filter.mp h).1
  have s : supp (total U) ⊆ A := by
    rw [support_total a]
    intro e he
    obtain ⟨f,hf,m⟩ := mem_biUnion.mp he
    exact rep_support (member a hf).1 m
  obtain ⟨R,sub,price,light⟩ := close _ s
  have hit : ∀ f ∈ U, ¬Disjoint (supp f) (R.biUnion stars) :=
    fun _ m => every_part lp sp short h light m
  obtain ⟨f,hf⟩ := nonempty_iff_ne_empty.mpr (mem_filter.mp h).2.1
  refine ⟨R,sub,nonempty_iff_ne_empty.mpr (fun z => hit _ hf (by rw [z]; simp)),hit,?_⟩
  have root : ((R.biUnion stars).card : ℝ) ≤ 2 * (∑ i ∈ R, scale i) := by
    have a := Nat.cast_le (α := ℝ) |>.mpr
      (card_biUnion_le (s := R) (t := stars))
    rw [Nat.cast_sum] at a
    rw [mul_sum]
    exact a.trans (sum_le_sum fun i hi => count i (sub hi))
  rw [← mul_sum]
  have bp : 0 ≤ b := by linarith
  let z := ∑ i ∈ R, scale i
  have zp : 0 ≤ z := sum_nonneg fun i hi => sp _ (sub hi)
  change b*z + _ ≤ _
  calc
    _ ≤ b*z + 2*z*δ := add_le_add_right (mul_le_mul_of_nonneg_right root dp) _
    _ = (b+2*δ)*z := by ring
    _ ≤ (2*b)*(C₀*wt (total U)) := mul_le_mul (by linarith) price zp (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _)

/-- Appendix H with explicit finite estimates. The only local word sum
in the hypotheses is over a single tile. -/
theorem star_criterion (base : Base k t M) (sep : SeparateTiles tiles)
    (sub : ∀ T ∈ tiles, T ⊆ A) (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T)
    (pack : IsPacking t Q) (lp : 0 < L)
    (short : Short M k tiles A I stars scale L)
    (close : Closure A I stars scale L C₀) (count : ∀ i ∈ I, (stars i).card ≤ 2*scale i)
    (dp : 0 ≤ δ) (d : 2*δ ≤ b) (budget : 2*b*C₀ ≤ l)
    (small : exp (∑ i ∈ I, exp (-(b*scale i))) < 2)
    (hc : 1 ≤ c) (rp : 0 ≤ r) (pos : 0 ≤ l)
    (hr : ∀ x : ZMod M, x ≠ 0 → ‖factor x‖ ≤ r)
    (gap : c*δ ≤ c-1) (loc : LocalMass M k tiles Q l δ)
    (dec : Decays M tiles A Q r c l) : Adjust tiles A Q := by
  have mass := root_bound sep sub cover dp loc
  exact criterion base hr hc sep pack (site_bound hc pos gap mass dec)
    (correct lp short close count dp d budget small hc rp mass dec)

end
end Designs.Fourier
