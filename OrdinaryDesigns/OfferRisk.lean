module

public import OrdinaryDesigns.SuccessfulOffers
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

open Signed Residual
variable {E : ℕ} {I X : Finset (Fin w ↪ Fin n)} {δ : ℝ}

variable {budget σ ν r ε η μ : ℝ}

variable {z : ℝ}

/-- The offer, host, degree and conditional marking events need not be
independent. The only independence used here is the marking of each
selected injection with the fixed probability θ. -/
theorem offer_risk (ht : 1 ≤ t) (size : t ≤ U.card) (hn : 2*w ≤ n)
    (tp : 0 < θ) (ts : θ ≤ 1) (sp : 0 < s) (price : 2*s ≤ θ)
    (typ : pr univ (sampleRate n t U s θ) (fun X => ¬TypicalOffers s θ σ U G F X) ≤ 1/8)
    (host : pr (univ : Finset (Fin w ↪ Fin n)) (sampleRate n t U s θ)
      (fun X => ¬Background t b r ε X) ≤ 1/32)
    (deg : pr (univ : Finset (Fin w ↪ Fin n)) (sampleRate n t U s θ)
      (fun X => ¬Background t t z z X) ≤ 1/32) (zp : 0 < z) (zs : z+2*z ≤ η)
    (mark : pr univ (rate n t U s) (fun Y => ¬Robust U (ν*s*n^t) R Y) ≤ 1/64)
    (ok : ∀ X, TypicalOffers s θ σ U G F X → Background t b r ε X →
      (delta (t-1) (sample t (points univ) X):ℝ) ≤ η*n →
      pr X θ (fun Y => ¬Robust U (ν*s*n^t) R Y) ≤ 1/2 →
      Succeeds D q H a U G F R X) :
    pr univ (sampleRate n t U s θ) (fun X => ¬Succeeds D q H a U G F R X) ≤ 1/4 := by
  have le : w ≤ n := by omega
  have hp := div_nonneg (rate_nonneg n t U sp.le) tp.le
  have hs := (sample_rate_le sp.le tp price le size).trans (tick_le _)
  let Bad := fun X => 1/2 < pr X θ (fun Y => ¬Robust U (ν*s*n^t) R Y)
  have marks : pr univ (sampleRate n t U s θ) Bad ≤ 1/32 := by
    have v := (mark_transfer size tp ts sp price le _ (1/2)).trans mark
    unfold Bad
    linarith
  rw [pr_split _ _ _ Bad]
  apply le_trans _ (show 1/32 + (1/8+(1/32+1/32)) ≤ 1/(4:ℝ) by norm_num)
  apply add_le_add
  · apply le_trans _ marks
    exact pr_mono hp hs fun _ _ h => h.2
  apply le_trans _ (add_le_add typ (add_le_add host deg))
  apply three hp hs
  intro X _ h
  by_contra! b
  exact h.1 (ok X b.1 b.2.1 (thin_host ht zp zp zs b.2.2) (le_of_not_gt h.2))

end
end Designs.Trials
