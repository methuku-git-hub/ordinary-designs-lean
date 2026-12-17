module

public import OrdinaryDesigns.RobustMarks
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

theorem marks_restrict (sub : I ⊆ X) (sep : DisjointCopies t I)
    (pay : ((X \ I).card:ℝ) + 4*σ*I.card ≤ budget)
    (tp : 0 < θ) (ts : θ ≤ 1)
    (good : pr X θ (fun Y => ¬Robust U budget R Y) ≤ 1/2) :
    1/2 ≤ pr univ θ (Prunable (fun i : ↥I => atTile t U i.val) σ R) := by
  rw [← marks_map]
  rw [pr_compl] at good
  have eq := pr_filter X θ (· ∈ I) (GoodMarks U σ R I)
  rw [show X.filter (· ∈ I) = I by ext; simp; grind] at eq
  rw [← eq]
  apply le_trans (show 1/2 ≤ pr X θ (Robust U budget R) by linarith)
  exact pr_mono tp.le ts (fun _ m h => h.good m sep pay)

theorem TypicalOffers.price (a : TypicalOffers s θ δ U G F X) (hn : 2*w ≤ n)
    (size : t ≤ U.card) (dp : 0 < δ) (sp : 0 < s) (ss : s ≤ 1)
    (tp : 0 < θ) (pos : 0 < σ) (budget : 64*δ+128*σ ≤ ν*θ) :
    ((X \ keep G F X).card:ℝ) + 4*σ*(keep G F X).card ≤ ν*s*n^t := by
  obtain ⟨_,upper,loss⟩ := a.bounds hn size dp sp ss tp
  have b := (Nat.cast_le.mpr (card_le_card (keep_sub (G := G) (F := F) (X := X)))).trans upper
  calc
    _ ≤ 64*δ*(s/θ*n^t) + 4*σ*(32*(s/θ*n^t)) :=
      add_le_add loss (mul_le_mul_of_nonneg_left b (by positivity))
    _ = (64*δ+128*σ)*(s/θ*n^t) := by ring
    _ ≤ ν*θ*(s/θ*n^t) := mul_le_mul_of_nonneg_right budget (by positivity)
    _ = _ := by field_simp

def marking (k t : ℕ) (U : Finset (Fin w)) : ℝ := 1 / Fintype.card (Vertex k t U)

theorem marking_rate (k t : ℕ) (U : Finset (Fin w)) :
    0 < marking k t U ∧ marking k t U ≤ 1 := by
  have : Nonempty (Vertex k t U) := ⟨⟨∅,.same _⟩⟩
  have p : 0 < (Fintype.card (Vertex k t U) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨by unfold marking; positivity, (div_le_one p).mpr
    (by exact_mod_cast (show 1 ≤ Fintype.card (Vertex k t U) from Fintype.card_pos))⟩

theorem mark_strict (tp : 0 < θ) (ts : θ ≤ 1) (sub : I ⊆ X) (sep : DisjointCopies t I)
    (pay : ((X \ I).card:ℝ) + 4*σ*I.card ≤ budget)
    (gain : 2 ≤ σ^2*I.card)
    (good : pr X θ (fun Y => ¬Robust U budget R Y) ≤ 1/2) :
    exp (-(σ^2*Fintype.card ↥I)) <
      pr univ θ (Prunable (fun i : ↥I => atTile t U i.val) σ R) := by
  apply lt_of_lt_of_le _ (marks_restrict sub sep pay tp ts good)
  rw [Fintype.card_coe,exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  linarith only [gain,add_one_le_exp (σ^2*I.card)]

end
end Designs.Trials
