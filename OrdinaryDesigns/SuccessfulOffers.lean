module

public import OrdinaryDesigns.TileInputs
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

def density (w : ℕ) (s θ : ℝ) := s/θ/(8*widthCost w)

theorem density_pos (w : ℕ) (sp : 0 < s) (tp : 0 < θ) : 0 < density w s θ := by
  unfold density widthCost
  positivity

theorem gain_bound (ht : 1 ≤ t) (w : ℕ) (sp : 0 < s) (tp : 0 < θ) (dp : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ σ^2*(density w s θ*n^t) := by
  have p := density_pos w sp tp
  obtain ⟨m,mx⟩ := exists_nat_gt (2/(σ^2*density w s θ))
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← mul_assoc,← div_le_iff₀' (by positivity)]
  exact mx.le.trans (by exact_mod_cast hn.trans (Nat.le_self_pow (by omega : t ≠ 0) n))

theorem successful (ht : 1 ≤ t) (size : t ≤ U.card) (hn : 2*w ≤ n)
    (tp : 0 < θ) (ts : θ ≤ 1) (mark : θ = marking k t U)
    (sp : 0 < s) (ss : s ≤ 1) (dp : 0 < σ) (ds : σ ≤ 1) (pay : 64*σ+128*σ ≤ ν*θ)
    (rp : 0 < r) (ep : 0 < ε) (small : D*(r+2*ε) ≤ 1) (lo : t ≤ b)
    (gain : 2 ≤ σ^2*(density w s θ*n^t))
    (colour : ∀ V : Family n t, Uniform V b (tick r) ε →
        ∀ I : Finset (Fin w ↪ Fin n), DisjointCopies t I →
          (∀ i ∈ I, copies t i ⊆ G ∩ V) → density w s θ*n^t ≤ I.card →
          (delta (t-1) (sample t (points univ) I) : ℝ) ≤ η*n →
          SpreadSupply t q H (Rich
            (placedMask (fun i : ↥I => i.val) k t U) (G ∩ V) F σ a))
    (ok : TypicalOffers s θ σ U G F X) (large : Background t b r ε X)
    (thin : (delta (t-1) (sample t (points univ) X) : ℝ) ≤ η*n)
    (good : pr X θ (fun Y => ¬Robust U (ν*s*n^t) R Y) ≤ 1/2) :
    Succeeds D q H a U G F R X := by
  obtain ⟨V,i,v⟩ := large
  have sep := keep_separate t G F X
  have low : density w s θ*n^t ≤ (keep G F X).card := by
    have p : 0 < (8*widthCost w:ℝ) := by unfold widthCost; positivity
    rw [density,div_mul_eq_mul_div,div_le_iff₀' p]
    exact (ok.bounds hn size dp sp ss tp).1
  have supply := colour V v _ sep (keep_host i) low
    ((Nat.cast_le.mpr (delta_mono (sample_mono keep_sub t))).trans thin)
  refine ⟨keep G F X,keep_sub,keep_apart,keep_clean,G ∩ V,inter_subset_left,
    host_budget ht lo ep rp small v G,σ,dp,ds,supply,?_⟩
  have m := mark_strict tp ts keep_sub sep (ok.price hn size dp sp ss tp dp pay)
    (gain.trans (mul_le_mul_of_nonneg_left low (sq_nonneg _))) good
  rw [mark] at m
  exact m

end
end Designs.Trials
