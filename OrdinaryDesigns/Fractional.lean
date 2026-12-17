module

public import OrdinaryDesigns.CorrectionBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section

variable {n k t j D A : ℕ} {G : Family n t} {F : Family n k}

variable {H : Family n (k+t)}


/-- The fractional correction in §7.3. Every legal block has positive
weight in the specified interval. The missing and forbidden tolerances
depend only on the uniformity and strength. -/
structure Balanced (G : Family n t) (F : Family n k) (w : Face n k → ℝ) : Prop where
  support : ∀ T ∉ legal G F, w T = 0
  bounds : ∀ T ∈ legal G F, 1 / (2 * (B n k t : ℝ)) ≤ w T ∧ w T ≤ 2 / B n k t
  sums : ∀ e ∈ G, ∑ T : Face n k with e.val ⊆ T.val, w T = 1

theorem Data.weights (ok : Data G F H) : Balanced G F (weight G F H) := by
  refine ⟨ok.off,?_,ok.balanced⟩
  intro T ht
  have b : (0 : ℝ) < B n k t := Nat.cast_pos.mpr ok.pos.1
  have bounds := abs_le.mp (ok.patch_le T)
  rw [weight,ite_eq_left ht]
  constructor
  · rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) b.le
  exact div_le_div_of_nonneg_right (by linarith) b.le

theorem tolerance_pos (k t : ℕ) : 1 ≤ tolerance k t :=
  Nat.pow_pos (lt_of_lt_of_le (by decide) (limit_pos _ _))

theorem fractional (hk : t < k) (hn : 2*(k+t) ≤ n)
    (dense : Residual.Dense (tolerance k t) G) (sparse : tolerance k t * delta t F ≤ B n k t) :
    ∃ w, Balanced G F w := by
  obtain ⟨H,ok⟩ := make_data hk hn dense sparse
  exact ⟨_,ok.weights⟩

end
end Designs.Balance
