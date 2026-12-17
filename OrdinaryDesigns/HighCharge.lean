module

public import OrdinaryDesigns.HighHistory
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {n k t s b : ℕ} {S T I : Site n} {U V P : Finset (Site n)}
  {G A D Z : Family n t} {e : Face n t} {w : Face n t → ℝ}
  {a C L ξ ε r : ℝ} {τ : ℕ → ℝ} {v : Site n → ℝ} {K : Site n → Family n t}

variable {past : Site n → Finset (Site n)}

variable {E : Family n t} {B : Face n t → Family n t} {u : Face n t}
  {γ η ρ : ℝ}

theorem HighRun.pair_bound (h : HighRun G E D B a γ ρ) (ap : 0 < a) (p : 0 < ρ)
    (wgt : ∀ e, 0 ≤ w e ∧ w e ≤ 1) (pair : RowBound G b a r ξ)
    (xp : 0 < ξ) (small : momentBound b * ρ ≤ r^2)
    (l : I ∈ lower n t) :
    (∑ e ∈ E, w e * (if I ⊆ e.val then ∑ u ∈ column B E I, share G a I e u else 0)) ≤
      r*mass w (starRows E I) + ξ*mass (fun _ => (1:ℝ)) (starRows D I) := by
  have vl := (mem_filter.mp l).2
  have room : momentBound b * ((column B E I).card:ℝ) ≤ r^2 * reference t a I := by
    apply (mul_le_mul_of_nonneg_left (h.column_bound ap p vl) (momentBound_pos _).le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right small (by unfold reference; positivity)
  have inc := h.column_sub I
  have sub : column B E I ⊆ G := inc.trans ((filter_subset _ _).trans h.sub)
  have lim := pair I vl (starRows E I) (fun _ m => (mem_filter.mp m).2)
    w (fun e _ => wgt e) _ sub room
  rw [mass_unit]
  simp only [mul_ite,mul_zero,← sum_filter]
  exact lim.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card inc)) xp.le))

theorem HighRun.cost (h : HighRun G E D B a γ ρ) (ap : 0 < a) (p : 0 < ρ)
    (wgt : ∀ e, 0 ≤ w e ∧ w e ≤ 1) (pair : RowBound G b a r ξ)
    (rp : 0 < r) (xp : 0 < ξ) (small : momentBound b * ρ ≤ r^2) :
    γ * mass w E ≤ r * (2^t * mass w E) + ξ * (2^t * D.card) := by
  have tot := sum_le_sum fun e m => mul_le_mul_of_nonneg_left (h.row_sum ap m) (wgt e).1
  simp only [mul_sum] at tot
  rw [← sum_mul,sum_comm] at tot
  rw [mul_comm γ]
  apply tot.trans
  apply le_trans (sum_le_sum fun _ l => h.pair_bound ap p wgt pair xp small l)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mass_unit D]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_stars (fun e => (wgt e).1) _ _) rp.le)
    (mul_le_mul_of_nonneg_left (sum_stars (fun _ => zero_le_one) _ _) xp.le)

theorem HighRun.total (h : HighRun G E D B a γ ρ) (ap : 0 < a) (p : 0 < ρ)
    (wgt : ∀ e, 0 ≤ w e ∧ w e ≤ 1) (pair : RowBound G b a r ξ)
    (rp : 0 < r) (xp : 0 < ξ) (gp : 0 < γ) (small : momentBound b * ρ ≤ r^2)
    (rl : r*2^t ≤ γ/2) (xl : ξ*2^t ≤ γ/2*η) :
    mass w E ≤ η * D.card := by
  have c := h.cost ap p wgt pair rp xp small
  apply (mul_le_mul_iff_right₀ gp).mp
  linarith only [c,mul_le_mul_of_nonneg_right rl (nonneg (fun e => (wgt e).1) E),
    mul_le_mul_of_nonneg_right xl (Nat.cast_nonneg (α := ℝ) D.card)]

end
end Designs.Prune
