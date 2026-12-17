module

public import OrdinaryDesigns.LowTotal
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

theorem thresholds (t : ℕ) (cp : 0 < C) (ep : 0 < ε) :
    ∃ τ : ℕ → ℝ, (∀ j, 0 < τ j) ∧ (∀ j, τ j ≤ ε) ∧ gap t C τ := by
  let r := C^3*2^t*(2*2^t)+1
  have rp : 0 < r := by unfold r; positivity
  have rl : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  let τ := fun i => ε/r^(t-i)
  have tp (j) : 0 < τ j := by unfold τ; positivity
  refine ⟨τ,tp,fun j => div_le_self ep.le (one_le_pow₀ rl),?_⟩
  intro i j ij jt
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*2^t),mul_right_comm]
  have g : r * τ i ≤ τ j := by
    have e : r * τ i = ε / r^(t-i-1) := by
      unfold τ
      rw [show t-i = t-i-1+1 by omega,pow_succ]
      simp only [Nat.add_sub_cancel]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_left ep.le (by positivity) (pow_le_pow_right₀ rl (by omega))
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (tp i).le) g

theorem low_budget (t : ℕ) (cp : 0 < C) (ep : 0 < ε) :
    ∃ (τ : ℕ → ℝ) (ξ L : ℝ), (∀ j, 0 < τ j) ∧ (∀ j, τ j ≤ ε) ∧
      0 < ξ ∧ 0 < L ∧ Budgeted t τ C ξ L := by
  obtain ⟨τ,p,l,g⟩ := thresholds t cp ep
  obtain ⟨ξ,L,xp,lp,h⟩ := low_total cp p g
  exact ⟨τ,ξ,L,p,l,xp,lp,h⟩

end
end Designs.Prune
