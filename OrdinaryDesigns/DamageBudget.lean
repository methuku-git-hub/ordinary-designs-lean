module

public import OrdinaryDesigns.BothRules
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

open Link Reserve

def factor (C L : ℝ) := 1+C*L

def Tops (K : Site n → Family n t) (w : Face n t → ℝ) (C : ℝ) :=
  ∀ e : Face n t, mass w (K e.val) ≤ C * w e

theorem History.damage_bound (h : History (active G D K a γ τ) U past)
    (cost : LowCosts (lows t U) K (charged G a) v a C ξ) (al : a ≤ 1)
    (large : Tops K (charged G a) C) (budget : Budgeted t τ C ξ L) (lp : 0 < L) :
    mass (charged G a) (damage D K U) ≤
      factor C L * (mass (charged G a) D + C * mass (charged G a) (layer t U)) := by
  have c := cost.pos
  have up : mass (charged G a) (upperDamage D K U) ≤
      mass (charged G a) D + C * mass (charged G a) (layer t U) := by
    unfold upperDamage
    apply (cover_mass cost.prices (Subset.refl _)).trans
    unfold mass
    rw [mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun _ _ => large _)
  have lo := budget (h.lower cost.density al) cost
  apply (cover_mass cost.prices (h.cover (Subset.refl U))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left up (by unfold factor; positivity :
    0 ≤ factor C L))
  rw [factor,add_mul,one_mul,mul_assoc C]
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left lo c.le)
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun S m => cost.size S m

structure Plan (t b : ℕ) (C γ ε : ℝ) (τ : ℕ → ℝ) (ρ r ξ η L : ℝ) : Prop where
  threshold : ∀ j, 0 < τ j
  small : ∀ j, τ j ≤ ρ
  ceiling : ρ ≤ ε
  pos : 0 < ρ
  rate : 0 < r
  shrink : momentBound b * ρ ≤ r^2
  scale : r * 2^t ≤ γ/2
  tolerance : 0 < ξ
  rowError : 0 < η
  lp : 0 < L
  low : Budgeted t τ C ξ L
  absorb : factor C L * C * (η * 2^t) ≤ γ/4

theorem plan (t b : ℕ) (cp : 0 < C) (gp : 0 < γ) (ep : 0 < ε) :
    ∃ (τ : ℕ → ℝ) (ρ r ξ η L : ℝ), Plan t b C γ ε τ ρ r ξ η L := by
  let r := γ/2/2^t
  have rp : 0 < r := by unfold r; positivity
  have mp := momentBound_pos b
  let ρ := min ε (r^2/momentBound b)
  have pp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨τ,ξ,L,tp,tc,xp,lp,bud⟩ := low_budget t cp pp
  let η := γ/4/(factor C L*C)/2^t
  have f : 0 < factor C L := by unfold factor; positivity
  refine ⟨τ,ρ,r,ξ,η,L,tp,tc,min_le_left _ _,pp,rp,?_,?_,xp,?_,lp,bud,?_⟩
  · exact (le_div_iff₀' mp).mp (min_le_right _ _)
  · exact (div_mul_cancel₀ _ (by positivity : (2:ℝ)^t ≠ 0)).le
  · unfold η; positivity
  unfold η
  rw [div_mul_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]

end
end Designs.Prune
