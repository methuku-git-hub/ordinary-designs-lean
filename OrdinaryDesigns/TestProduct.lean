module

public import OrdinaryDesigns.TestLaw
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {μ : Law α} {Q P : α → Prop} {T : Finset ι}

def Law.uniform (s : Finset α) (h : s.Nonempty) : Law α where
  support := s
  p := fun _ => (s.card : ℝ)⁻¹
  positive := fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr h))
  norm := by
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀]
    exact (Nat.cast_pos.mpr (card_pos.mpr h)).ne'

theorem Law.uniform_prob (s : Finset α) (h : s.Nonempty) (Q : α → Prop)
    [DecidablePred Q] :
    (Law.uniform s h).prob Q = ((s.filter Q).card : ℝ) / s.card := by
  change (∑ i ∈ s, (s.card : ℝ)⁻¹ * bit (Q i)) = _
  rw [← mul_sum,div_eq_mul_inv,mul_comm]
  congr 1
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases h : Q i <;> simp [Draw.bit,h]

def Law.prod (μ : Law α) (ν : Law β) : Law (α × β) where
  support := μ.support ×ˢ ν.support
  p := fun i => μ.p i.1 * ν.p i.2
  positive := fun i m => mul_pos (μ.positive _ (mem_product.mp m).1)
    (ν.positive _ (mem_product.mp m).2)
  norm := by
    rw [sum_product]
    simp_rw [← mul_sum,ν.norm,mul_one,μ.norm]

theorem Law.pair (μ : Law α) (ν : Law β) (P : α → Prop) (Q : β → Prop) :
    (μ.prod ν).prob (fun i => P i.1 ∧ Q i.2) = μ.prob P * ν.prob Q := by
  unfold Law.prob
  dsimp [Law.prod]
  rw [sum_product,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases p : P i
  · simp only [p,true_and,bit_yes True.intro]
    ring
  simp [p,Draw.bit]

theorem Law.one {s : Finset α} (h : s.Nonempty) (x : α) :
    (Law.uniform s h).prob (· = x) ≤ 1 / s.card := by
  rw [Law.uniform_prob]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  apply card_le_one.mpr
  intro i hi j hj
  exact Eq.trans (mem_filter.mp hi).2 (Eq.symm (mem_filter.mp hj).2)

end
end Designs.Testing
