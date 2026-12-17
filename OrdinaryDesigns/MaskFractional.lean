module

public import OrdinaryDesigns.MaskShift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

variable {H : Family n (k+t)} {ξ : ℝ} {Y : Face n (k+t)}

def corrected (A : Family n t) (F : Family n k) (H : Family n (k+t))
    (p : ℝ) (B : Face n k) :=
  if B ∈ legal A F then (1 + shift A F H p B) / (p*(n:ℝ)^(k-t)) else 0

theorem Templates.weights (h : Templates A F H p c ξ) (small : magnitude k t c ξ ≤ 1) :
    Weights A F (legal A F) (corrected A F H p) (2/p) := by
  have np := h.np
  have pp := h.pp
  have unit (B) := abs_le.mp ((h.bound B).trans small)
  refine ⟨Subset.refl _,?_,?_,?_⟩
  · intro B
    unfold corrected
    split
    · exact div_nonneg (by linarith [(unit B).1]) (by positivity)
    exact le_rfl
  · intro B
    unfold corrected
    split
    · have a : (1 + shift A F H p B) / (p*(n:ℝ)^(k-t)) * (n:ℝ)^(k-t) =
          (1 + shift A F H p B) / p := by field_simp
      rw [a]
      exact div_le_div_of_nonneg_right (by linarith [(unit B).2]) pp.le
    rw [zero_mul]
    positivity
  intro e m
  have eq : (through (legal A F) e).card = degree (legal A F) e.val := by
    simp only [through,degree,in_trace]
  have each (B) (b : B ∈ through (legal A F) e) :
      corrected A F H p B = (1+shift A F H p B)*(p*(n:ℝ)^(k-t))⁻¹ := by
    rw [corrected,ite_eq_left (through_iff.mp b).1,div_eq_mul_inv]
  rw [sum_congr rfl each,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,eq,mul_one,
    h.shift_sum m,add_sub_cancel,mul_inv_cancel₀ (by positivity)]

end
end Designs.Masks
