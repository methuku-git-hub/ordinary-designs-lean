module

public import OrdinaryDesigns.MaskIteration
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

variable {H : ι → Family n t} {J : ι → Family n k} {v : ι → Face n k → ℝ} {m : ℕ}

theorem duration_bound (bp : 1 ≤ b) (ap : 0 ≤ a) (ep : 0 < ε)
    (le : ε ≤ density b a r) :
    (r:ℝ)*a*ε^b + density b a r ≤ 1 := by
  induction r with
  | zero => simp [density]
  | succ r ih =>
    let s := density b a r
    let y := density b a (r+1)
    have sp : 0 ≤ s := (density_bounds ap b r).1
    have l : y ≤ s :=
      mul_le_of_le_one_right sp (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have lp : 0 ≤ y := ep.le.trans le
    have h : ε^b ≤ s^(b-1)*y := by
      apply le_trans _ (mul_le_mul
        (pow_le_pow_left₀ ep.le (le.trans l) (b-1)) le ep.le (by positivity))
      rw [← pow_succ,Nat.sub_add_cancel bp]
    have add : (a*s^(b-1)+1)*y ≤ s := by
      apply (mul_le_mul_of_nonneg_right (add_one_le_exp _) lp).trans_eq
      change exp (a*s^(b-1)) * (s * exp (-(a*s^(b-1)))) = s
      rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
    change ((_ : ℕ):ℝ)*a*ε^b + y ≤ 1
    rw [Nat.cast_add,Nat.cast_one]
    have fact : (r:ℝ)*a*ε^b+s ≤ 1 := ih (le.trans l)
    linarith only [fact,add,mul_le_mul_of_nonneg_left h ap]

theorem duration (bp : 1 ≤ b) (cp : 0 < C) (ep : 0 < ε) :
    ∃ (a : ℝ) (r : ℕ), 0 < a ∧ a ≤ 1 ∧ 1 ≤ r ∧ density b a r ≤ ε ∧
      r*((b:ℝ)^2*(a*C)^2) ≤ ε := by
  obtain ⟨J,jl⟩ := exists_nat_gt (1/ε^b)
  have jp : 0 < (J:ℝ) := lt_trans (by positivity) jl
  have j : 1 < (J:ℝ)*ε^b := (div_lt_iff₀ (by positivity)).mp jl
  obtain ⟨m,ml⟩ := exists_nat_gt ((J:ℝ)*b^2*C^2/ε)
  have mp : 0 < (m:ℝ) := lt_trans (by positivity) ml
  have up : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.cast_pos.mp mp
  have z : ((J*m:ℕ):ℝ)*(1/(m:ℝ)) = J := by push_cast; field_simp
  refine ⟨1/m,J*m,by positivity,(div_le_one mp).mpr up,
    Nat.mul_pos (Nat.cast_pos.mp jp) (Nat.cast_pos.mp mp),?_,?_⟩
  · by_contra! h
    have q := duration_bound bp (a := (1:ℝ)/m) (by positivity) ep h.le
    rw [z] at q
    linarith
  have a := (div_lt_iff₀ ep).mp ml
  push_cast
  field_simp
  linarith only [a]

theorem charge_small (np : 0 < n) (cost : r*((k.choose t:ℝ)^2*(a*C)^2) ≤ ε) :
    r * charge k t n (a*C/(n:ℝ)^(k-t)) ≤ ε*(n:ℝ)^t := by
  rw [charge,mul_div_cancel₀ _ (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right cost (by positivity)

end
end Designs.Masks
