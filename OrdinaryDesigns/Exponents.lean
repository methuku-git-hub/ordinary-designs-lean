module

public import OrdinaryDesigns.Tilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Draw
open Finset Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t h m C l D : ℕ}

theorem tail_rewrite (θ a N : ℝ) (q l r : ℕ) :
    tailCost θ (a/N) q l r =
      exp (θ*q - ((1-exp (-θ))*a)*(((l:ℝ)-r)/N)) := by
  unfold tailCost; congr 1; ring

namespace ClockBounds
variable (H : ClockBounds n k t h m C l D)
include H

theorem Cpos : 1 ≤ C := by have := H.larger; omega

theorem pairs_small :
    pairCost n k t h m C l (tilt k t) ≤ exp (-(1 + gap k t)*logRows t n) := by
  have hw : 2 ≤ 2*C := by have := H.Cpos; omega
  have eq := mul_le_mul_of_nonneg_left (H.left_time hw)
    (show 0 ≤ 1+2*gap k t by linarith [gap_pos H.strength])
  have cp := mul_le_mul_of_nonneg_right (tilt_coeff H.strength).1 (H.left_pos hw)
  rw [pairCost,tail_rewrite,exp_le_exp]
  linarith only [eq,cp,H.charge]

theorem marks_small :
    markCost n t h m C C l (tilt k t) ≤ exp (-(2*logRows t n)) := by
  have cc := H.Cpos
  have lower : 1 ≤ threshold k t h C := H.hh.trans (Nat.le_add_left _ _)
  have q : C*quota h m C + 1 ≤ C*jointQuota k t h C m := by
    rw [jointQuota,Nat.mul_add]
    have := Nat.mul_le_mul cc lower
    omega
  have q' : ((C*quota h m C + 1:ℕ):ℝ) ≤ C*(jointQuota k t h C m : ℝ) := by exact_mod_cast q
  have lpos := zero_le_one.trans H.log
  have coeff := (tilt_coeff H.strength).2.1
  have bpos := zero_lt_one.trans_le (b_one H.strength)
  have bc : (2:ℝ) ≤ C*((1:ℝ)/8 / b k t) := by
    rw [← mul_div_assoc,le_div_iff₀ bpos]
    have m : 16*(b k t : ℝ) ≤ C := by exact_mod_cast H.many
    linarith
  have scale : 0 ≤ gap k t + 1/8/(b k t:ℝ) := add_nonneg (gap_pos H.strength).le (by positivity)
  have le : (gap k t+1/8/(b k t:ℝ))*logRows t n ≤
      (1-exp (-tilt k t))*(((l:ℝ)-((2*C:ℕ):ℝ))/N n t) := by
    apply (mul_le_mul_of_nonneg_left (H.left_time (le_refl (2*C))) scale).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right coeff (H.left_pos le_rfl)
  rw [markCost,tail_rewrite,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left q' (tilt_pos H.strength).le,
    mul_le_mul_of_nonneg_left H.charge (Nat.cast_nonneg (α := ℝ) C),
    mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) C),mul_le_mul_of_nonneg_right bc lpos]

theorem finish_small :
    finishCost n k t h D (tilt k t) ≤ exp (tilt k t*h-2*logRows t n) := by
  have le : 4*logRows t n ≤ (D:ℝ)/N n t := by
    rw [le_div_iff₀ H.rows]
    linarith only [H.top]
  rw [finishCost,tail_rewrite,exp_le_exp,Nat.cast_zero,sub_zero]
  have g := mul_le_mul_of_nonneg_right (tilt_coeff H.strength).2.2
    (by positivity : (0:ℝ) ≤ (D:ℝ)/N n t)
  linarith only [g,le]

theorem shared_small :
    (l:ℝ)*(4*sharedRate n k t) ≤ 4*Designs.d k t*(logRows t n / ((n-t:ℕ):ℝ)) := by
  have rate' : (l:ℝ)*rate n k t ≤ logRows t n := by
    rw [rate,← mul_div_assoc,div_le_iff₀ H.rows]
    linarith only [H.time,Nat.cast_nonneg (α := ℝ) l]
  apply le_trans _ (le_of_eq (show logRows t n * (4*((Designs.d k t:ℝ)/((n-t:ℕ):ℝ))) =
    _ by ring))
  rw [sharedRate]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right rate' (by positivity : (0:ℝ) ≤ 4*((Designs.d k t:ℝ)/((n-t:ℕ):ℝ))))

end ClockBounds
end
end Designs.Draw
