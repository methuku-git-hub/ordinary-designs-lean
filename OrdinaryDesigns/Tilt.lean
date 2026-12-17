module

public import OrdinaryDesigns.ClockBounds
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

theorem gap_mul (hk : t ≤ k) : gap k t * b k t = 1/32 := by
  have p := zero_lt_one.trans_le (b_one hk)
  unfold gap tilt; field_simp

theorem gap_small (hk : t ≤ k) : gap k t ≤ 1/32 := by
  rw [← gap_mul hk]
  exact le_mul_of_one_le_right (gap_pos hk).le (b_one hk)

theorem tilted (hk : t ≤ k) : exp (-tilt k t) ≤ gap k t := by
  rw [exp_neg,gap]
  exact (inv_le_inv₀ (exp_pos _) (tilt_pos hk)).mpr
    (by linarith [Real.add_one_le_exp (tilt k t)])

theorem tilt_coeff (hk : t ≤ k) :
    let β := 1 - exp (-tilt k t)
    (1+2*gap k t)*(b k t+1/4) ≤ β*(b k t + 1/2) ∧
    (gap k t + 1/8 / b k t)*(b k t+1/4) ≤ β ∧
    1/2 ≤ β*(b k t-1/4) := by
  intro β
  have bpos := zero_lt_one.trans_le (b_one hk)
  have s := gap_small hk
  have c := gap_mul hk
  have lb : 1-gap k t ≤ β := sub_le_sub_left (tilted hk) _
  have eq : (1:ℝ)/8 / b k t = 4 * gap k t := by
    rw [div_eq_iff bpos.ne']
    linarith
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right lb (by positivity : (0:ℝ) ≤ b k t + 1/2),s,c]
  · linarith only [c,s,lb]
  linarith only [mul_le_mul_of_nonneg_right lb (by linarith [b_one hk] :
    (0:ℝ) ≤ b k t - 1/4),s,c,b_one hk,gap_pos hk]

namespace ClockBounds
variable (H : ClockBounds n k t h m C l D)

include H

theorem small : rate n k t ≤ 1/2 := by
  have t1 : 1 ≤ tilt k t := by unfold tilt; linarith [b_one H.strength]
  linarith only [H.tiny,mul_le_mul_of_nonneg_right t1 (rate_nonneg n k t)]

theorem cuts : l ≤ D := by
  have z := H.time
  have y := H.top
  have a : (0:ℝ) ≤ N n t * logRows t n :=
    mul_nonneg H.rows.le (by linarith [H.log])
  apply Nat.cast_le (α := ℝ) |>.mp
  linarith only [z,y,a,mul_le_mul_of_nonneg_right (b_one H.strength) (Nat.cast_nonneg (α := ℝ) l)]

theorem left_time {w : ℕ} (hw : w ≤ 2*C) :
    logRows t n ≤ (b k t + 1/4:ℝ)*(((l:ℝ)-w)/N n t) := by
  rw [← mul_div_assoc,le_div_iff₀ H.rows,mul_comm (logRows t n)]
  apply H.late.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : (w:ℝ) ≤ 2*C := by exact_mod_cast hw
  exact sub_le_sub_left h _

theorem left_pos {w : ℕ} (hw : w ≤ 2*C) : (0:ℝ) ≤ ((l:ℝ)-w)/N n t := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ) < b k t+1/4)
  exact (zero_le_one.trans H.log).trans (H.left_time hw)

theorem log_empty :
    -((b k t + 1/32:ℝ)/N n t) ≤ Real.log (1-rate n k t) := by
  have h := H.tiny
  have pos : 0 < 1-rate n k t := by linarith [H.small]
  have a : (1-rate n k t)⁻¹ ≤ 1+(b k t + 1/32:ℝ)/N n t := by
    rw [inv_le_iff_one_le_mul₀ pos]
    rw [rate] at h ⊢
    unfold tilt at h
    have hn := H.rows
    rw [← mul_div_assoc,div_le_iff₀ hn] at h
    field_simp
    linarith only [h]
  have g := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at g
  linarith

theorem inverse_mean :
    ((N n t : ℝ)*(1-rate n k t)^l)⁻¹ ≤ exp (-(gap k t * logRows t n)) := by
  have s := gap_small H.strength
  have c := gap_mul H.strength
  have gap_le : (b k t + 1/32:ℝ) ≤ (1-gap k t)*(b k t+1/8) := by
    linarith only [s,c]
  have a := mul_le_mul_of_nonneg_right gap_le (Nat.cast_nonneg (α := ℝ) l)
  have pos : 0 < 1-rate n k t := by linarith [H.small]
  have time : ((b k t + 1/32:ℝ) / N n t)*l ≤ (1-gap k t)*logRows t n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ H.rows]
    linarith only [a,mul_le_mul_of_nonneg_left H.time (show 0 ≤ 1-gap k t by linarith)]
  rw [← Real.exp_log (inv_pos.mpr (mul_pos H.rows (pow_pos pos l))),exp_le_exp,Real.log_inv,
    Real.log_mul H.rows.ne' (pow_pos pos l).ne',Real.log_pow]
  change -(logRows t n + _) ≤ _
  linarith only [time,mul_le_mul_of_nonneg_left H.log_empty (Nat.cast_nonneg (α := ℝ) l)]

end ClockBounds
end
end Designs.Draw
