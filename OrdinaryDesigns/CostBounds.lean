module

public import OrdinaryDesigns.Exponents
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

def pathFactor (k t C : ℕ) := (2*C + 5*b k t : ℝ)*b k t
def collisionFactor (k t C : ℕ) := (2:ℝ)^(2*t) * (5*b k t*Designs.d k t : ℝ)^C

namespace ClockBounds
variable (H : ClockBounds n k t h m C l D)
include H

theorem upper_rate : (D:ℝ) * rate n k t ≤ 5*logRows t n*b k t := by
  rw [rate,← mul_div_assoc,div_le_iff₀ H.rows]
  linarith only [mul_le_mul_of_nonneg_right H.cap (Nat.cast_nonneg (α := ℝ) (b k t))]

theorem price_le {r : ℕ} (hr : r ≤ 2*C) :
    price n k t D r ≤ pathFactor k t C * logRows t n := by
  have first : (r:ℝ) ≤ 2*C*logRows t n :=
    (show (r:ℝ) ≤ 2*C by exact_mod_cast hr).trans (le_mul_of_one_le_right (by positivity) H.log)
  unfold price pathFactor
  have p := mul_le_mul_of_nonneg_right (add_le_add first H.upper_rate)
    (Nat.cast_nonneg (α := ℝ) (b k t))
  unfold rate at p
  exact p.trans_eq (by ring)

theorem lower_face : (N n (t-1) : ℝ) ≤ N n t := by
  have ht := H.ht
  have hn := H.size
  have h := Nat.choose_le_succ_of_lt_half_left (show t-1 < n / 2 by omega)
  rw [Nat.sub_add_cancel ht] at h
  exact Nat.cast_le.mpr h

theorem factor_rows : (N n t : ℝ)^2 * (n-t:ℕ) ≤ (2:ℝ)^(2*t)* ((n-t:ℕ):ℝ)^C := by
  have ht := H.ht
  have hn := H.size
  have z : (1:ℝ) ≤ (n-t:ℕ) := by exact_mod_cast (by omega : 1 ≤ n-t)
  have le : (N n t : ℝ) ≤ (2*((n-t:ℕ):ℝ))^t := by
    exact_mod_cast (Nat.choose_le_pow n t).trans
      (Nat.pow_le_pow_left (by omega : n ≤ 2*(n-t)) t)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) le 2)
    (Nat.cast_nonneg _)).trans
  rw [← pow_mul,Nat.mul_comm t 2,mul_pow,mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z H.larger) (by positivity)

theorem common_le :
    commonCost n k t C D ≤ collisionFactor k t C * (logRows t n ^ C / ((n-t:ℕ):ℝ)) := by
  have ht := H.ht
  have hn := H.size
  have tp : (0:ℝ) < (n-t:ℕ) := Nat.cast_pos.mpr (by omega)
  let M := 5 * (b k t:ℝ)*Designs.d k t
  have bound : (D:ℝ) * (rate n k t * (Designs.d k t/((n-t:ℕ):ℝ))) ≤
      (M*logRows t n)/((n-t:ℕ):ℝ) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right H.upper_rate (by positivity :
      (0:ℝ) ≤ Designs.d k t / ((n-t:ℕ):ℝ))).trans_eq (by unfold M; ring)
  rw [commonCost,← mul_assoc,← sq]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (rate_nonneg _ _ _) (by positivity))) bound C)
    (sq_nonneg _)).trans
  rw [div_pow,mul_pow,collisionFactor]
  have hp := H.factor_rows
  have lp := zero_le_one.trans H.log
  change _ ≤ ((2:ℝ)^(2*t) * M^C) * _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ M^C*logRows t n^C by
      unfold M; positivity),hp]

end ClockBounds
end
end Designs.Draw
