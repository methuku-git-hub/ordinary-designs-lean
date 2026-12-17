module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

/-- The primitive character of the fixed common residue group. -/
def phase (x : ZMod M) : ℂ := Complex.exp (2 * π * Complex.I * x.val / M)

omit [NeZero M] in
@[simp] theorem phase_zero : phase (0 : ZMod M) = 1 := by simp [phase]

theorem phase_one {x : ZMod M} : phase x = 1 ↔ x = 0 := by
  rw [phase,Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne M),
    ← ZMod.natCast_eq_zero_iff,ZMod.natCast_val,ZMod.cast_id]

theorem phase_add (x y : ZMod M) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add,← add_div,← mul_add,← Nat.cast_add]
  rcases lt_or_ge (x.val+y.val) M with h | h
  · rw [ZMod.val_add_of_lt h]
  rw [ZMod.val_add_val_of_le h,Nat.cast_add,mul_add,add_div,Complex.exp_add,
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := M) (NeZero.ne M) |>.mpr (dvd_refl _),
    mul_one]

omit [NeZero M] in
@[simp] theorem phase_norm (x : ZMod M) : ‖phase x‖ = 1 := by
  have eq : (2 * π * Complex.I * x.val / M : ℂ) =
      ((2 * π * x.val / M : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [phase,eq,Complex.norm_exp_ofReal_mul_I]

theorem phase_sum {α : Type} (S : Finset α) (f : α → ZMod M) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,prod_insert h,phase_add,ih]

def factor (x : ZMod M) : ℂ := (1+phase x)/2

omit [NeZero M] in
@[simp] theorem factor_zero : factor (0 : ZMod M) = 1 := by
  rw [factor,phase_zero]; norm_num

theorem factor_lt {x : ZMod M} (hx : x ≠ 0) : ‖factor x‖ < 1 := by
  have a : 0 < ‖1 - phase x‖^2 := pow_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (Ne.symm (mt phase_one.mp hx)))) 2
  have b : ‖1 + phase x‖^2 + ‖1 - phase x‖^2 = 4 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
      ← Complex.sq_norm (phase x),phase_norm]
    simp only [Complex.normSq_one]
    ring
  rw [factor,norm_div,Complex.norm_ofNat]
  nlinarith

theorem contraction (M : ℕ) [NeZero M] :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x : ZMod M, x ≠ 0 → ‖factor x‖ ≤ r := by
  let f (x : ZMod M) := if x = 0 then (1:ℝ)/2 else ‖factor x‖
  obtain ⟨y,_,hy⟩ := exists_max_image univ f univ_nonempty
  refine ⟨f y,lt_of_lt_of_le ?_ (hy 0 (mem_univ _)),?_,?_⟩
  · norm_num [f]
  · by_cases h : y = 0
    · norm_num [f,h]
    simpa [f,h] using factor_lt h
  intro x hx
  simpa only [f,ite_eq_right hx] using hy x (mem_univ _)

end
end Designs.Fourier
