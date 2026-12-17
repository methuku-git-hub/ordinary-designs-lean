module

public import OrdinaryDesigns.TapeTransfer
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

theorem extra_le {N : ℕ} (small : 8*N*x ≤ (m:ℝ)) (big : 16 ≤ m) :
    extra N m 2 x ≤ 1/4 := by
  have h := add_one_le_exp (-log 2)
  rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2)] at h
  have l : 1/2 ≤ log 2 := by linarith
  have ml := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg m : (0:ℝ) ≤ _)
  have eq : (2:ℝ)⁻¹^m = exp (m*(-log 2)) := by
    rw [exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ) < 2)]
  have b : (16:ℝ) ≤ m := by exact_mod_cast big
  rw [extra,eq,← exp_add]
  apply le_trans (exp_le_exp.mpr
    (show m*(-log 2) + 2*N*x ≤ -(3:ℝ) by linarith))
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [add_one_le_exp 3]

theorem mult_lower (hn : 2*w ≤ n) (m : t ≤ U.card) :
    n^w ≤ 2^w*n^t*multiplicity n t U := by
  have le : U.card ≤ w := by simpa using card_le_univ U
  have r := Nat.pow_sub_le_descFactorial n w
  have z : n^w ≤ 2^w*n.descFactorial w := by
    apply le_trans _ (Nat.mul_le_mul_left _ r)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  rw [mul_assoc]
  apply z.trans
  apply Nat.mul_le_mul_left
  apply (Nat.le_mul_of_pos_right _ (Nat.choose_pos m)).trans
  rw [← multiplicity_count (by omega)]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

theorem draw_count (ht : 1 ≤ t) (hn : 32*(b+1) ≤ n) :
    ∃ m, b*m ≤ n^t ∧ 16 ≤ m ∧ n^t ≤ 2*(b+1)*m := by
  let m := n^t/(b+1)
  have low : 32*(b+1) ≤ n^t := hn.trans (Nat.le_self_pow (by omega) n)
  have large : 32 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < b+1)).mpr low
  refine ⟨m,(Nat.mul_le_mul_right _ (Nat.le_succ b)).trans (Nat.mul_div_le _ _),by omega,?_⟩
  have h : n^t < (b+1)*(m+1) := Nat.lt_mul_div_succ _ (by omega)
  exact h.le.trans (by rw [show 2*(b+1)*m = (b+1)*(2*m) by ring]
                       exact Nat.mul_le_mul_left _ (by omega))

def sampleRate (n t : ℕ) (U : Finset (Fin w)) (s θ : ℝ) :=
  rate n t U s / θ

theorem sample_rate_le (sp : 0 ≤ s) (tp : 0 < θ) (le : 2*s ≤ θ)
    (hn : w ≤ n) (m : t ≤ U.card) :
    sampleRate n t U s θ ≤ tick (2*s/θ/multiplicity n t U) := by
  have z : (1:ℝ) ≤ multiplicity n t U := by
    exact_mod_cast (show 1 ≤ multiplicity n t U from multiplicity_pos hn m)
  have small : 2*s/θ/multiplicity n t U ≤ 1 :=
    (div_le_one (by linarith : (0:ℝ) < multiplicity n t U)).mpr ((div_le_one tp).mpr le |>.trans z)
  apply le_trans _ (tick_large (by positivity) small)
  unfold sampleRate rate
  apply (div_le_div_of_nonneg_right (tick_small _) tp.le).trans_eq
  ring

end
end Designs.Trials
