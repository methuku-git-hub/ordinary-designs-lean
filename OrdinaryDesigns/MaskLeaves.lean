module

public import OrdinaryDesigns.MaskSupply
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

def leaves (n t : ℕ) (ε : ℝ) :=
  (univ : Family n t).powerset.filter fun Z => (Z.card:ℝ) ≤ ε*(n:ℝ)^t

theorem leaves_ne (n t : ℕ) (ep : 0 < ε) : (leaves n t ε).Nonempty :=
  ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),by rw [card_empty,Nat.cast_zero]; positivity⟩⟩

theorem count_leaves (n t : ℕ) (ap : 0 ≤ a) (ε : ℝ) :
    ((leaves n t ε).card:ℝ) ≤ exp ((exp (-a)+a*ε)*(n:ℝ)^t) := by
  let U : Family n t := univ
  have each (Z : Family n t) (m : Z ∈ leaves n t ε) :
      exp (-(a*ε*(n:ℝ)^t)) ≤ ∏ _ ∈ Z, exp (-a) := by
    rw [prod_const,← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (mem_filter.mp m).2 ap]
  have c := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at c
  apply le_of_mul_le_mul_right _ (exp_pos (-(a*ε*(n:ℝ)^t)))
  apply c.trans
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ U.powerset)
    (fun _ _ _ => prod_nonneg (fun _ _ => (exp_pos _).le))).trans
  rw [← prod_one_add,prod_const,← exp_add,show (exp (-a)+a*ε)*(n:ℝ)^t +
    -(a*ε*(n:ℝ)^t) = (n:ℝ)^t*exp (-a) by ring]
  have l : 1+exp (-a) ≤ exp (exp (-a)) := by rw [add_comm]; exact add_one_le_exp _
  apply (pow_le_pow_left₀ (by positivity) l _).trans
  rw [← exp_nat_mul,exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold U
  rw [card_univ,face_count,N]
  exact_mod_cast Nat.choose_le_pow _ _

theorem few_leaves (cp : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n t, ((leaves n t ε).card:ℝ) ≤ exp (c*(n:ℝ)^t) := by
  obtain ⟨a,u,p⟩ := ((tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (half_pos cp))).and (eventually_gt_atTop 0)).exists
  change exp (-a) < c/2 at u
  refine ⟨c/2/a,by positivity,fun n t => (count_leaves n t p.le _).trans ?_⟩
  rw [exp_le_exp,mul_div_cancel₀ _ p.ne']
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end Designs.Masks
