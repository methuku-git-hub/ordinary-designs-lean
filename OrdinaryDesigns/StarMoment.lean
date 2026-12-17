module

public import OrdinaryDesigns.FailureScale
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {κ M s : ℕ} {a : ℝ}

variable {L : ℕ} {c : ℝ}

theorem exp_subsets (R : Family n t) (u : ℝ) :
    ∑ S ∈ R.powerset, exp (u*S.card) ≤ exp (R.card * exp u) := by
  have one (S : Family n t) :
      exp (u*S.card) = ∏ _ ∈ S, exp u := by rw [prod_const,mul_comm,exp_nat_mul]
  simp only [one]
  rw [← prod_one_add,prod_const,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_comm]
  exact add_one_le_exp _

theorem star_local (ht : t ≤ k) (hn : k ≤ n) (law : Balanced G F w)
    (R : Family n t) (cnt : R.card ≤ n) (pc : 0 < c)
    (cost : 8*c*(L:ℝ) ≤ rate a) (large : exp (-rate a/4*m) ≤ c) :
    prob w (fun (x : Lists n k t m) z =>
      n < L*m*(marked G a x z ∩ R).card) ≤ exp (-c*n) := by
  let T := (R.powerset).filter fun S => S ⊆ G ∧ n < L*m*S.card
  let P := fun (S : Family n t) (x : Lists n k t m) z => ∀ f ∈ S, deviant a x z f
  have tail (S : Family n t) (hs : S ∈ T) :
      prob w (P S) ≤ exp (-2*c*n) * exp ((-rate a/4*m)*S.card) := by
    obtain ⟨_,sub,sz⟩ := mem_filter.mp hs
    have h : (n:ℝ) ≤ L*(m:ℝ)*S.card := by exact_mod_cast sz.le
    apply (all_deviate ht hn law sub m a).trans
    rw [← exp_add]
    apply exp_le_exp.mpr
    have pay := mul_le_mul_of_nonneg_right cost
      (show (0:ℝ) ≤ (m:ℝ)*S.card from by positivity)
    linarith only [pay,mul_le_mul_of_nonneg_left h pc.le]
  apply (union law _ T P ?_).trans
  · apply (sum_le_sum tail).trans
    rw [← mul_sum]
    have cut := (sum_le_sum_of_subset_of_nonneg (filter_subset
      (fun S => S ⊆ G ∧ n < L*m*S.card) R.powerset)
      (fun S _ _ => (exp_pos ((-rate a/4*m)*S.card)).le)).trans
      (exp_subsets R (-rate a/4*m))
    apply (mul_le_mul_of_nonneg_left cut (exp_pos _).le).trans
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h := mul_le_mul (Nat.cast_le.mpr cnt) large (exp_pos _).le
      (Nat.cast_nonneg n)
    linarith only [h]
  intro x z wide
  exact ⟨marked G a x z ∩ R,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
    inter_subset_left.trans (filter_subset _ _),wide⟩,
    fun f hf => (mem_filter.mp (mem_inter.mp hf).1).2⟩

end
end Designs.Thin
