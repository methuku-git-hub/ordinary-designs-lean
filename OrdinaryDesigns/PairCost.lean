module

public import OrdinaryDesigns.FailureScale
public import OrdinaryDesigns.RowEstimates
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

def pair (k : ℕ) (e f : Face n t) : Family n k :=
  univ.filter fun T => e.val ⊆ T.val ∧ f.val ⊆ T.val

def pairCount (x : Lists n k t m) (z : Bits n t m) (e f : Face n t) :=
  score (hit (pair k e f)) x z

theorem pair_cost (hk : t < k) (hn : 2*k ≤ n) (mp : 0 < m) (law : Balanced G F w)
    {e f : Face n t} (ne : e ≠ f) :
    exp (log n - log m) * budget t m w (hit (pair k e f)) ≤
      2 * (b k t:ℝ) * d k t := by
  have p : (0:ℝ) < B n k t := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d; omega))
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr mp
  have h : n*(pair k e f).card ≤ 2*(B n k t*d k t) := by
    apply (Nat.mul_le_mul_right _ (show n ≤ 2*(n-t) by omega)).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (overlap_bound _ ne hk (by omega))
  have bound : (n:ℝ)*(pair k e f).card ≤ 2*(B n k t*(d k t:ℝ)) := by exact_mod_cast h
  apply (mul_le_mul_of_nonneg_left (hit_budget law m (pair k e f)) (exp_pos _).le).trans
  rw [exp_sub,exp_log pn,exp_log pm]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) (b k t))]

theorem chi_tail (ht : t ≤ k) (hn : k ≤ n) (law : Balanced G F w)
    (R : Family n k) {u : ℝ} (a : ℝ) (E : Event n k t m)
    (high : ∀ x z, E x z → u ≤ a*score (hit R) x z) :
    prob w E ≤ exp (exp a * budget t m w (hit R) - u) := by
  let h := fun T => a*hit R T
  apply (exponential_test ht hn law h u E ?_).trans
  · apply exp_le_exp.mpr
    apply sub_le_sub _ le_rfl
    have eq : exp a * budget t m w (hit R) =
        budget t m w (fun T => exp a*hit R T) := by
      simp only [budget,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    apply budget_mono law m
    intro T
    unfold h hit
    split <;> simp
  intro x z bad
  apply (high x z bad).trans_eq
  simp only [score,h,mul_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun j _ => by cases z e j <;> simp

theorem tilt (mp : 0 < m) (short : m^2 ≤ n) :
    log n ≤ 2 * (log n - log m) := by
  have h : (m:ℝ)^2 ≤ n := by exact_mod_cast short
  have eq := log_le_log (by positivity) h
  rw [log_pow,Nat.cast_ofNat] at eq
  linarith

end
end Designs.Thin
