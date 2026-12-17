module

public import OrdinaryDesigns.Atypical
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

/-- A general exponential test for the accepted list entries. -/
theorem test_single (ht : t ≤ k) (hn : k ≤ n) (e : Face n t) (w h : Face n k → ℝ) :
    single w e (fun T y => exp (if y then h T.val else 0)) ≤
      exp (pointMean w (fun T => exp (h T)-1) e) := by
  have eq (T : Candidate k e) (y : Bool) :
      exp (if y then h T.val else 0) = 1 + (if y then exp (h T.val)-1 else 0) := by
    cases y <;> simp
  simp only [eq,single,mul_add,sum_add_distrib]
  change single w e (fun _ _ => 1) +
    single w e (fun T y => if y then exp (h T.val)-1 else 0) ≤ _
  rw [single_one ht hn,accepted_sum e w (fun T => exp (h T)-1),add_comm]
  exact add_one_le_exp _

def budget (t m : ℕ) (w h : Face n k → ℝ) : ℝ :=
  (m:ℝ)*b k t/2 * ∑ T, w T * h T

theorem budget_eq (t m : ℕ) (w h : Face n k → ℝ) :
    (∑ e : Face n t, ∑ _j : Fin m, pointMean w h e) = budget t m w h := by
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  rw [point_sum,budget]; ring

theorem test_moment (ht : t ≤ k) (hn : k ≤ n) (law : Balanced G F w) (h : Face n k → ℝ) :
    avg w (fun (x : Lists n k t m) z => exp (score h x z)) ≤
      exp (budget t m w (fun T => exp (h T)-1)) := by
  let f (e : Face n t) (_ : Fin m) (T : Candidate k e) (v : Bool) := exp (if v then h T.val else 0)
  rw [← budget_eq]
  simp only [score,Real.exp_sum]
  rw [factorization w f]
  have safe (e : Face n t) (j : Fin m) : 0 ≤ single w e (f e j) :=
    single_nonneg law _ _ fun _ _ => (exp_pos _).le
  apply prod_le_prod₀ (fun e _ => prod_nonneg fun j _ => safe e j)
  exact fun e _ => prod_le_prod₀ (fun j _ => safe e j)
    (fun _ _ => test_single ht hn e w h)

theorem exponential_test (ht : t ≤ k) (hn : k ≤ n) (law : Balanced G F w) (h : Face n k → ℝ)
    (r : ℝ) (E : Event n k t m) (high : ∀ x z, E x z → r ≤ score h x z) :
    prob w E ≤ exp (budget t m w (fun T => exp (h T)-1) - r) := by
  have step (x) (z) : exp r * (if E x z then 1 else 0) ≤ exp (score h x z) := by
    by_cases b : E x z
    · rw [ite_eq_left b,mul_one]; exact exp_le_exp.mpr (high _ _ b)
    rw [ite_eq_right b,mul_zero]
    exact (exp_pos _).le
  apply (mul_le_mul_iff_right₀ (exp_pos r)).mp
  rw [← exp_add,add_sub_cancel]
  apply le_trans _ (test_moment ht hn law h)
  apply le_trans _ (avg_mono law step)
  simp only [prob,avg,mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem wt_nonneg (law : Balanced G F w) (T : Face n k) : 0 ≤ w T := by
  have z := positive law T true
  simp only [atom,ite_true] at z
  linarith

theorem wt_le (law : Balanced G F w) (T : Face n k) : w T ≤ 2 / B n k t := by
  by_cases h : T ∈ legal G F
  · exact (law.bounds T h).2
  rw [law.support _ h]
  positivity

theorem budget_mono (law : Balanced G F w) (m : ℕ) {f g : Face n k → ℝ}
    (le : ∀ T, f T ≤ g T) : budget t m w f ≤ budget t m w g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun T _ =>
    mul_le_mul_of_nonneg_left (le T) (wt_nonneg law T)) (by positivity)

theorem budget_linear (t m : ℕ) (w f g : Face n k → ℝ) (a c : ℝ) :
    budget t m w (fun T => a * f T + c * g T) =
      a * budget t m w f + c * budget t m w g := by
  simp only [budget,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

end
end Designs.Thin
