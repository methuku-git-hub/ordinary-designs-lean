module

public import OrdinaryDesigns.WeightedIncidence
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


theorem chord (a x : ℝ) (p : 0 ≤ x) (h : x ≤ 1) :
    exp (a*x) ≤ 1 + (exp a - 1)*x := by
  have s := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ a)
    (sub_nonneg.mpr h) p (sub_add_cancel 1 x)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one,mul_comm x a] at s
  exact s.trans_eq (by ring)

theorem single_moment (ht : t ≤ k) (hn : k ≤ n) (law : Balanced G F w)
    (e : Face n t) (a : ℝ) (h : Face n k → ℝ)
    (pos : ∀ T, 0 ≤ h T) (le : ∀ T, h T ≤ 1) :
    single w e (fun T y => exp (a * if y then h T.val else 0)) ≤
      exp ((exp a - 1) * pointMean w h e) := by
  let g := fun (T : Candidate k e) (y : Bool) => if y then h T.val else 0
  have z (T : Candidate k e) (y : Bool) : exp (a*g T y) ≤ 1 + (exp a-1)*g T y :=
    chord _ _ (by unfold g; split; exact pos _; exact le_rfl)
      (by unfold g; split; exact le _; exact zero_le_one)
  have cmp : single w e (fun T y => exp (a*g T y)) ≤
      single w e (fun T y => 1 + (exp a-1)*g T y) :=
    sum_le_sum fun T _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (z T y) (positive law _ _)
  have eq : single w e (fun T y => 1 + (exp a-1)*g T y) =
      single w e (fun _ _ => 1) + (exp a-1)*single w e g := by
    simp only [single,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  apply cmp.trans
  rw [eq,single_one ht hn]
  change 1 + _ * single w e (fun T y => if y then h T.val else 0) ≤ _
  rw [accepted_sum,add_comm]
  exact add_one_le_exp _

/-- Count accepted entries with their multiplicity. -/
def score (h : Face n k → ℝ) (x : Lists n k t m) (z : Bits n t m) :=
  ∑ e, ∑ j, if z e j then h (x e j).val else 0

theorem moment (ht : t ≤ k) (hn : k ≤ n) (law : Balanced G F w) (a : ℝ) (h : Face n k → ℝ)
    (pos : ∀ T, 0 ≤ h T) (le : ∀ T, h T ≤ 1) :
    avg w (fun (x : Lists n k t m) z => exp (a*score h x z)) ≤
      exp ((exp a-1) * (∑ e : Face n t, ∑ _j : Fin m, pointMean w h e)) := by
  let f (e : Face n t) (_ : Fin m) (T : Candidate k e) (v : Bool) := exp (a * if v then h T.val else 0)
  simp only [score,mul_sum,Real.exp_sum]
  rw [factorization w f]
  have safe (e : Face n t) (j : Fin m) : 0 ≤ single w e (f e j) :=
    single_nonneg law _ _ fun _ _ => (exp_pos _).le
  apply prod_le_prod₀ (fun e _ => prod_nonneg fun j _ => safe e j)
  exact fun e _ => prod_le_prod₀ (fun j _ => safe e j)
    (fun _ _ => single_moment ht hn law e a h pos le)

end
end Designs.Thin
