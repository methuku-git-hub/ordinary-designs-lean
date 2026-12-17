module

public import OrdinaryDesigns.ExponentialTest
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

def hit (R : Family n k) (T : Face n k) : ℝ := if T ∈ R then 1 else 0

theorem hit_budget (law : Balanced G F w) (m : ℕ) (R : Family n k) :
    budget t m w (hit R) ≤ m * (b k t:ℝ) / B n k t * R.card := by
  have eq : (∑ T, w T * hit R T) = ∑ T ∈ R, w T := by
    simp [hit]
  unfold budget
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun T (_ : T ∈ R) =>
    wt_le law T) (by positivity))
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem score_sum {ι : Type} (S : Finset ι) (h : ι → Face n k → ℝ)
    (x : Lists n k t m) (z : Bits n t m) :
    score (fun T => ∑ i ∈ S, h i T) x z = ∑ i ∈ S, score (h i) x z := by
  unfold score
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun j _ => ?_
  cases z e j <;> simp

theorem hit_score {R : Family n k} {x : Lists n k t m} {z : Bits n t m}
    (sub : R ⊆ sample x z) : (R.card:ℝ) ≤ score (hit R) x z := by
  have eq : hit R = fun T => ∑ A ∈ R, hit {A} T := by
    funext T
    simp [hit]
  rw [eq,score_sum]
  have single (A : Face n k) (ha : A ∈ R) : 1 ≤ score (hit {A}) x z := by
    obtain ⟨e,he,h⟩ := mem_biUnion.mp (sub ha)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have ok := (mem_filter.mp hj).2
    unfold score
    apply le_trans _ (single_le_sum (fun i _ => sum_nonneg
      fun r _ => by simp only [hit]; split_ifs <;> norm_num) he)
    apply le_trans _ (single_le_sum (fun r _ => by simp only [hit]; split_ifs <;> norm_num)
      (mem_univ j))
    simp [ok,hit]
  simpa using sum_le_sum single

theorem combo (f g : Face n k → ℝ) (a c : ℝ) (x : Lists n k t m) (z : Bits n t m) :
    score (fun T => a*f T+c*g T) x z = a*score f x z+c*score g x z := by
  simp only [score,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  cases z e j <;> simp

theorem hit_chord {c : ℝ} (p : 0 ≤ c) (a : ℝ) (S : Family n t)
    (R : Family n k) (T : Face n k) :
    exp (a*portion k S T + log (1+c)*hit R T) - 1 ≤
      (exp a-1)*portion k S T + (exp |a| * c) * hit R T := by
  obtain ⟨z,h⟩ := portion_bounds S T
  have ch := chord a _ z h
  have norm : exp (a*portion k S T) ≤ exp |a| := exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (le_abs_self a) z).trans
      (mul_le_of_le_one_right (abs_nonneg a) h))
  unfold hit
  split
  · rw [mul_one,mul_one,exp_add,exp_log (by positivity)]
    linarith only [ch,mul_le_mul_of_nonneg_right norm p]
  rw [mul_zero,mul_zero,add_zero,add_zero]
  linarith only [ch]

end
end Designs.Thin
