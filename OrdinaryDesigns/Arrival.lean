module

public import OrdinaryDesigns.SparseDetection
public import OrdinaryDesigns.Exposure
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Poisson
open Finset Real Filter Topology Draw
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [DecidableEq β] {A B : Finset β} {i : β}
  {f g : Finset β → Prop} {x u p R : ℝ} {m : ℕ}

def tick (x : ℝ) := 1-exp (-x)

def place (i : β) (f : Finset β → Prop) (S : Finset β) := f (insert i S)

def value (A : Finset β) (f : Finset β → Prop) (x : ℝ) :=
  exp (A.card*x) * pr A (tick x) f

theorem tick_pos (h : 0 ≤ x) : 0 ≤ tick x := sub_nonneg.mpr
  (exp_le_one_iff.mpr (by linarith))

theorem tick_le (x : ℝ) : tick x ≤ 1 := sub_le_self _ (exp_pos _).le

theorem tick_small (x : ℝ) : tick x ≤ x := by unfold tick; linarith [add_one_le_exp (-x)]

theorem tick_large (h : 0 ≤ x) (s : x ≤ 1) : x/2 ≤ tick x := by
  have pos := exp_pos x
  rw [tick,exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp x) (show 0 ≤ 1-x/2 by linarith)]

omit [DecidableEq β] in
theorem value_pos (A : Finset β) (f : Finset β → Prop) (h : 0 ≤ x) :
    0 ≤ value A f x := mul_nonneg (exp_pos _).le (pr_nonneg (tick_pos h) (tick_le _) _ _)

theorem value_insert (m : i ∉ A) (f : Finset β → Prop) (x : ℝ) :
    value (insert i A) f x = value A f x + (exp x-1)*value A (place i f) x := by
  rw [value,value,value,pr_insert m,card_insert_of_notMem m,Nat.cast_add,Nat.cast_one,
    add_mul,one_mul,exp_add,tick,exp_neg]
  unfold place
  field_simp
  ring

theorem start (A : Finset β) (f : Finset β → Prop) :
    value A f 0 = bit (f ∅) := by
  induction A using Finset.induction_on with
  | empty => simp [value,bit]
  | @insert i A m ih => simp [value_insert m,ih]

theorem value_deriv (A : Finset β) (f : Finset β → Prop) (x : ℝ) :
    HasDerivAt (value A f) (∑ i ∈ A, value A (place i f) x) x := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    simpa [show value (∅ : Finset β) f = fun _ => bit (f ∅) by
      ext; simp [value,bit]] using hasDerivAt_const x (bit (f ∅))
  | @insert i A m ih =>
    have comm (j) : place i (place j f) = place j (place i f) := by
      funext S; simp only [place,insert_comm j i]
    have same : place i (place i f) = place i f := by funext S; simp [place]
    have eq : value (insert i A) f =
        fun z => value A f z + (exp z-1)*value A (place i f) z :=
      funext (value_insert m f)
    rw [eq,sum_insert m,value_insert m,same]
    have e (j) : value (insert i A) (place j f) x =
        value A (place j f) x + (exp x-1)*value A (place j (place i f)) x := by
      rw [value_insert m,comm]
    simp_rw [e]
    rw [sum_add_distrib,← mul_sum]
    have d := (ih f).add (((Real.hasDerivAt_exp x).sub_const 1).mul (ih (place i f)))
    convert d using 1
    ring

end
end Designs.Poisson
