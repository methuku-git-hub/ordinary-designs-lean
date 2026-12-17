module

public import OrdinaryDesigns.BlockTests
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

variable {S : Family n t} {x : Lists n k t m} {z : Bits n t m}

theorem push_cost (ht : t ≤ k) (hn : k ≤ n) (mp : 0 < m) (law : Balanced G F w)
    (R : Family n k) (sub : S ⊆ G) (a : ℝ) :
    budget t m w (fun T =>
      exp (a*portion k S T + log (1+(B n k t:ℝ)/m)*hit R T) - 1) ≤
      (exp a-1)*(m/2*(S.card:ℝ)) + exp |a| * b k t * R.card := by
  have pos : (0:ℝ) < B n k t := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d; omega))
  have nz : 0 < (m:ℝ) := Nat.cast_pos.mpr mp
  apply (budget_mono law m (hit_chord (div_nonneg pos.le nz.le) a S R)).trans
  rw [budget_linear,← budget_eq t m w (portion k S),portion_sum ht law sub]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (hit_budget law m R) (by positivity)).trans_eq
  field_simp

theorem marked_score (ht : t ≤ k) {a : ℝ} (high : S ⊆ marked G a x z) :
    a*exp a*(m/2*(S.card:ℝ)) ≤ a*score (portion k S) x z := by
  have sum := sum_le_sum (fun f hf => show a * exp a * ((m:ℝ)*b k t/2) ≤ a*count x z f
    from (mem_filter.mp (high hf)).2)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at sum
  rw [sum_counts,← mul_div_assoc,le_div_iff₀
    (Nat.cast_pos.mpr (Nat.choose_pos ht) : 0 < (b k t : ℝ))]
  apply le_trans _ sum
  exact le_of_eq (by ring)

/-- A simultaneous upper bound for witnessing blocks and the deviations
of their incident rows. This allows the two tests to share list entries. -/
theorem joint_tail (ht : t ≤ k) (hn : k ≤ n) (mp : 0 < m) (law : Balanced G F w)
    (R : Family n k) (sub : S ⊆ G) (a : ℝ) :
    prob w (fun (x : Lists n k t m) z => R ⊆ sample x z ∧ S ⊆ marked G a x z) ≤
      exp ((exp |a| * b k t + log m - log (B n k t)) * R.card -
        rate a * (m/2*(S.card:ℝ))) := by
  let c := (B n k t:ℝ) / m
  have pos : (0:ℝ) < B n k t := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d; omega))
  have nz : 0 < (m:ℝ) := Nat.cast_pos.mpr mp
  have pc : 0 < c := div_pos pos nz
  have lc : 0 ≤ log (1+c) := log_nonneg (by linarith)
  let h := fun T => a*portion k S T + log (1+c)*hit R T
  let r : ℝ := a*exp a*(m/2*(S.card:ℝ)) + log (1+c)*R.card
  apply le_trans (exponential_test ht hn law h r _ ?_)
  · apply exp_le_exp.mpr
    have cmp : log (B n k t) - log m ≤ log (1+c) := by
      rw [← log_div pos.ne' nz.ne']
      exact log_le_log pc (by linarith)
    have pay := mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg (α := ℝ) R.card)
    apply (sub_le_sub_right (push_cost ht hn mp law R sub a) r).trans
    unfold rate r c
    unfold c at pay
    linarith only [pay]
  intro x z h0
  unfold h
  rw [combo]
  exact add_le_add (marked_score ht h0.2) (mul_le_mul_of_nonneg_left (hit_score h0.1) lc)

end
end Designs.Thin
