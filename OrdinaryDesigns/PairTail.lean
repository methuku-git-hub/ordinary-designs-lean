module

public import OrdinaryDesigns.PairCost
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

def cap (t M : ℕ) := 2*(M+t+t+1)

theorem pair_rare (hk : t < k) (hn : 2*k ≤ n) (mp : 0 < m) (law : Balanced G F w)
    (short : m^2 ≤ n) (big : 2*(b k t:ℝ)*d k t ≤ log n)
    (e f : Face n t) (M : ℕ) :
    prob w (fun (x : Lists n k t m) z => e ≠ f ∧ (cap t M:ℝ) < pairCount x z e f) ≤
      error n (M+t+t) := by
  have p := tilt mp short
  have pos : 0 ≤ log n - log m := by linarith [log_natCast_nonneg n]
  by_cases ne : e = f
  · have z : prob w (fun (x : Lists n k t m) z => e ≠ f ∧ (cap t M:ℝ) < pairCount x z e f) = 0 :=
      by simp [prob,ne,avg]
    rw [z]
    exact (exp_pos _).le
  apply (chi_tail hk.le (by omega) law (pair k e f) (u := (log n-log m)*(cap t M:ℝ))
      (log n-log m) _ (fun _ _ h => mul_le_mul_of_nonneg_left h.2.le pos)).trans
  apply exp_le_exp.mpr
  have costle := (pair_cost hk hn mp law ne).trans big
  have times := mul_le_mul_of_nonneg_right p
    (show (0:ℝ) ≤ ((M+t+t:ℕ):ℝ)+1 from by positivity)
  unfold cap
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  linarith only [times,costle]

def Codegrees (C : ℕ) (x : Lists n k t m) (z : Bits n t m) :=
  ∀ e f, e ≠ f → pairCount x z e f ≤ C

theorem pair_bound (hk : t < k) (hn : 2*k ≤ n) (mp : 0 < m) (law : Balanced G F w)
    (short : m^2 ≤ n) (big : 2*(b k t:ℝ)*d k t ≤ log n) (M : ℕ) :
    prob w (fun (x : Lists n k t m) z => ¬Codegrees (cap t M) x z) ≤ error n M := by
  let P := fun e f (x : Lists n k t m) z => e ≠ f ∧ (cap t M:ℝ) < pairCount x z e f
  have pn : 0 < n := by omega
  apply rows_union pn law _ (fun e x z => ∃ f, P e f x z)
  · intro x z bad
    unfold Codegrees at bad
    push Not at bad
    exact bad
  intro e
  exact rows_union pn law _ (P e) (fun _ _ h => h)
    (fun f => pair_rare hk hn mp law short big e f M)

end
end Designs.Thin
