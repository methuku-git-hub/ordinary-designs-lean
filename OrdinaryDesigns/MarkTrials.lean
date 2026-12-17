module

public import OrdinaryDesigns.ReferenceSample
public import OrdinaryDesigns.ArrivalBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A : Finset α} {I : Finset ι} {V : ι → Finset α}
  {P : ι → Finset α → Prop} {p a s δ C : ℝ} {n : ℕ}

open Coin Poisson

variable {f g : Finset α → Prop} {q : ℝ}

theorem mean_eq {u v : Finset α → ℝ} (eq : ∀ S ⊆ A, u S = v S) :
    mean A p u = mean A p v :=
  sum_congr rfl fun S m => congrArg (_ * ·) (eq S (mem_powerset.mp m))

/-- Marking independently inside a Bernoulli sample multiplies the
inclusion probabilities, even when the test uses the whole marked set. -/
theorem thin (A : Finset α) (p q : ℝ) (f : Finset α → Prop) :
    mean A p (fun S => pr S q f) = pr A (p*q) f := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [mean,atom]
  | @insert x A no ih =>
    have h : mean A p (fun S => pr (insert x S) q f) =
        mean A p (fun S => (1-q)*pr S q f + q*pr S q (place x f)) := by
      apply mean_eq
      intro S sub
      exact pr_insert (fun h => no (sub h)) _ _
    rw [insert_mean no,h,Coin.plus,Coin.linear,Coin.linear,ih,ih,pr_insert no]
    unfold place
    ring

theorem bad_marks (hp : 0 ≤ p) (hs : p ≤ 1) (hq : 0 ≤ q) (qs : q ≤ 1)
    (A : Finset α) (f : Finset α → Prop) (d : ℝ) :
    d * pr A p (fun S => d < pr S q f) ≤ pr A (p*q) f := by
  rw [← thin,← indicator,← linear]
  apply Coin.mono hp hs
  intro S _
  split
  next h => simpa using h.le
  rw [mul_zero]
  exact pr_nonneg hq qs _ _

theorem down_rate (hp : 0 ≤ p) (le : p ≤ q) (hq : q ≤ 1) (A : Finset α)
    (down : Down f) : pr A q f ≤ pr A p f := by
  by_cases b : q = 0
  · rw [show p = q by linarith]
  have h := lt_of_le_of_ne (hp.trans le) (Ne.symm b)
  conv_rhs => rw [← mul_div_cancel₀ p b,← thin]
  rw [← indicator A q]
  apply Coin.mono h.le hq
  intro S _
  split
  next yes =>
    have eq := pr_congr (A := S) (p := p/q) (f := f) (g := fun _ => True)
      (fun _ sub => iff_true_intro (down sub yes))
    rw [eq,pr_true]
  exact pr_nonneg (by positivity) ((div_le_one h).mpr le) _ _

theorem up_rate (hp : 0 ≤ p) (le : p ≤ q) (hq : q ≤ 1) (A : Finset α)
    (up : Monotone f) : pr A p f ≤ pr A q f := by
  have d : Down (fun X => ¬f X) := fun _ _ s h m => h (up s m)
  have b := down_rate hp le hq A d
  rw [pr_compl,pr_compl] at b
  linarith

end
end Designs.Pattern
