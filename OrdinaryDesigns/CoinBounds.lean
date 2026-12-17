module

public import OrdinaryDesigns.CoinMean
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Coin
open Finset Real
open scoped Classical
noncomputable section

variable {α ι : Type} {A : Finset α} {I S T : Finset ι}
    {P : ι → Finset α → Prop} {p β : ℝ}

variable {f : Finset α → ℝ} {c : α → ℝ}

/-- Exponential cost of exposing one biased bit. -/
theorem bit_cost {d y x : ℝ} (hp : 0 ≤ p) (close : |y-x| ≤ d) (le : d ≤ 1) :
    (1-p)*exp x + p*exp y ≤ exp ((1-p)*x + p*y + p*d^2) := by
  have t := (abs_le.mp (abs_exp_sub_one_sub_id_le (close.trans le))).2
  have sq : (y-x)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) close 2
  have h : 1-p+p*exp (y-x) ≤ exp (p*(y-x+d^2)) := by
    apply le_trans _ (add_one_le_exp _)
    have q : exp (y-x) ≤ (y-x+d^2)+1 := by linarith only [t,sq]
    linarith only [mul_le_mul_of_nonneg_left q hp]
  have z := mul_le_mul_of_nonneg_right h (exp_pos x).le
  rw [add_mul,mul_assoc,← exp_add,sub_add_cancel,← exp_add] at z
  exact z.trans_eq (congrArg exp (by ring))

def Changes (A : Finset α) (c : α → ℝ) (f : Finset α → ℝ) :=
  ∀ x ∈ A, ∀ D, |f (insert x D)-f D| ≤ c x

theorem mean_distance {g : Finset α → ℝ} {d : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (close : ∀ D, |g D-f D| ≤ d) :
    |mean A p g - mean A p f| ≤ d := by
  have upper : mean A p g ≤ mean A p (fun D => f D + d) :=
    mono hp hp' fun D _ => by linarith [(abs_le.mp (close D)).2]
  have lower : mean A p f ≤ mean A p (fun D => g D + d) :=
    mono hp hp' fun D _ => by linarith [(abs_le.mp (close D)).1]
  rw [plus,constant] at upper lower
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bounded (hp : 0 ≤ p) (hp' : p ≤ 1)
    (close : Changes A c f) (small : ∀ x ∈ A, c x ≤ 1) :
    mean A p (fun D => exp (f D)) ≤ exp (mean A p f + ∑ x ∈ A, p*(c x)^2) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [mean,atom]
  | @insert x A hx ih =>
    let g := fun D => f (insert x D)
    have size := fun y (hy : y ∈ A) => small y (mem_insert_of_mem hy)
    have rest : Changes A c f := fun y hy => close y (mem_insert_of_mem hy)
    have other : Changes A c g := by
      intro y hy D
      unfold g
      rw [insert_comm]
      exact rest y hy _
    have lo := ih rest size
    have hi := ih other size
    have pay := bit_cost hp (mean_distance (A := A) hp hp'
      (close x (mem_insert_self _ _))) (small x (mem_insert_self _ _))
    rw [insert_mean hx,insert_mean hx,sum_insert hx,add_comm (p*c x^2)]
    apply (add_le_add (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left hi hp)).trans
    rw [exp_add,exp_add (mean A p g),← mul_assoc,← mul_assoc,← add_mul]
    apply (mul_le_mul_of_nonneg_right pay (exp_pos _).le).trans_eq
    rw [← exp_add]
    congr 1; ring

end
end Designs.Coin
