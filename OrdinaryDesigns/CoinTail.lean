module

public import OrdinaryDesigns.CoinBounds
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

variable {V : Finset α} {d a z : ℝ}

/-- A test depending on at most |V| independent trials, changing by at
most d per trial. The number of other trials does not enter its cost. -/
def LocalChange (V : Finset α) (d : ℝ) (f : Finset α → ℝ) :=
  ∀ x D, |f (insert x D)-f D| ≤ if x ∈ V then d else 0

theorem moment (hp : 0 ≤ p) (hp' : p ≤ 1) (sub : V ⊆ A)
    (h : LocalChange V d f) (scale : |a| * d ≤ 1) :
    mean A p (fun D => exp (a*f D)) ≤
      exp (a*mean A p f + V.card*(p*(|a| * d)^2)) := by
  let c := fun x => if x ∈ V then |a| * d else 0
  have le : Changes A c (fun D => a*f D) := by
    intro x _ D
    rw [← mul_sub,abs_mul]
    apply (mul_le_mul_of_nonneg_left (h x D) (abs_nonneg a)).trans_eq
    unfold c
    split <;> simp
  have short : ∀ x ∈ A, c x ≤ 1 := fun x _ => by unfold c; split <;> simp [scale]
  have eq : ∑ x ∈ A, p*c x^2 = V.card*(p*(|a| * d)^2) := by
    have point (x) : p*c x^2 = if x ∈ V then p*(|a| * d)^2 else 0 := by
      unfold c; split <;> simp
    simp only [point,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,
      nsmul_eq_mul]
  exact (bounded hp hp' le short).trans_eq (by rw [linear,eq])

theorem one_side (hp : 0 ≤ p) (hp' : p ≤ 1) (sub : V ⊆ A)
    (h : LocalChange V d f) (scale : |a| * d ≤ 1) (z : ℝ) :
    pr A p (fun D => z ≤ a*(f D - mean A p f)) ≤
      exp (V.card*(p*(|a| * d)^2) - z) := by
  let P := fun D => z ≤ a*(f D - mean A p f)
  let c := a*mean A p f + z
  have high : exp c * pr A p P ≤ mean A p (fun D => exp (a*f D)) := by
    rw [← indicator,← linear]
    apply mono hp hp'
    intro D _
    split
    · rename_i hd
      unfold P at hd
      rw [mul_one]
      exact exp_le_exp.mpr (by unfold c; linarith only [hd])
    rw [mul_zero]; exact (exp_pos _).le
  apply (mul_le_mul_iff_right₀ (exp_pos c)).mp
  apply (high.trans (moment hp hp' sub h scale)).trans_eq
  rw [← exp_add]
  congr 1; unfold c; ring

theorem two_sides (hp : 0 ≤ p) (hp' : p ≤ 1) (sub : V ⊆ A)
    (h : LocalChange V d f) (pa : 0 ≤ a) (scale : a*d ≤ 1) (z : ℝ) :
    pr A p (fun D => z ≤ |f D - mean A p f|) ≤
      2 * exp (V.card*(p*(a*d)^2) - a*z) := by
  let P := fun (b : Bool) D => a*z ≤ (if b then a else -a)*(f D - mean A p f)
  have each (b) (_ : b ∈ univ) :
      pr A p (P b) ≤ exp (V.card*(p*(a*d)^2) - a*z) := by
    have eq : |if b then a else -a| = a := by cases b <;> simp [abs_of_nonneg pa]
    have t := one_side (a := if b then a else -a) hp hp' sub h (by rw [eq]; exact scale) (a*z)
    rw [eq] at t
    exact t
  apply (pr_union_le hp hp' univ P ?_).trans
  · apply (sum_le_sum each).trans_eq
    simp
  intro D _ e
  by_cases neg : 0 ≤ f D - mean A p f
  · rw [abs_of_nonneg neg] at e
    exact ⟨true,mem_univ _,mul_le_mul_of_nonneg_left e pa⟩
  rw [abs_of_neg (lt_of_not_ge neg)] at e
  exact ⟨false,mem_univ _,by simpa only [P,Bool.false_eq_true,ite_false,neg_mul,mul_neg] using
    mul_le_mul_of_nonneg_left e pa⟩

end
end Designs.Coin
