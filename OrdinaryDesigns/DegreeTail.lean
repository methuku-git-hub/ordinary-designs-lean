module

public import OrdinaryDesigns.ThinEvents
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

def count (x : Lists n k t m) (z : Bits n t m) (f : Face n t) :=
  score (fun T => if f.val ⊆ T.val then 1 else 0) x z

def portion (k : ℕ) (S : Family n t) (T : Face n k) : ℝ := (touches S T : ℝ) / b k t

theorem portion_bounds (S : Family n t) (T : Face n k) :
    0 ≤ portion k S T ∧ portion k S T ≤ 1 := by
  have bound : (touches S T : ℝ) ≤ b k t := Nat.cast_le.mpr (touches_le _ _)
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ bound (Nat.cast_nonneg _)⟩

theorem portion_sum (ht : t ≤ k) (law : Balanced G F w)
    {S : Family n t} (sub : S ⊆ G) :
    (∑ e : Face n t, ∑ _j : Fin m, pointMean w (portion k S) e) = (m:ℝ)/2 * S.card := by
  have one (e : Face n t) :
      pointMean w (portion k S) e =
        pointMean w (fun T => touches S T) e * (b k t : ℝ)⁻¹ := by
    simp only [pointMean,portion,div_eq_mul_inv,← mul_assoc,← sum_mul]
  simp only [one,← sum_mul]
  rw [mean_touched law sub]
  have p : 0 < (b k t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  field_simp

theorem sum_counts (x : Lists n k t m) (z : Bits n t m) (S : Family n t) :
    score (portion k S) x z = (∑ f ∈ S, count x z f) / b k t := by
  unfold count score
  rw [sum_comm (s := S),div_eq_mul_inv,sum_mul]
  refine sum_congr rfl ?_
  intro e _
  rw [sum_comm,sum_mul]
  refine sum_congr rfl ?_
  intro j _
  cases z e j <;> simp [portion,touches,div_eq_mul_inv]

/-- A positive tilt tests excesses and a negative tilt tests deficits. -/
def deviant (a : ℝ) (x : Lists n k t m) (z : Bits n t m) (f : Face n t) :=
  a*exp a*((m:ℝ)* b k t/2) ≤ a*count x z f

theorem all_deviate (ht : t ≤ k) (hn : k ≤ n) (law : Balanced G F w)
    {S : Family n t} (sub : S ⊆ G) (m : ℕ) (a : ℝ) :
    prob w (fun (x : Lists n k t m) z => ∀ f ∈ S, deviant a x z f) ≤
      exp (-rate a * (m/2 * (S.card : ℝ))) := by
  apply chernoff ht hn law a (portion k S) (fun T => (portion_bounds _ T).1)
    (fun T => (portion_bounds _ T).2) _ (portion_sum ht law sub)
  intro x z high
  have sum := sum_le_sum (fun f hf => show a * exp a * ((m:ℝ)*b k t/2) ≤ a*count x z f
    from high f hf)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at sum
  rw [sum_counts,← mul_div_assoc,le_div_iff₀
    (Nat.cast_pos.mpr (Nat.choose_pos ht) : 0 < (b k t : ℝ))]
  apply le_trans _ sum
  exact le_of_eq (by ring)

end
end Designs.Thin
