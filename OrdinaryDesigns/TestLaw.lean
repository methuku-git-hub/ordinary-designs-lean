module

public import OrdinaryDesigns.SpoiledPrice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Draw Fourier Signed Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

/-- A finite probability space with positive masses on its support. -/
structure Law (α : Type) where
  support : Finset α
  p : α → ℝ
  positive : ∀ i ∈ support, 0 < p i
  norm : ∑ i ∈ support, p i = 1

variable {μ : Law α} {Q P : α → Prop} {T : Finset ι}

def Law.prob (μ : Law α) (Q : α → Prop) := ∑ i ∈ μ.support, μ.p i * bit (Q i)

theorem Law.prob_nn (μ : Law α) (Q : α → Prop) : 0 ≤ μ.prob Q :=
  sum_nonneg fun i m => mul_nonneg (μ.positive i m).le (bit_pos _)

theorem Law.mono (h : ∀ i ∈ μ.support, Q i → P i) : μ.prob Q ≤ μ.prob P :=
  sum_le_sum fun i m => mul_le_mul_of_nonneg_left (bit_mono (h i m)) (μ.positive i m).le

theorem Law.zero (h : ∀ i ∈ μ.support, ¬ Q i) : μ.prob Q = 0 :=
  sum_eq_zero fun i m => by rw [bit_no (h i m),mul_zero]

theorem Law.cover {V : ι → α → Prop} (h : ∀ i ∈ μ.support, Q i → ∃ j ∈ T, V j i) :
    μ.prob Q ≤ ∑ j ∈ T, μ.prob (V j) := by
  unfold Law.prob
  rw [sum_comm (s := T)]
  apply sum_le_sum
  intro i m
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (bit_exists (h i m)) (μ.positive i m).le

theorem Law.cost (μ : Law α) (T : Finset ι) (v : ι → ℝ) (V : ι → α → Prop) :
    ∑ i ∈ μ.support, μ.p i * ∑ j ∈ T, v j * bit (V j i) =
      ∑ j ∈ T, v j * μ.prob (V j) := by
  simp only [Law.prob,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem Law.cover_bound {V : ι → α → Prop} {z : ℝ}
    (h : ∀ i ∈ μ.support, Q i → ∃ j ∈ T, V j i)
    (bound : ∀ j ∈ T, μ.prob (V j) ≤ z) :
    μ.prob Q ≤ T.card * z :=
  (Law.cover h).trans ((sum_le_sum bound).trans_eq (by rw [sum_const,nsmul_eq_mul]))

end
end Designs.Testing
