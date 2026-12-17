module

public import OrdinaryDesigns.Charge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

variable {a B : ℝ}

/-- Quantitative slack for the conditional local lemma. -/
structure Feasible (C : ℕ) (B D ε θ δ p a : ℝ) : Prop extends Scale C B D ε θ δ p where
  tiny : 8*p^2 ≤ 1
  cheap : price B θ p ≤ p/2
  tilt : 0 < a
  range : a*(B*C) ≤ 1
  variance : 4*B*(a*(B*C))^2 ≤ a*δ/4
  charge : price B θ p * (4*B) ≤ a*δ/4*p
  tail : exp (-(a*δ*θ/2)*D) ≤ p^2

theorem Feasible.pays (s : Feasible C B D ε θ δ p a) :
    4*B*D^2*(p*(a*(B*C))^2) - a*(δ*θ*D) + price B θ p*(4*B*D^2) ≤
      -(a*δ*θ/2)*D := by
  have v : 4*B*D^2*(p*(a*(B*C))^2) ≤ a*δ/4*(θ*D) := by
    rw [← s.eq]
    linarith only [mul_le_mul_of_nonneg_right s.variance
      (mul_nonneg s.rate (sq_nonneg D))]
  have c : price B θ p*(4*B*D^2) ≤ a*δ/4*(θ*D) := by
    conv_rhs => rw [← s.eq]
    linarith only [mul_le_mul_of_nonneg_right s.charge (sq_nonneg D)]
  linarith only [v,c]

theorem degree_cost (reg : Regular C ε D G F X E u)
    (s : Feasible C (b k t) D ε θ δ p a) (hv : v ∈ G) :
    pr E p (bad E u p (δ*θ*D) (.inr v)) * exp (price (b k t) θ p *
      (relevant E u (Sum.inr v)).card) ≤ 1-exp (-(8*p^2)) := by
  have pos : 0 ≤ price (b k t) θ p := by
    have := s.step
    have := s.rate
    unfold price weight; positivity
  rw [bad,relevant]
  apply (mul_le_mul_of_nonneg_right (score_tail reg s.positive.le
    (s.small.trans (by norm_num)) hv s.rate s.prob s.tilt.le s.range _)
    (exp_pos _).le).trans
  rw [mul_assoc,← exp_add]
  have cost := mul_le_mul_of_nonneg_left (support_size reg s.positive.le
    (s.small.trans (by norm_num)) hv) pos
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    ((add_le_add (le_refl _) cost).trans s.pays)) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply (mul_le_mul_of_nonneg_left s.tail (by norm_num : (0:ℝ) ≤ 2)).trans
  exact (show 2*p^2 ≤ 8*p^2/2 by nlinarith [sq_nonneg p]).trans
    (Local.price_lower (by positivity) s.tiny)

theorem admissible (reg : Regular C ε D G F X E u)
    (s : Feasible C (b k t) D ε θ δ p a) :
    Local.Admissible E p (8*p^2) (price (b k t) θ p) (tests E u G)
      (bad E u p (δ*θ*D)) (relevant E u) := by
  refine ⟨charges reg s.toScale _,s.rate,s.prob,?_⟩
  rintro (⟨i,j⟩|v) h
  · exact collision_cost s.toScale s.cheap s.tiny _ h
  exact degree_cost reg s (tests_right.mp h)

end
end Designs.Round
