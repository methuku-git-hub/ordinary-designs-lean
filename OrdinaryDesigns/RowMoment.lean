module

public import OrdinaryDesigns.InteractionMoment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

open Fourier Draw Cut
variable {A : Family n t} {e e' u : Face n t} {H I Y W : Site n}
  {R : Finset (Finset ι)} {ξ : ℝ}

variable {w : Face n t → ℝ} {D : Family n t} {η r : ℝ}

theorem sum_square (G : Family n t) (A : Family n t) (w : Face n t → ℝ) (I : Site n)
    (a : ℝ) :
    ∑ u ∈ G, (∑ e ∈ A, w e * interaction G a I e u)^2 =
      ∑ e ∈ A, w e * ∑ j ∈ A, w j * codegree G a I e j := by
  simp only [sq,sum_mul_sum]
  simp only [codegree,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro u _
  ring

theorem CostBound.cauchy (h : CostBound G b a η) (l : I.card < t) (sub : D ⊆ G)
    (inc : ∀ e ∈ A, I ⊆ e.val) (val : ∀ e ∈ A, 0 ≤ w e ∧ w e ≤ 1) :
    (∑ e ∈ A, w e * ∑ u ∈ D, interaction G a I e u)^2 ≤
      D.card * (mass w A * (momentBound b * reference t a I * mass w A +
        η * (reference t a I)^2)) := by
  let f := fun u => ∑ e ∈ A, w e * interaction G a I e u
  have cs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  simp only [mul_sum (s := D)]
  rw [sum_comm]
  apply cs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg (f _)))
  unfold f
  rw [sum_square,mass,sum_mul]
  exact sum_le_sum fun i m => mul_le_mul_of_nonneg_left (h I l A inc w val _ m) (val i m).1

theorem square_estimate {d x y z M : ℝ} (dp : 0 ≤ d) (xp : 0 ≤ x) (yp : 0 ≤ y)
    (rp : 0 < r) (up : 0 < ξ) (small : M*y ≤ r^2*d)
    (cs : z^2 ≤ y*(x*(M*d*x + 2*r*ξ*d^2))) :
    z ≤ d * (r*x + ξ*y) := by
  have q : z^2 ≤ (d*(r*x+ξ*y))^2 := by
    apply cs.trans
    linarith only [mul_le_mul_of_nonneg_right small (show 0 ≤ d*x^2 by positivity),
      sq_nonneg (d*ξ*y)]
  by_contra! ne
  exact (pow_lt_pow_left₀ ne (by positivity) (by decide : 2 ≠ 0)).not_ge q

theorem CostBound.rows (h : CostBound G b a (2*r*ξ)) (ap : 0 < a)
    (rp : 0 < r) (up : 0 < ξ) (l : I.card < t) (sub : D ⊆ G)
    (inc : ∀ e ∈ A, I ⊆ e.val) (val : ∀ e ∈ A, 0 ≤ w e ∧ w e ≤ 1)
    (small : momentBound b * D.card ≤ r^2*reference t a I) :
    ∑ e ∈ A, w e * ∑ u ∈ D, interaction G a I e u ≤
      reference t a I * (r*mass w A + ξ*D.card) := by
  exact square_estimate (by unfold reference; positivity)
    (sum_nonneg fun i m => (val i m).1) (Nat.cast_nonneg _) rp up small
    (h.cauchy l sub inc val)

end
end Designs.Pattern
