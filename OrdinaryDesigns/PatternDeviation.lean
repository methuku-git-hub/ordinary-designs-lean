module

public import OrdinaryDesigns.HitPairs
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

variable {u : ℝ}

/-- Simultaneous presence indicators, with a uniform bound on the
difference between the mean at any site and its reference probability. -/
theorem deviation (hp : 0 ≤ p) (hp' : p ≤ 1) (up : 0 < u) (cp : 0 ≤ C)
    (one : C*u ≤ 1) (budget : 2*C^2*u ≤ δ)
    (ne : I.Nonempty) (use : Uses I V P)
    (small : ∀ i ∈ I, p*((V i).card:ℝ) ≤ C)
    (rare : ∀ x ∈ A, n*((hits I V x).card:ℝ) ≤ C*I.card)
    (low : ∀ i ∈ I, s ≤ pr A p (P i))
    (high : ∀ i ∈ I, pr A p (P i) ≤ s+δ) :
    pr A p (fun X => ¬((s-δ)*I.card ≤ count I P X ∧
      count I P X ≤ (s+2*δ)*I.card)) ≤ 2*exp (-(u*δ/2*n)) := by
  let R := fun i X => ¬P i X
  have uses : Uses I V R := fun i m x h X => not_congr (use i m x h X)
  have lo (i) (h : i ∈ I) : 1-(s+δ) ≤ pr A p (R i) := by
    unfold R
    rw [pr_compl]
    exact sub_le_sub_left (high i h) _
  let Z := fun X => count I P X < (s-δ)*I.card
  let Y := fun X => count I R X < (1-(s+δ)-δ)*I.card
  have cover (X) (bad : ¬((s-δ)*I.card ≤ count I P X ∧ count I P X ≤ (s+2*δ)*I.card))
      (out : ¬Z X) : Y X := by
    have eq : count I P X + count I R X = I.card := by
      rw [count,count,← sum_add_distrib]
      have b (i) (_ : i ∈ I) : bit (P i X) + bit (R i X) = 1 := by
        by_cases h : P i X <;> simp [bit,R,h]
      rw [sum_congr rfl b,sum_const,nsmul_eq_mul,mul_one]
    have h := lt_of_not_ge fun e => bad ⟨le_of_not_gt out,e⟩
    unfold Y
    linarith
  rw [pr_split A p _ Z,two_mul (exp _)]
  apply add_le_add
  · apply le_trans _ (sparse_tail hp hp' up cp one budget ne use small rare low)
    exact pr_mono hp hp' fun _ _ h => h.2
  apply le_trans _ (sparse_tail hp hp' up cp one budget ne uses small rare lo)
  exact pr_mono hp hp' fun X _ h => cover X h.1 h.2

end
end Designs.Pattern
