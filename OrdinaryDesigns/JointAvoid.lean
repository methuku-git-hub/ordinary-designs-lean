module

public import OrdinaryDesigns.WeightedLemma
public import OrdinaryDesigns.SpanningTests
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Lopsided
open Finset Local Real
open scoped Classical
noncomputable section

variable {α ι : Type} [DecidableEq α] {A : Finset α} {I S T : Finset ι}
  {P : ι → Finset α → Prop} {p : ℝ} {f g : Finset α → Prop}

variable {κ : Type} {J : Finset κ} {Q : κ → Finset α → Prop}
  {R B : ι → Finset α} {C W : κ → Finset α} {b : ι → ℝ} {c : κ → ℝ}
  {u v w z x y : ℝ}

theorem combine (a : Costs I P R B b u v) (d : Costs J Q C W c w z)
    (r : u+w ≤ x) (s : v+z ≤ y) :
    Costs (I.disjSum J) (Sum.elim P Q) (Sum.elim R C) (Sum.elim B W) (Sum.elim b c) x y := by
  constructor
  · rintro (i|j) m
    · exact a.pos i (by simpa using m)
    exact d.pos j (by simpa using m)
  · rintro (i|j) m
    · exact a.uses i (by simpa using m)
    exact d.uses j (by simpa using m)
  · intro i
    have h := (add_le_add (a.yes i) (d.yes i)).trans r
    simpa only [sum_filter,sum_disjSum,Sum.elim_inl,Sum.elim_inr] using! h
  intro i
  have h := (add_le_add (a.no i) (d.no i)).trans s
  simpa only [sum_filter,sum_disjSum,Sum.elim_inl,Sum.elim_inr] using! h

theorem joint_avoid (a : Costs I P R B b u v) (d : Costs J Q C W c w z)
    (r : u+w ≤ x) (s : v+z ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (one : Affordable A p I P R B b x y) (two : Affordable A p J Q C W c x y) :
    ∃ D ⊆ A, avoid P I D ∧ avoid Q J D := by
  have price : Affordable A p (I.disjSum J) (Sum.elim P Q) (Sum.elim R C)
      (Sum.elim B W) (Sum.elim b c) x y := by
    unfold Affordable
    rintro (i|j) m
    · exact one i (by simpa using m)
    exact two j (by simpa using m)
  obtain ⟨D,sub,ok⟩ := (combine a d r s).realise hp hp' price
  exact ⟨D,sub,fun i m => ok (.inl i) (by simpa using m),
    fun i m => ok (.inr i) (by simpa using m)⟩

end
end Designs.Lopsided
