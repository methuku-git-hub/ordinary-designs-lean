module

public import OrdinaryDesigns.AnchorDegrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section

variable {n t k j r : ℕ} {R S U : Finset (Fin n)} {x : Fin n}
  {v : Face n t → ℤ} {a : Finset (Fin n) → ℤ}

def unitRow (e y : Face n t) : ℤ := if y = e then 1 else 0

theorem Anchors.expand (h : Anchors R r a) (e : Face n t)
    (free : Disjoint e.val R) :
    ∑ S ∈ e.val.powerset, vector a t S = unitRow e := by
  funext y
  rw [Finset.sum_apply,unitRow]
  by_cases eq : y = e
  · subst y
    rw [ite_eq_left rfl,sum_eq_single_of_mem e.val (mem_powerset.mpr (Subset.refl _))]
    · simp [vector,h.one]
    intro S m ne
    by_contra bad
    have inc := h.inside bad
    apply ne
    apply Subset.antisymm (mem_powerset.mp m)
    intro x hx
    exact (mem_union.mp (inc hx)).resolve_left (disjoint_left.mp free hx)
  rw [ite_eq_right eq]
  have sub : ¬e.val ⊆ y.val := fun b => eq
    (Subtype.ext (eq_of_subset_of_card_le b (y.property.trans e.property.symm).le).symm)
  obtain ⟨x,j,no⟩ := not_subset.mp sub
  cases t with
  | zero =>
    have z : e.val = ∅ := card_eq_zero.mp e.property
    exact False.elim (notMem_empty _ (z ▸ j))
  | succ t =>
    let X := e.val.erase x
    have p : x ∉ X := notMem_erase _ _
    have s : insert x X = e.val := insert_erase j
    rw [← s,sum_powerset_insert p,← sum_add_distrib]
    apply sum_eq_zero
    intro S m
    rw [h.insert_vector (disjoint_left.mp free j)
      (fun b => p (mem_powerset.mp m b)),Pi.sub_apply,lift,dite_eq_right no,zero_sub]
    simp

theorem Anchors.recover (h : Anchors R r a) (e : Face n t)
    (free : Disjoint e.val R) :
    unitRow e - ∑ S ∈ e.val.powerset.erase e.val, vector a t S = vector a t e.val := by
  rw [← h.expand e free,← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl _)),add_sub_cancel_right]

theorem Anchors.top (h : Anchors R r a) (le : t ≤ r) (e : Face n t)
    (free : Disjoint e.val R) (k : ℕ) : Integral k (vector a t e.val) := by
  have b := h.integral (k := k) le free e.property.le
  simpa [L,e.property] using b

end
end Designs.Signed
