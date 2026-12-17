module

public import OrdinaryDesigns.PolymerDeletion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Polymer
open Finset Real
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]

variable {U V : Finset β} {p : β} {P : Finset β → Prop}

def indicator (P : Finset β → Prop) (U : Finset β) : ℂ := if P U then 1 else 0

def mu (P : Finset β → Prop) (U : Finset β) : ℂ :=
  ∑ V ∈ U.powerset, (-1:ℂ)^(U.card - V.card) * indicator P V

omit [DecidableEq β] in
@[simp] theorem mu_empty (P : Finset β → Prop) : mu P ∅ = indicator P ∅ := by simp [mu]

theorem mu_insert (P : Finset β → Prop) (no : p ∉ U) :
    mu P (insert p U) = mu (fun V => P (insert p V)) U - mu P U := by
  unfold mu
  rw [sum_powerset_insert no,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro V hV
  have s := mem_powerset.mp hV
  have no' : p ∉ V := fun a => no (s a)
  have e : U.card+1-V.card = U.card-V.card+1 := by
    have := card_le_card s
    omega
  rw [card_insert_of_notMem no,card_insert_of_notMem no',Nat.add_sub_add_right,e,pow_succ]
  unfold indicator
  ring

theorem invert (P : Finset β → Prop) (U : Finset β) :
    ∑ V ∈ U.powerset, mu P V = indicator P U := by
  induction U using Finset.induction_on generalizing P with
  | empty => simp
  | @insert p U no ih =>
    rw [sum_powerset_insert no]
    have eq (S) (h : S ∈ U.powerset) := mu_insert P (p := p)
      (show p ∉ S from fun a => no (mem_powerset.mp h a))
    rw [sum_congr rfl eq,sum_sub_distrib,add_sub_cancel,ih]
    rfl

omit [DecidableEq β] in
theorem mu_bound (P : Finset β → Prop) (U : Finset β) : ‖mu P U‖ ≤ 2^U.card := by
  unfold mu
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ U.powerset, (1:ℝ) := by
      apply sum_le_sum
      intro V _
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,indicator]
      split <;> simp
    _ = _ := by simp

/-- A nonzero correction requires every component to change eligibility
for some subfamily of the given family. -/
theorem pivotal (hered : ∀ S ⊆ U, ∀ T ⊆ S, P S → P T)
    (ne : mu P U ≠ 0) (hp : p ∈ U) :
    ∃ V ⊆ U.erase p, P V ∧ ¬ P (insert p V) := by
  by_contra! no
  have eq : mu (fun V => P (insert p V)) (U.erase p) = mu P (U.erase p) := by
    apply sum_congr rfl
    intro V hV
    have h := mem_powerset.mp hV
    have s : insert p V ⊆ U := insert_subset hp (h.trans (erase_subset _ _))
    have iff : P (insert p V) ↔ P V :=
      ⟨hered _ s V (subset_insert _ _),no V h⟩
    simp [indicator,iff]
  have a := mu_insert P (notMem_erase p U)
  rw [insert_erase hp,eq,sub_self] at a
  exact ne a

end
end Designs.Polymer
