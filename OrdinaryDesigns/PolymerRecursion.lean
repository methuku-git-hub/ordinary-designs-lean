module

public import OrdinaryDesigns.PolymerFamily
import Mathlib.Algebra.BigOperators.Ring.Finset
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

namespace Model
variable {D : Model α β} {U V : Finset β} {I J : Finset α} {p q : β}

theorem fixed (w : β → ℂ) (a : U ∈ D.families I) :
    (∑ V ∈ D.families I with U ⊆ V, ∏ p ∈ V, w p) =
      (∏ p ∈ U, w p) * D.Z w (I \ D.zone U) := by
  rw [Z,mul_sum]
  symm
  apply sum_bij (fun V _ => U ∪ V)
  · exact fun _ b => mem_filter.mpr ⟨join a b,subset_union_left⟩
  · intro V hV W hW eq
    have b := congrArg (· \ U) eq
    simpa only [union_sdiff_cancel_left (separate hV),union_sdiff_cancel_left (separate hW)]
      using b
  · intro V hV
    obtain ⟨b,s⟩ := mem_filter.mp hV
    exact ⟨V \ U,extract b s,union_sdiff_of_subset s⟩
  exact fun V b => (prod_union (separate b)).symm

def through (D : Model α β) (I : Finset α) (i : α) :=
  D.parts.filter fun p => D.sites p ⊆ I ∧ i ∈ D.sites p

theorem erase_eq (D : Model α β) (I : Finset α) (i : α) :
    D.families (I.erase i) =
      (D.families I).filter fun U => ¬∃ p ∈ D.through I i, p ∈ U := by
  ext U
  rw [mem_filter,mem,mem]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨⟨a,fun p h => ⟨(b _ h).1.trans (erase_subset _ _),(b _ h).2⟩⟩,?_⟩
    rintro ⟨p,h,m⟩
    exact notMem_erase _ _ ((b p m).1 (mem_filter.mp h).2.2)
  rintro ⟨⟨a,b⟩,no⟩
  refine ⟨a,fun p h => ⟨subset_erase.mpr ⟨(b p h).1,?_⟩,(b p h).2⟩⟩
  intro e
  exact no ⟨p,mem_filter.mpr ⟨a h,(b p h).1,e⟩,h⟩

theorem recurse (D : Model α β) (w : β → ℂ) (I : Finset α) (i : α) :
    D.Z w I = D.Z w (I.erase i) + ∑ p ∈ D.through I i, w p * D.Z w (I \ D.ban p) := by
  have single (p) (h : p ∈ D.through I i) :
      w p * D.Z w (I \ D.ban p) = ∑ V ∈ D.families I with p ∈ V, ∏ q ∈ V, w q := by
    obtain ⟨hp,a,_⟩ := mem_filter.mp h
    simpa [zone] using (fixed w ((single_mem (D := D) (I := I) (p := p)).mpr ⟨hp,a⟩)).symm
  rw [sum_congr rfl single,Z,Z,erase_eq,sum_filter]
  simp_rw [sum_filter]
  rw [sum_comm (s := D.through I i),← sum_add_distrib]
  apply sum_congr rfl
  intro U hu
  by_cases h : ∃ p ∈ D.through I i, p ∈ U
  · obtain ⟨p,hp,m⟩ := h
    have diff (q) (hq : q ∈ D.through I i) (ne : q ≠ p) : q ∉ U := fun b =>
      disjoint_left.mp (apart hu b m ne) (mem_filter.mp hq).2.2 (mem_filter.mp hp).2.2
    rw [sum_eq_single_of_mem p hp (fun q hq ne => ite_eq_right (diff q hq ne)),
      ite_eq_left m,ite_eq_right (not_not.mpr ⟨p,hp,m⟩),zero_add]
  rw [ite_eq_left h,sum_eq_zero (fun p hp => ite_eq_right (fun m => h ⟨p,hp,m⟩)),add_zero]

@[simp] theorem at_empty (D : Model α β) (w : β → ℂ) : D.Z w ∅ = 1 := by
  have eq : D.families ∅ = {∅} := by
    ext U
    rw [mem_singleton]
    refine ⟨fun h => ?_,fun e => e ▸ empty_mem⟩
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨x,hx⟩ := D.ne p ((mem.mp h).1 hp)
    exact notMem_empty _ (((mem.mp h).2 _ hp).1 hx)
  simp [Z,eq]

end Model

end
end Designs.Polymer
