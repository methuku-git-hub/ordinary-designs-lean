module

public import OrdinaryDesigns.PolymerMobius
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

def restricted (D : Model α β) (w : β → ℂ) (P : Finset β → Prop) (I : Finset α) :=
  ∑ U ∈ D.families I with P U, ∏ p ∈ U, w p

theorem expand (D : Model α β) (w : β → ℂ) (P : Finset β → Prop) (I : Finset α) :
    D.restricted w P I = ∑ U ∈ D.families I, mu P U * (∏ p ∈ U, w p) *
      D.Z w (I \ D.zone U) := by
  let a := fun U V : Finset β => if U ⊆ V then mu P U * (∏ p ∈ V, w p) else 0
  calc
    _ = ∑ V ∈ D.families I, ∑ U ∈ D.families I, a U V := by
      rw [restricted,sum_filter]
      apply sum_congr rfl
      intro V hv
      have eq : ((D.families I).filter fun U => U ⊆ V) = V.powerset := by
        ext U
        simp only [mem_filter,mem_powerset]
        exact ⟨And.right,fun s => ⟨down hv s,s⟩⟩
      unfold a
      rw [← sum_filter,eq,← sum_mul,invert]
      simp [indicator]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro U hu
      unfold a
      rw [← sum_filter,← mul_sum,fixed w hu,mul_assoc]

def corrections (D : Model α β) (P : Finset β → Prop) (I : Finset α) :=
  (D.families I).filter fun U => U ≠ ∅ ∧ mu P U ≠ 0

theorem difference (D : Model α β) (w : β → ℂ) {P : Finset β → Prop} (e : P ∅)
    (I : Finset α) :
    D.restricted w P I - D.Z w I =
      ∑ U ∈ D.corrections P I, mu P U * (∏ p ∈ U, w p) * D.Z w (I \ D.zone U) := by
  have eq : D.corrections P I ⊆ (D.families I).erase ∅ :=
    fun _ h => mem_erase.mpr ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).1⟩
  rw [expand,← add_sum_erase _ _ empty_mem]
  simp only [mu_empty,indicator,e,ite_true,prod_empty,one_mul,zone,biUnion_empty,
    sdiff_empty,add_sub_cancel_left]
  symm
  apply sum_subset eq
  intro U hu no
  have z : mu P U = 0 := by
    by_contra ne
    exact no (mem_filter.mpr ⟨(mem_erase.mp hu).2,(mem_erase.mp hu).1,ne⟩)
  rw [z,zero_mul,zero_mul]

theorem nonvanishing {w : β → ℂ} {c : ℝ} {P : Finset β → Prop}
    (hc : 1 ≤ c) (light : D.Light w c) (e : P ∅)
    (small : ∑ U ∈ D.corrections P I,
      (2:ℝ)^U.card * (∏ p ∈ U, ‖w p‖) * c^(D.zone U).card < 1) :
    D.restricted w P I ≠ 0 := by
  obtain ⟨ne,ratio⟩ := deletion hc light I
  have cp := zero_le_one.trans hc
  have each (U) (_ : U ∈ D.corrections P I) :
      ‖mu P U * (∏ p ∈ U, w p) * D.Z w (I \ D.zone U)‖ ≤
        (2:ℝ)^U.card * (∏ p ∈ U, ‖w p‖) * c^(D.zone U).card * ‖D.Z w I‖ := by
    rw [norm_mul,norm_mul,norm_prod,mul_assoc _ (c^_)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mu_bound _ _)
      (prod_nonneg fun _ _ => norm_nonneg _)) (ratio _)
      (norm_nonneg _) (mul_nonneg (by positivity) (prod_nonneg fun _ _ => norm_nonneg _))
  have h := (norm_sum_le _ _).trans (sum_le_sum each)
  rw [← sum_mul,← difference D w e I] at h
  have a := h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr ne) small)
  intro bad
  rw [bad,zero_sub,norm_neg] at a
  exact a.false

end Model

end
end Designs.Polymer
