module

public import OrdinaryDesigns.Arrival
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Poisson
open Finset Real Filter Topology Draw
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [DecidableEq β] {A B : Finset β} {i : β}
  {f g : Finset β → Prop} {x u p R : ℝ} {m : ℕ}

def Down (f : Finset β → Prop) := ∀ ⦃S T⦄, S ⊆ T → f T → f S

theorem Down.next (d : Down f) (i : β) : Down (place i f) :=
  fun _ _ s => d (insert_subset_insert i s)

variable [Fintype α] [Nonempty α]

def occupied (v : α → β) (x : Fin m → α) := univ.image fun i => v (x i)

def miss (v : α → β) (m : ℕ) (f : Finset β → Prop) :=
  Draw.chance fun y : Fin m → α => f (occupied v y)

omit [Fintype α] [Nonempty α] in
theorem occ_cons (v : α → β) (a : α) (y : Fin m → α) :
    occupied v (Fin.cons a y : Fin (m+1) → α) = insert (v a) (occupied v y) := by
  ext i
  simp only [occupied,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨j,e⟩
    cases j using Fin.cases with
    | zero => exact Or.inl (by simpa using e.symm)
    | succ j => exact Or.inr ⟨j,by simpa using e⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨0,by simp⟩
  exact ⟨j.succ,by simp⟩

omit [Nonempty α] in
theorem miss_next (v : α → β) (m : ℕ) (f : Finset β → Prop) :
    miss v (m+1) f = 𝔼 a, miss v m (place (v a) f) := by
  let e : α × (Fin m → α) ≃ (Fin (m+1) → α) := Fin.consEquiv fun _ => α
  have h := Fintype.expect_equiv e
    (fun z => bit (place (v z.1) f (occupied v z.2)))
    (fun y => bit (f (occupied v y))) (fun z => by
      change _ = bit (f (occupied v (Fin.cons z.1 z.2 : Fin (m+1) → α)))
      rw [occ_cons]; rfl)
  rw [← univ_product_univ,expect_product] at h
  exact h.symm

theorem miss_sum (v : α ↪ β) (m : ℕ) (f : Finset β → Prop) :
    ∑ i ∈ univ.image v, miss v m (place i f) =
      ((univ.image v).card:ℝ)*miss v (m+1) f := by
  rw [sum_image v.injective.injOn,card_image_of_injective _ v.injective,card_univ,
    miss_next,Fintype.expect_eq_sum_div_card]
  have h : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_div_cancel₀ _ h.ne']

theorem down_zero (d : Down f) (v : α → β) (m : ℕ) :
    miss v m f ≤ bit (f ∅) := by
  apply expect_le univ_nonempty
  exact fun _ _ => bit_mono (d (empty_subset _))

theorem miss_le (v : α → β) (m : ℕ) (f : Finset β → Prop) : miss v m f ≤ 1 :=
  Draw.chance_le _

end
end Designs.Poisson
