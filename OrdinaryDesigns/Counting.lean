module

public import OrdinaryDesigns.Shared
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs
open Finset
noncomputable section
open scoped Classical

variable {α β γ ι : Type} {n k u : ℕ}

def fiber (Ω : Finset α) (key : α → γ) (c : γ) : Finset α :=
  Ω.filter fun a => key a = c

/-- An exact conditional uniform law on the nonempty observation fibres. -/
def UniformGiven [Fintype β] (Ω : Finset α) (key : α → γ) (X : α → β) : Prop :=
  ∀ a ∈ Ω, ∀ T : Finset β,
    let A := fiber Ω key (key a)
    Fintype.card β * (A.filter fun z => X z ∈ T).card = T.card * A.card

theorem card_by_fibers (Ω : Finset α) (key : α → γ) :
    Ω.card = ∑ c ∈ Ω.image key, (fiber Ω key c).card :=
  card_eq_sum_card_fiberwise (f := key) (fun _ h => mem_image_of_mem _ h)

/-- The event may depend on the data and on the fresh variable. The test set
is constant on each fibre but need not be constant across fibres. -/
theorem conditional_count [Fintype β] {Ω : Finset α} {key : α → γ} {X : α → β}
    (law : UniformGiven Ω key X) (bad : α → Prop)
    (tests : ∀ a ∈ Ω, ∃ T : Finset β, n * T.card ≤ Fintype.card β ∧
      ∀ z ∈ Ω, key z = key a → (bad z ↔ X z ∈ T)) :
    n * (Ω.filter bad).card ≤ Ω.card := by
  have h (c : γ) (hc : c ∈ Ω.image key) :
      n * (fiber (Ω.filter bad) key c).card ≤ (fiber Ω key c).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    obtain ⟨T, bnd, test⟩ := tests a ha
    have eq : fiber (Ω.filter bad) key (key a) =
        (fiber Ω key (key a)).filter (fun z => X z ∈ T) := by
      ext z
      simp only [fiber, mem_filter]
      exact ⟨fun ⟨⟨hz, hb⟩, he⟩ => ⟨⟨hz, he⟩, (test z hz he).mp hb⟩,
        fun ⟨⟨hz, he⟩, ht⟩ => ⟨⟨hz, (test z hz he).mpr ht⟩, he⟩⟩
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos_iff.mpr ⟨X a⟩)
    rw [eq, Nat.mul_left_comm, law a ha T, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ bnd
  have split : (Ω.filter bad).card =
      ∑ c ∈ Ω.image key, (fiber (Ω.filter bad) key c).card :=
    card_eq_sum_card_fiberwise (f := key)
      (fun _ h => mem_image_of_mem _ (mem_filter.mp h).1)
  rw [split, mul_sum]
  exact (sum_le_sum h).trans_eq (card_by_fibers Ω key).symm

/-- One failure probability for the checks, plus at most s/n for the stages. -/
theorem error_budget [DecidableEq α] [Fintype ι] {Ω A : Finset α} (sub : A ⊆ Ω)
    (checks : 2 * u * (Ω \ A).card ≤ Ω.card)
    (large : 2 * u * Fintype.card ι ≤ n)
    (bad : ι → Finset α) (each : ∀ i, n * (bad i).card ≤ A.card) :
    u * ((Ω \ A) ∪ univ.biUnion bad).card ≤ Ω.card := by
  have hb : 2 * u * (univ.biUnion bad).card ≤ Ω.card := by
    by_cases empty : Fintype.card ι = 0
    · have e : (univ : Finset ι) = ∅ := card_eq_zero.mp empty
      simp [e]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero empty)
    rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card ι)]
    apply (Nat.mul_le_mul large card_biUnion_le).trans
    rw [mul_sum]
    exact (sum_le_sum (s := univ) (fun i _ => each i)).trans (by
      rw [sum_const, card_univ, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_left _ (card_le_card sub))
  apply (Nat.mul_le_mul_left u (card_union_le _ _)).trans
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at checks hb
  omega

/-- Average a joint bad set over independent tapes and then freeze one tape. -/
theorem fix_tape {F : Family n k} {T : Finset α} (ne : T.Nonempty)
    (Z : Finset (α × History n k))
    (bound : u * Z.card ≤ (T ×ˢ orders F).card)
    (p : α → History n k → Prop)
    (success : ∀ a ∈ T, ∀ w ∈ orders F, (a, w) ∉ Z → p a w) :
    ∃ a ∈ T, Except u F (p a) := by
  let f := fun a => (orders F).filter fun w => (a, w) ∈ Z
  have cnt : ∑ a ∈ T, (f a).card ≤ Z.card := by
    have sub : ((T ×ˢ orders F).filter fun z => z ∈ Z) ⊆ Z :=
      fun _ hz => (mem_filter.mp hz).2
    have le := card_le_card sub
    rw [card_filter, sum_product] at le
    simpa only [f, card_filter] using le
  have b : ∑ a ∈ T, u * (f a).card ≤ ∑ _a ∈ T, (orders F).card := by
    rw [← mul_sum, sum_const, Nat.nsmul_eq_mul, ← card_product]
    exact (Nat.mul_le_mul_left _ cnt).trans bound
  obtain ⟨a, ha, h⟩ := exists_le_of_sum_le ne b
  exact ⟨a, ha, f a, filter_subset _ _, h,
    fun w hw hz => success a ha w hw (fun he => hz (mem_filter.mpr ⟨hw, he⟩))⟩

end
end Designs
