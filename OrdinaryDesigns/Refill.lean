module

public import OrdinaryDesigns.Lists
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace Designs
open Finset
noncomputable section
open scoped Classical

/-!
## Conditional arrays in Section 4.2

Given the observations, a reserved coordinate is uniform on the restricted
alphabet. Draw a fresh full coordinate. If it is in the restricted alphabet,
exchange the two values. The first output is uniform on the full alphabet,
and every usable output came from a reserved position. Apply this involution
simultaneously to all coordinates. At exceptional rows both inputs are fresh.
-/

variable {n k t h m : ℕ} {a : Schedule h}

abbrev Batch (n k t m : ℕ) (a : Schedule h) := Stage a → Lists n k t m

def eligible (E : Family n t) (e : Face n t) (T : Candidate k e) : Prop :=
  e ∈ E ∨ ∀ f ∈ E, ¬ f.val ⊆ T.val.val

def reserved (E : Family n t) (y : Batch n k t m a) : Prop :=
  ∀ i e r, eligible E e (y i e r)

def replenish (E : Family n t) (z : Batch n k t m a × Batch n k t m a) :
    Batch n k t m a × Batch n k t m a :=
  (fun i e r => if eligible E e (z.1 i e r) then z.2 i e r else z.1 i e r,
   fun i e r => if eligible E e (z.1 i e r) then z.1 i e r else z.2 i e r)

theorem replenish_reserved (E : Family n t) {z : Batch n k t m a × Batch n k t m a}
    (hz : reserved E z.2) : reserved E (replenish E z).2 := by
  intro i e r
  unfold replenish
  dsimp only
  split
  · assumption
  · exact hz i e r

theorem replenish_involution (E : Family n t) {z : Batch n k t m a × Batch n k t m a}
    (hz : reserved E z.2) : replenish E (replenish E z) = z := by
  apply Prod.ext <;> funext i e r <;> by_cases he : eligible E e (z.1 i e r) <;>
    simp [replenish, he, hz i e r]

/-- Exact joint output counts, for arbitrary tests on all stages at once. -/
theorem replenish_count (E : Family n t) (T : Finset (Batch n k t m a)) :
    let R := (univ : Finset (Batch n k t m a)).filter (reserved E)
    (((univ : Finset (Batch n k t m a)) ×ˢ R).filter
      fun z => (replenish E z).1 ∈ T).card = T.card * R.card := by
  intro R
  rw [← card_product]
  apply card_bij (fun z _ => replenish E z)
  · intro z hz
    obtain ⟨h,ht⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨ht, mem_filter.mpr ⟨mem_univ _, replenish_reserved E
      (mem_filter.mp (mem_product.mp h).2).2⟩⟩
  · intro z hz y hy eq
    have h1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hz).1).2).2
    have h2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2
    exact (replenish_involution E (z := z) h1).symm.trans
      ((congrArg (replenish E) eq).trans (replenish_involution E (z := y) h2))
  · intro z hz
    obtain ⟨ht,hr⟩ := mem_product.mp hz
    have h := (mem_filter.mp hr).2
    have inv := replenish_involution E (z := z) h
    refine ⟨replenish E z, mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, replenish_reserved E h⟩⟩, ?_⟩, inv⟩
    rw [inv]
    exact ht

/-- Containment of every usable output, without a probability loss. -/
theorem replenish_usable (F : Family n k) (E : Family n t)
    (z : Batch n k t m a × Batch n k t m a) (G : Family n k)
    (present : ∀ i e r, e ∉ E → (z.2 i e r).val ∉ F → (z.2 i e r).val ∈ G)
    (i : Stage a) : Usable F E ((replenish E z).1 i) G := by
  intro T hT hf no
  obtain ⟨e,_,he⟩ := mem_biUnion.mp hT
  obtain ⟨r,_,eq⟩ := mem_image.mp he
  subst T
  have he' : e ∉ E := fun h => no e h ((replenish E z).1 i e r).property
  have hx : eligible E e ((replenish E z).1 i e r) := Or.inr no
  have hy : (replenish E z).1 i e r = z.2 i e r := by
    by_cases c : eligible E e (z.1 i e r)
    · simp [replenish, c]
    · simp [replenish, c] at hx
  rw [hy] at hf ⊢
  exact present i e r he' hf

end
end Designs
