module

public import OrdinaryDesigns.Conditioning

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {α γ : Type} {n k t m h : ℕ} {a : Schedule h}

abbrev Pair (n k t m : ℕ) (a : Schedule h) := Batch n k t m a × Batch n k t m a

/-- A finite check on the choice of coordinates. The record may be held
fixed while the unused entries are overwritten, and writing the old entries
back restores the original tape. No probability law is assumed here. -/
def Replaceable (A : Finset α) (D : α → γ) (E : α → Family n t) (Y : α → Pair n k t m a) :
    Prop :=
  ∃ write : α → Pair n k t m a → α, ∀ z ∈ A, reserved (E z) (Y z).2 ∧
    ∀ y, reserved (E z) y.2 → write z y ∈ A ∧ D (write z y) = D z ∧
      Y (write z y) = y ∧ write (write z y) (Y z) = z

/-- Fixing one value of the reserved coordinates trivializes each record
fibre as a product. The unknown multiplicity cancels later. -/
theorem reserved_law {A : Finset α} {D : α → γ} {E : α → Family n t}
    {Y : α → Pair n k t m a} (fixed : ∀ z w, D z = D w → E z = E w)
    (slots : Replaceable A D E Y) : ReservedLaw A D E Y := by
  obtain ⟨write,ok⟩ := slots
  intro z hz
  let W := fiber A D (D z)
  let W₀ := W.filter fun x => Y x = Y z
  let R := (univ : Finset (Batch n k t m a)) ×ˢ (univ : Finset (Batch n k t m a)).filter (reserved (E z))
  refine ⟨W₀.card,fun T => ?_⟩
  rw [← card_product]
  have take (x : α) (hx : x ∈ W) : Y x ∈ R := by
    obtain ⟨hA,eq⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
      (fixed x z eq) ▸ (ok x hA).1⟩⟩
  have put (x : α) (hx : x ∈ W) (y : Pair n k t m a) (hy : y ∈ R) :
      write x y ∈ W ∧ Y (write x y) = y ∧ write (write x y) (Y x) = x := by
    obtain ⟨hA,eq⟩ := mem_filter.mp hx
    have r := (mem_filter.mp (mem_product.mp hy).2).2
    rw [← fixed x z eq] at r
    obtain ⟨hA',hD',e,back⟩ := (ok x hA).2 y r
    exact ⟨mem_filter.mpr ⟨hA',hD'.trans eq⟩,e,back⟩
  have rz := take z (mem_filter.mpr ⟨hz,rfl⟩)
  apply card_bij' (fun x _ => (write x (Y z),Y x)) (fun p _ => write p.1 p.2)
  · intro x hx
    obtain ⟨hw,ht⟩ := mem_filter.mp hx
    obtain ⟨h,e,_⟩ := put _ hw _ rz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h,e⟩,mem_filter.mpr ⟨take _ hw,ht⟩⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨h,e,_⟩ := put _ (mem_filter.mp h1).1 _ (mem_filter.mp h2).1
    exact mem_filter.mpr ⟨h,e.symm ▸ (mem_filter.mp h2).2⟩
  · intro x hx
    exact (put _ (mem_filter.mp hx).1 _ rz).2.2
  intro p hp
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  obtain ⟨_,e,back⟩ := put _ (mem_filter.mp h1).1 _ (mem_filter.mp h2).1
  rw [(mem_filter.mp h1).2] at back
  exact Prod.ext back e

end
end Designs.Draw
