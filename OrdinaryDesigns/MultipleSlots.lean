module

public import OrdinaryDesigns.WideDraw
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t q H M r D w l κ m : ℕ} {p : Fin l → Family n k}

/-- Allocate one slot to each of the at most q blocks requesting a row.
The slot can depend on the entire target. -/
theorem make_slots (ht : t ≤ k) (hq : 0 < q) {S : Family n k} (bd : delta t S ≤ q) :
    ∃ c : Color n k q, Separate ht S c := by
  let rows (e : Face n t) := S.filter fun T => e.val ⊆ T.val
  have le (e) : Fintype.card ↥(rows e) ≤ q := by
    rw [Fintype.card_coe]
    exact (degree_le_delta S e).trans bd
  let g (e) (u : ↥(rows e)) := Fin.castLE (le e) (Fintype.equivFin _ u)
  let c : Color n k q := fun U =>
    if h : U ∈ S then g (root ht U) ⟨U,mem_filter.mpr ⟨h,incident ht U⟩⟩ else ⟨0,hq⟩
  have eq (e) (U : Face n k) (h : U ∈ S) (r : root ht U = e) :
      c U = g e ⟨U,mem_filter.mpr ⟨h,r ▸ incident ht U⟩⟩ := by
    subst e; simp only [c,dite_eq_left h]
  refine ⟨c,fun U hu V hv h s => ?_⟩
  rw [eq _ _ hu h, eq _ _ hv rfl] at s
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.castLE_injective _ s))

theorem multiple_rank (ht : t ≤ k) {S : Family n k} {c : Color n k q}
    (sep : Separate ht S c) : S.card ≤ q*n^t := by
  calc
    _ ≤ ((univ : Finset (Fin q)) ×ˢ (univ : Family n t)).card := by
      apply card_le_card_of_injOn (fun T => (c T,root ht T))
        (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
      exact fun X hx Y hy e => sep X hx Y hy (congrArg Prod.snd e) (congrArg Prod.fst e)
    _ ≤ _ := by
      rw [card_product,card_univ,card_univ,Fintype.card_fin,face_count]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

theorem multiple_loss (ht : t ≤ k) (pos : 0 < n) (tp : 1 ≤ t) (hq : 1 ≤ q)
    (hd : 0 < D) (hw : w = width H M D) (hp : WideTests t H p)
    (hH : 1 ≤ H) (loads : ∀ i, delta t (p i) ≤ q) :
    penalty n M (q*n^t) D * (∑ x : Lists n k t (q*w),
      (univ.filter fun i => failsWide p (q*n^t/D) i x).card)
      ≤ Fintype.card (Lists n k t (q*w)) * l := by
  choose c sep using fun i => make_slots ht hq (loads i)
  let E : Fin q × Fin w ≃ Fin (q*w) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
  let slot := fun i (a : Color n k w) T => E (c i T,a T)
  refine wide_loss_slots ht pos (Nat.mul_pos hq (Nat.pow_pos pos))
    ((Nat.le_self_pow (by omega : t ≠ 0) n).trans (Nat.le_mul_of_pos_left _ hq))
    hd hw hp hH slot ?_ ?_ (fun i => multiple_rank ht (sep i))
  · intro i a U hu V hv h eq
    exact sep i U hu V hv h (congrArg Prod.fst (E.injective eq))
  intro i j a b U hu
  obtain ⟨h,eq⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨h,congrArg Prod.snd (E.injective eq)⟩

end
end Designs.Sampling
