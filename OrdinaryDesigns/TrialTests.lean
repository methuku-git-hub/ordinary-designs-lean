module

public import OrdinaryDesigns.PayAuxiliary
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

/-- An independent letter for every point of every trial. -/
abbrev Tape (n m w : ℕ) := Fin m × Fin w → Fin n

theorem letters {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (g : β → α)
    (inj : Function.Injective g) (f : β → Fin n) :
    n^Fintype.card β * (univ.filter fun z : α → Fin n => ∀ j, z (g j) = f j).card ≤
      Fintype.card (α → Fin n) := by
  let A := univ.filter fun z : α → Fin n => ∀ j, z (g j) = f j
  let edit (x : (β → Fin n) × (α → Fin n)) (i : α) :=
    if h : ∃ j, g j = i then x.1 h.choose else x.2 i
  have at_g (x) (j) : edit x (g j) = x.1 j := by
    have h : ∃ y, g y = g j := ⟨j,rfl⟩
    simp only [edit,dite_eq_left h,inj h.choose_spec]
  have cnt : ((univ : Finset (β → Fin n)) ×ˢ A).card ≤ (univ : Finset (α → Fin n)).card := by
    apply card_le_card_of_injOn edit (fun _ _ => mem_univ _)
    intro x hx y hy eq
    apply Prod.ext
    · funext j; rw [← at_g,eq,at_g]
    funext i
    by_cases h : ∃ j, g j = i
    · obtain ⟨j,rfl⟩ := h
      exact ((mem_filter.mp (mem_product.mp hx).2).2 j).trans
        ((mem_filter.mp (mem_product.mp hy).2).2 j).symm
    simpa only [edit,dite_eq_right h] using congrFun eq i
  rw [card_product,card_univ,card_univ,Fintype.card_fun,Fintype.card_fin] at cnt
  exact cnt

def order (B : Face n k) : Fin k ≃ ↥B.val :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,B.property])).symm

abbrev Guess (T : Family n k) (m w : ℕ) := ↥T → Fin m × (Fin k → Fin w)

def address (a : Guess T m w) (x : ↥T × Fin k) : Fin m × Fin w :=
  ((a x.1).1,(a x.1).2 x.2)

def entry (T : Family n k) (x : ↥T × Fin k) := (order x.1.val x.2).val

/-- Tests use different trials. Within a trial they may use any points. -/
def Can (z : Tape n m w) (T : Family n k) :=
  ∃ f : ↥T → Fin m, Function.Injective f ∧
    ∀ B : ↥T, ∀ u ∈ B.val.val, ∃ j, z (f B,j) = u

theorem guess {z : Tape n m w} (h : Can z T) : ∃ a : Guess T m w,
    Function.Injective (address a) ∧ ∀ x, z (address a x) = entry T x := by
  obtain ⟨f,inj,p⟩ := h
  choose j hit using fun (B : ↥T) (u : Fin k) =>
    p B _ (order B.val u).property
  refine ⟨fun B => (f B,j B),?_,fun x => hit x.1 x.2⟩
  rintro ⟨B,u⟩ ⟨C,v⟩ eq
  have e : f B = f C := congrArg Prod.fst eq
  obtain rfl := inj e
  have b : j B u = j B v := congrArg Prod.snd eq
  have r := hit B u
  rw [b,hit] at r
  exact Prod.ext rfl ((order B.val).injective (Subtype.ext r.symm))

theorem test_count (T : Family n k) :
    (n^k)^T.card * (univ.filter fun z : Tape n m w => Can z T).card ≤
      (m*w^k)^T.card * Fintype.card (Tape n m w) := by
  let U (a : Guess T m w) := univ.filter fun z : Tape n m w =>
    Function.Injective (address a) ∧ ∀ x, z (address a x) = entry T x
  have cover : (univ.filter fun z : Tape n m w => Can z T) ⊆ univ.biUnion U := by
    intro z hz
    obtain ⟨a,e⟩ := guess (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have each (a : Guess T m w) (_ : a ∈ univ) :
      (n^k)^T.card * (U a).card ≤ Fintype.card (Tape n m w) := by
    by_cases h : Function.Injective (address a)
    · have b := letters (address a) h (entry T)
      rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm T.card k,pow_mul] at b
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) b
      exact fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2⟩
    simp [U,h]
  apply (Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum each).trans
  simp only [sum_const,card_univ,Nat.nsmul_eq_mul,Guess,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  exact le_rfl

end
end Designs.Trials
