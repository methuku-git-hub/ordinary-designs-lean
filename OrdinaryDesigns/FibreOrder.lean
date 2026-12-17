module

public import OrdinaryDesigns.AllPatterns
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

variable [Fintype ι] {Y : Finset (Fin n)}

def readings (V : Finset ι) (Y : Finset (Fin n)) (z : ι → Fin n) :=
  univ.filter fun f : ι → Fin n => V.image f = Y ∧ ∀ i ∉ V, f i = z i

theorem readings_card (eq : V.card = Y.card) (z : ι → Fin n) :
    (readings V Y z).card = V.card.factorial := by
  have same : Fintype.card ↥V = Fintype.card ↥Y := by simpa using eq
  let place (e : ↥V ≃ ↥Y) (i : ι) := if m : i ∈ V then (e ⟨i,m⟩).val else z i
  have onV (e : ↥V ≃ ↥Y) (m : ι) (h : m ∈ V) :
      place e m = (e ⟨m,h⟩).val := dite_eq_left h
  have cnt : (univ : Finset (↥V ≃ ↥Y)).card = V.card.factorial := by
    rw [card_univ,Fintype.card_equiv (Fintype.equivOfCardEq same),Fintype.card_coe]
  rw [← cnt,eq_comm]
  apply card_bij (fun e _ => place e)
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _,?_,fun i h => dite_eq_right h⟩
    ext y
    constructor
    · intro m
      obtain ⟨i,h,rfl⟩ := mem_image.mp m
      rw [onV e i h]
      exact (e _).property
    intro m
    obtain ⟨i,x⟩ := e.surjective ⟨y,m⟩
    exact mem_image.mpr ⟨i.val,i.property,(onV _ _ i.property).trans (congrArg Subtype.val x)⟩
  · intro e _ d _ h
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact (onV _ _ i.property).symm.trans ((congrFun h _).trans (onV _ _ i.property))
  intro f m
  obtain ⟨_,i,j⟩ := mem_filter.mp m
  have inY (x : ↥V) : f x ∈ Y := i ▸ mem_image_of_mem f x.property
  let g : ↥V → ↥Y := fun x => ⟨f x,inY x⟩
  have onto : Function.Surjective g := by
    rintro ⟨y,h⟩
    obtain ⟨x,a,u⟩ := mem_image.mp (i.symm ▸ h : y ∈ V.image f)
    exact ⟨⟨x,a⟩,Subtype.ext u⟩
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨onto,same⟩)
  refine ⟨e,mem_univ _,?_⟩
  funext x
  by_cases a : x ∈ V
  · exact onV e x a
  exact (dite_eq_right a).trans (j x a).symm

end
end Designs.Pattern
