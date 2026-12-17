module

public import OrdinaryDesigns.LowerPairs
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

open Fourier Draw Cut
variable {A : Family n t} {e e' u : Face n t} {H I Y W : Site n}
  {R : Finset (Finset ι)} {ξ : ℝ}

/-- Rows with all their points in W except for the rows internal to Y. -/
def present (G : Family n t) (Y W : Site n) :=
  G.filter fun e => e.val ⊆ W ∧ ¬e.val ⊆ Y

def weight (G : Family n t) (a : ℝ) (Y W : Site n) :=
  (a⁻¹)^(present G Y W).card

def fulfilled (G : Family n t) (V U : Finset ι) (f : ι → Fin n) :=
  (req (V.powersetCard t) V U).filter fun E => E.image f ∈ G.image Subtype.val

theorem fulfilled_size (sub : U ⊆ V) (h : Set.InjOn f ↑V) :
    (fulfilled G V U f).card = (present G (U.image f) (V.image f)).card := by
  apply card_bij (fun E m => (⟨E.image f,by
    have a := (mem_filter.mp (mem_filter.mp m).1).1
    obtain ⟨i,q⟩ := mem_powersetCard.mp a
    rw [card_image_of_injOn (h.mono (coe_subset.mpr i)),q]⟩ : Face n t))
  · intro E m
    obtain ⟨r,g⟩ := mem_filter.mp m
    obtain ⟨_,i,j⟩ := mem_filter.mp r
    obtain ⟨e,l,q⟩ := mem_image.mp g
    apply mem_filter.mpr
    refine ⟨?_,image_mono f i,fun d => j ((image_subset_image_iff_of_injOn h i sub).mp d)⟩
    exact (show e = (⟨E.image f,by
      rw [← q,e.property]⟩ : Face n t)
      from Subtype.ext q) ▸ l
  · intro E m F j a
    exact (image_eq_image_iff_of_injOn h (mem_filter.mp (mem_filter.mp m).1).2.1
      (mem_filter.mp (mem_filter.mp j).1).2.1).mp (congrArg Subtype.val a)
  intro e m
  obtain ⟨g,i,d⟩ := mem_filter.mp m
  obtain ⟨E,p,q⟩ := lift_row h i
  have r : E ∈ req (V.powersetCard t) V U :=
    mem_filter.mpr ⟨p,(mem_powersetCard.mp p).1,fun j => d (q ▸ image_mono f j)⟩
  exact ⟨E,mem_filter.mpr ⟨r,mem_image.mpr ⟨e,g,q.symm⟩⟩,Subtype.ext q⟩

theorem req_self (sub : R ⊆ req P V U) : req R V U = R := by
  ext E
  exact mem_filter.trans (and_iff_left_of_imp fun i => (mem_filter.mp (sub i)).2)

variable [Fintype ι]

theorem fulfilled_placement (m : f ∈ placements G P V U z) :
    f ∈ placements G (fulfilled G V U f) V U z := by
  obtain ⟨h,r,_⟩ := mem_placements.mp m
  exact mem_placements.mpr ⟨h,r,fun _ a => (mem_filter.mp (mem_filter.mp a).1).2⟩

end
end Designs.Pattern
