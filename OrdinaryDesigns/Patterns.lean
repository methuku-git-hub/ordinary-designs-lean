module

public import OrdinaryDesigns.AllRoots
import Mathlib.Data.Fintype.BigOperators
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

/-- Required edges entirely in the exposed variables, except those
entirely in the roots. -/
def req (P : Finset (Finset ι)) (V U : Finset ι) :=
  P.filter fun E => E ⊆ V ∧ ¬ E ⊆ U

def link (P : Finset (Finset ι)) (V : Finset ι) (x : ι) :=
  (req P (insert x V) V).image fun E => E.erase x

def rowsAt (P : Finset (Finset ι)) (V : Finset ι) (x : ι) (f : ι → Fin n) :=
  (link P V x).image fun E => E.image f

/-- Partial placements on V coincide with the given assignment z on
the roots and off V. Only injectivity on V is required. -/
def Fits (G : Family n t) (P : Finset (Finset ι)) (V U : Finset ι) (z f : ι → Fin n) :=
  Set.InjOn f ↑V ∧ (∀ i, i ∈ U ∨ i ∉ V → f i = z i) ∧
  ∀ E ∈ req P V U, E.image f ∈ G.image Subtype.val

def placements [Fintype ι] (G : Family n t) (P : Finset (Finset ι)) (V U : Finset ι)
    (z : ι → Fin n) := univ.filter (Fits G P V U z)

@[simp] theorem mem_placements [Fintype ι] :
    f ∈ placements G P V U z ↔ Fits G P V U z f :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem req_insert (sub : U ⊆ V) (x : ι) :
    req P (insert x V) U = req P V U ∪ req P (insert x V) V := by
  ext E
  simp only [req,mem_filter,mem_union]
  by_cases v : E ⊆ V
  · simp [v,v.trans (subset_insert x V)]
  simp [v,show ¬E ⊆ U from fun h => v (h.trans sub)]

theorem new_row (m : E ∈ req P (insert x V) V) : x ∈ E ∧ E.erase x ⊆ V := by
  obtain ⟨_,i,o⟩ := mem_filter.mp m
  refine ⟨?_, fun j a => (mem_insert.mp (i (mem_erase.mp a).2)).resolve_left
    (mem_erase.mp a).1⟩
  by_contra b
  exact o fun j h => (mem_insert.mp (i h)).resolve_left (fun eq => b (eq ▸ h))

theorem link_sub (m : E ∈ link P V x) : E ⊆ V := by
  obtain ⟨F,i,rfl⟩ := mem_image.mp m
  exact (new_row i).2

theorem step_count (sub : U ⊆ V) (x : ι) :
    (req P (insert x V) U).card = (req P V U).card + (link P V x).card := by
  have h : Disjoint (req P V U) (req P (insert x V) V) :=
    disjoint_left.mpr fun _ u v => (mem_filter.mp v).2.2 (mem_filter.mp u).2.1
  rw [req_insert sub,card_union_of_disjoint h, link, card_image_of_injOn]
  intro E he F hf e
  simpa [insert_erase (new_row he).1,insert_erase (new_row hf).1] using
    congrArg (insert x) e

theorem rowsAt_card (hf : Set.InjOn f ↑V) :
    (rowsAt P V x f).card = (link P V x).card := by
  apply card_image_of_injOn
  intro E he F hf' e
  exact (image_eq_image_iff_of_injOn hf (link_sub he) (link_sub hf')).mp e

theorem valid_at (size : ∀ F ∈ P, F.card = t) (hf : Set.InjOn f ↑V) :
    valid t (V.image f) (rowsAt P V x f) := by
  intro Y m
  obtain ⟨E,i,rfl⟩ := mem_image.mp m
  have l := link_sub i
  refine ⟨image_mono f l,?_⟩
  rw [card_image_of_injOn (hf.mono (coe_subset.mpr l))]
  obtain ⟨F,j,rfl⟩ := mem_image.mp i
  rw [card_erase_add_one (new_row j).1,size F (mem_filter.mp j).1]

end
end Designs.Pattern
