module

public import OrdinaryDesigns.FibreOrder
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

variable {Y W : Finset (Fin n)}

/-- The rows entirely in the given roots are left unrestricted. -/
def completions (G : Family n t) (k : ℕ) (Y : Finset (Fin n)) :=
  univ.filter fun W : Finset (Fin n) =>
    W.card = k ∧ Y ⊆ W ∧ ∀ e : Face n t, e.val ⊆ W → ¬ e.val ⊆ Y → e ∈ G

@[simp] theorem mem_completions :
    W ∈ completions G k Y ↔ W.card = k ∧ Y ⊆ W ∧
      ∀ e : Face n t, e.val ⊆ W → ¬e.val ⊆ Y → e ∈ G :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [DecidableEq ι] in
theorem lift_row (h : Set.InjOn f ↑V) {e : Face n t} (m : e.val ⊆ V.image f) :
    ∃ E ∈ V.powersetCard t, E.image f = e.val := by
  let E := V.filter fun j => f j ∈ e.val
  have i : E ⊆ V := filter_subset _ _
  have q : E.image f = e.val := by
    ext y
    constructor
    · intro h
      obtain ⟨j,a,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp a).2
    intro a
    obtain ⟨j,b,rfl⟩ := mem_image.mp (m a)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨b,a⟩,rfl⟩
  refine ⟨E,mem_powersetCard.mpr ⟨i,?_⟩,q⟩
  rw [← card_image_of_injOn (h.mono (coe_subset.mpr i)),q,e.property]

theorem fits_clique (sub : U ⊆ V) (m : Fits G (V.powersetCard t) V U z f) :
    V.image f ∈ completions G V.card (U.image z) := by
  have r : U.image z = U.image f := image_congr fun i h => (m.2.1 i (Or.inl h)).symm
  rw [mem_completions,r]
  refine ⟨card_image_of_injOn m.1,image_mono f sub,?_⟩
  intro e i o
  obtain ⟨E,p,q⟩ := lift_row m.1 i
  have a : E ∈ req (V.powersetCard t) V U :=
    mem_filter.mpr ⟨p,(mem_powersetCard.mp p).1,fun d => o (q ▸ image_mono f d)⟩
  obtain ⟨u,g,b⟩ := mem_image.mp (m.2.2 E a)
  exact (show u = e from Subtype.ext (b.trans q)) ▸ g

theorem clique_fits (sub : U ⊆ V) (r : ∀ i, i ∈ U ∨ i ∉ V → f i = z i)
    (m : V.image f ∈ completions G V.card (U.image z)) :
    Fits G (V.powersetCard t) V U z f := by
  obtain ⟨eq,_,a⟩ := mem_completions.mp m
  have h := card_image_iff.mp eq
  refine ⟨h,r,?_⟩
  intro E d
  obtain ⟨q,i,o⟩ := mem_filter.mp d
  have c : (E.image f).card = t :=
    (card_image_of_injOn (h.mono (coe_subset.mpr i))).trans (mem_powersetCard.mp q).2
  refine mem_image.mpr ⟨⟨_,c⟩,a _ (image_mono f i) ?_,rfl⟩
  change ¬ E.image f ⊆ U.image z
  rw [image_congr (show ∀ j ∈ U, z j = f j from fun j l => (r j (Or.inl l)).symm),
    image_subset_image_iff_of_injOn h i sub]
  exact o

end
end Designs.Pattern
