module

public import OrdinaryDesigns.RoundSurvival
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

theorem packing (ok : success E u G p D A) (sub : A ⊆ E) :
    IsPacking t (A.image u) := by
  apply Finset.sup_le
  intro v _
  apply card_le_one.mpr
  intro T hT U hU
  obtain ⟨ht,vt⟩ := mem_filter.mp hT
  obtain ⟨hu,vu⟩ := mem_filter.mp hU
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  exact congrArg u (no_contact ok sub hi hj (mem_rows.mpr vt) (mem_rows.mpr vu))

theorem covered_iff : v ∈ covered t (A.image u) ↔ ∃ i ∈ A, v ∈ rows t u i := by
  rw [Thin.cover_mem]
  constructor
  · rintro ⟨T,hT,h⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
    exact ⟨i,hi,mem_rows.mpr h⟩
  rintro ⟨i,hi,hv⟩
  exact ⟨u i,mem_image_of_mem _ hi,mem_rows.mp hv⟩

theorem untouched (sub : A ⊆ E) (inc : W ⊆ G) :
    W ⊆ G \ covered t (A.image u) ↔ Disjoint (zone E u W) A := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro i hi ha
    obtain ⟨_,v,hv,hvi⟩ := mem_zone.mp hi
    exact (mem_sdiff.mp (h hv)).2 (covered_iff.mpr ⟨i,ha,hvi⟩)
  intro dj v hv
  refine mem_sdiff.mpr ⟨inc hv,fun h => ?_⟩
  obtain ⟨i,hi,hv'⟩ := covered_iff.mp h
  exact disjoint_left.mp dj (mem_zone.mpr ⟨sub hi,v,hv,hv'⟩) hi

theorem surviving_star (sub : A ⊆ E) (out : v ∉ covered t (A.image u)) :
    star (remove E u (covered t (A.image u))) u v = retained E u v A := by
  ext i
  rw [mem_star,remove,mem_filter,retained,mem_filter,mem_star]
  constructor
  · rintro ⟨⟨hi,h⟩,hv⟩
    refine ⟨⟨hi,hv⟩,disjoint_left.mpr ?_⟩
    intro j hj ha
    obtain ⟨_,f,hf,hj'⟩ := mem_zone.mp hj
    exact h f (covered_iff.mpr ⟨j,ha,hj'⟩) (mem_rows.mp (mem_erase.mp hf).2)
  rintro ⟨⟨hi,hv⟩,dj⟩
  refine ⟨⟨hi,?_⟩,hv⟩
  intro f hf fi
  have ne : f ≠ v := fun eq => out (eq ▸ hf)
  obtain ⟨j,hj,hj'⟩ := covered_iff.mp hf
  exact disjoint_left.mp dj (mem_zone.mpr
    ⟨sub hj,f,mem_erase.mpr ⟨ne,mem_rows.mpr fi⟩,hj'⟩) hj

end
end Designs.Round
