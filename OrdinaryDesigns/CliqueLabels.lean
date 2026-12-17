module

public import OrdinaryDesigns.RootedCliques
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

variable [Fintype ι] {W : Finset (Fin n)}

theorem clique_fibre (sub : U ⊆ V) (m : W ∈ completions G V.card (U.image z)) :
    ((placements G (V.powersetCard t) V U z).filter fun f => V.image f = W) =
      readings (V \ U) (W \ U.image z) z := by
  ext f
  simp only [readings,mem_filter,mem_univ,true_and,mem_placements]
  constructor
  · rintro ⟨h,rfl⟩
    have a : U.image f = U.image z := image_congr fun j i => h.2.1 j (Or.inl i)
    refine ⟨by rw [image_sdiff_of_injOn h.1 sub,a],?_⟩
    intro i out
    apply h.2.1
    exact or_iff_not_imp_left.mpr fun no p => out (mem_sdiff.mpr ⟨p,no⟩)
  rintro ⟨y,r⟩
  have fix (i) (e : i ∈ U ∨ i ∉ V) : f i = z i := by
    apply r
    intro j
    obtain ⟨v,no⟩ := mem_sdiff.mp j
    exact e.elim no (· v)
  have a : U.image f = U.image z := image_congr fun j i => fix j (Or.inl i)
  have d : V.image f = W := by
    calc
      _ = ((V \ U) ∪ U).image f := by rw [sdiff_union_of_subset sub]
      _ = W := by rw [image_union,a,y,sdiff_union_of_subset (mem_completions.mp m).2.1]
  exact ⟨clique_fits sub fix (d.symm ▸ m),d⟩

theorem clique_labels (hz : Set.InjOn z ↑U) (sub : U ⊆ V) :
    (placements G (V.powersetCard t) V U z).card =
      (completions G V.card (U.image z)).card * (V.card-U.card).factorial := by
  have fits (f) (m : f ∈ placements G (V.powersetCard t) V U z) :=
    fits_clique sub (mem_placements.mp m)
  rw [card_eq_sum_card_fiberwise (f := fun f => V.image f) fits]
  have c (W) (m : W ∈ completions G V.card (U.image z)) :
      ((placements G (V.powersetCard t) V U z).filter fun f => V.image f = W).card =
        (V.card-U.card).factorial := by
    obtain ⟨eq,i,_⟩ := mem_completions.mp m
    have e : (V \ U).card = (W \ U.image z).card := by
      rw [card_sdiff_of_subset sub,card_sdiff_of_subset i,eq,card_image_of_injOn hz]
    rw [clique_fibre sub m,readings_card e,card_sdiff_of_subset sub]
  rw [sum_congr rfl c,sum_const,Nat.nsmul_eq_mul]

omit [Fintype ι] in
theorem clique_requirements (sub : U ⊆ V) (t : ℕ) :
    (req (V.powersetCard t) V U).card = V.card.choose t - U.card.choose t := by
  have q : req (V.powersetCard t) V U = V.powersetCard t \ U.powersetCard t := by
    ext E
    constructor
    · intro m
      obtain ⟨h,_,o⟩ := mem_filter.mp m
      exact mem_sdiff.mpr ⟨h,fun a => o (mem_powersetCard.mp a).1⟩
    intro m
    obtain ⟨h,no⟩ := mem_sdiff.mp m
    obtain ⟨i,e⟩ := mem_powersetCard.mp h
    exact mem_filter.mpr ⟨h,i,fun a => no (mem_powersetCard.mpr ⟨a,e⟩)⟩
  have i : U.powersetCard t ⊆ V.powersetCard t := by
    intro E m
    obtain ⟨a,c⟩ := mem_powersetCard.mp m
    exact mem_powersetCard.mpr ⟨a.trans sub,c⟩
  rw [q,card_sdiff_of_subset i,card_powersetCard,card_powersetCard]

end
end Designs.Pattern
