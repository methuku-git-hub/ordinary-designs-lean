module

public import OrdinaryDesigns.RootSupply
public import OrdinaryDesigns.RobustMarks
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

open Balance Extension Fourier Trimming
variable {A : Family n t} {e : Face n t} {Y : Finset (Fin n)}
  {M : Finset (Finset (Fin n))} {D J : ℕ} {c β : ℝ}

open Trials Signed
variable {w : ℕ} {R : Finset (Fin w)} {X S : Finset (Fin w ↪ Fin n)}

theorem atTile_subset (t : ℕ) (R : Finset (Fin w)) (f : Fin w ↪ Fin n) :
    atTile t R f ⊆ copies t f := by
  rw [copies_eq,atTile]
  exact map_subset_map.mpr (subset_univ _)

theorem union_sample (t : ℕ) (R : Finset (Fin w)) (S : Finset (Fin w ↪ Fin n)) :
    S.biUnion (atTile t R) = sample t (points R) S := by
  ext e
  constructor
  · intro m
    obtain ⟨f,h,u⟩ := mem_biUnion.mp m
    rw [atTile,← place_tile] at u
    exact mem_filter.mpr ⟨mem_univ _,f,h,(mem_filter.mp u).2⟩
  intro m
  obtain ⟨i,f,h,u⟩ := mem_filter.mp m
  refine mem_biUnion.mpr ⟨f,h,?_⟩
  rw [atTile,← place_tile]
  exact mem_filter.mpr ⟨i,u⟩

theorem marked_partition (sub : S ⊆ X) (sep : DisjointCopies t X) (R : Finset (Fin w)) :
    Partitioned (S.image (atTile t R)) (sample t (points R) S) ∧
    Shape R.card (S.image (atTile t R)) ∧
    ∀ T ∈ S.image (atTile t R), T ⊆ sample t (points R) S := by
  rw [← union_sample]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro B m C l ne
    obtain ⟨f,u,rfl⟩ := mem_image.mp m
    obtain ⟨g,v,rfl⟩ := mem_image.mp l
    exact (sep _ (sub u) _ (sub v) (fun e => ne (e ▸ rfl))).mono
      (atTile_subset _ _ _) (atTile_subset _ _ _)
  · intro e m
    obtain ⟨f,h,i⟩ := mem_biUnion.mp m
    exact ⟨_,mem_image_of_mem _ h,i⟩
  · intro B m
    obtain ⟨f,h,rfl⟩ := mem_image.mp m
    exact ⟨R.map f,card_map f, (place_tile f t R).symm⟩
  intro B m e h
  obtain ⟨f,i,rfl⟩ := mem_image.mp m
  exact mem_biUnion.mpr ⟨_,i,h⟩

theorem sample_rows (sub : S ⊆ X) (t : ℕ) (R : Finset (Fin w)) :
    sample t (points R) S ⊆ sample t (points R) X := by
  intro e m
  obtain ⟨i,f,u,h⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,f,sub u,h⟩

theorem initial_damage (t : ℕ) (R : Finset (Fin w)) (S X : Finset (Fin w ↪ Fin n)) :
    (sample t (points R) X \ sample t (points R) S).card ≤ (X \ S).card * R.card.choose t := by
  have q : sample t (points R) X \ sample t (points R) S ⊆
      (X \ S).biUnion (atTile t R) := by
    rw [union_sample]
    intro e m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    obtain ⟨i,f,u,h⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨i,f,mem_sdiff.mpr ⟨u,fun v => b (mem_filter.mpr ⟨i,f,v,h⟩)⟩,h⟩
  have c (f : Fin w ↪ Fin n) : (atTile t R f).card = R.card.choose t := by
    rw [atTile,card_map]
    have l : (tile t R).card = (R.powersetCard t).card := by
      apply card_bij (fun e _ => e.val)
      · exact fun e m => mem_powersetCard.mpr ⟨(mem_filter.mp m).2,e.property⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      intro Y h
      obtain ⟨i,y⟩ := mem_powersetCard.mp h
      exact ⟨⟨Y,y⟩,mem_filter.mpr ⟨mem_univ _,i⟩,rfl⟩
    rw [l,card_powersetCard]
  exact ((card_le_card q).trans card_biUnion_le).trans_eq
    (by simp only [c,sum_const,Nat.nsmul_eq_mul])

end
end Designs.Pattern
