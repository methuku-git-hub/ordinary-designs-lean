module

public import OrdinaryDesigns.TestFresh
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {i : Pick n t} {F : Face n t → Site n} {y : Face n t}

theorem Fresh.first (h : Fresh R S F)
    (ok : ∀ y, F y ∈ completions G k y.val) (base : tile t S ⊆ G) :
    S.card.choose t + (keys t R S).card*(k.choose t - 1) ≤ totalRows G (stage R S F) := by
  have dj : Disjoint (tile t S) ((keys t R S).biUnion (chunk F)) := by
    apply disjoint_left.mpr
    intro u m v
    obtain ⟨y,my,p⟩ := mem_biUnion.mp v
    exact h.outside my p ((mem_filter.mp m).2.trans subset_union_right)
  have z : (tile t S ∪ (keys t R S).biUnion (chunk F)).card =
      S.card.choose t + (keys t R S).card*(k.choose t - 1) := by
    rw [card_union_of_disjoint dj,tile_size,card_biUnion h.chunks]
    simp [chunk_size ok]
  rw [← z]
  apply card_le_card
  intro u m
  rcases mem_union.mp m with l|r
  · exact mem_inter.mpr ⟨base l,mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp l).2.trans (subset_union_right.trans (stage_core _ _ _))⟩⟩
  obtain ⟨y,j,p⟩ := mem_biUnion.mp r
  exact mem_inter.mpr ⟨(mem_completions.mp (ok y)).2.2 _ (chunk_sub p)
      (fun l => (mem_erase.mp p).1 (sub_equal l)),
    mem_filter.mpr ⟨mem_univ _,(chunk_sub p).trans (stage_block _ j)⟩⟩

theorem second_count (m : X ∈ completions G j H) :
    totalRows G H + (X.card.choose t - H.card.choose t) ≤ totalRows G X := by
  have c := mem_completions.mp m
  have sub : tile t H ⊆ tile t X :=
    fun _ l => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp l).2.trans c.2.1⟩
  have dj : Disjoint (G ∩ tile t H) (tile t X \ tile t H) :=
    disjoint_left.mpr fun _ p q => (mem_sdiff.mp q).2 (mem_inter.mp p).2
  unfold totalRows
  rw [← tile_size,← tile_size,← card_sdiff_of_subset sub,← card_union_of_disjoint dj]
  apply card_le_card
  intro u h
  rcases mem_union.mp h with l|r
  · exact mem_inter.mpr ⟨(mem_inter.mp l).1,sub (mem_inter.mp l).2⟩
  obtain ⟨a,b⟩ := mem_sdiff.mp r
  exact mem_inter.mpr ⟨c.2.2 u (mem_filter.mp a).2 (fun l => b (mem_filter.mpr ⟨mem_univ _,l⟩)),a⟩

theorem Fresh.count (h : Fresh R S F) (ok : ∀ y, F y ∈ completions G k y.val)
    (base : tile t S ⊆ G) (m : X ∈ completions G j (stage R S F)) :
    S.card.choose t + ((keys t R S).card*(k.choose t - 1) +
      (X.card.choose t - (stage R S F).card.choose t)) ≤ totalRows G X := by
  rw [← add_assoc]
  exact (Nat.add_le_add_right (h.first ok base) _).trans (second_count m)

end
end Designs.Testing
