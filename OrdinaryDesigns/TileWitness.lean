module

public import OrdinaryDesigns.BadWitness
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

def reach (tiles : Finset (Family n t)) (Q : Family n k) :=
  expand tiles (covered t Q)

theorem reach_mono (tiles : Finset (Family n t)) (inc : H ⊆ Q) :
    reach tiles H ⊆ reach tiles Q := by
  have a : covered t H ⊆ covered t Q := Thin.cover_le inc
  exact union_subset_union a (biUnion_subset_biUnion_of_subset_left _ fun T m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,fun d => (mem_filter.mp m).2 (d.mono_left a)⟩)

theorem reach_one (m : e ∈ reach tiles Q) :
    ∃ T ∈ Q, e ∈ reach tiles {T} := by
  rcases mem_union.mp m with a|a
  · obtain ⟨T,m,s⟩ := Thin.cover_mem.mp a
    exact ⟨T,m,mem_union_left _ (Thin.cover_mem.mpr ⟨_,mem_singleton_self _,s⟩)⟩
  obtain ⟨C,j,u⟩ := mem_biUnion.mp a
  obtain ⟨i,o⟩ := mem_filter.mp j
  obtain ⟨x,v,b⟩ := not_disjoint_iff.mp o
  obtain ⟨T,m,s⟩ := Thin.cover_mem.mp v
  exact ⟨T,m,mem_union_right _ (mem_biUnion.mpr
    ⟨C,mem_filter.mpr ⟨i,not_disjoint_iff.mpr
      ⟨x,Thin.cover_mem.mpr ⟨_,mem_singleton_self _,s⟩,b⟩⟩,u⟩)⟩

theorem reach_witness (sub : W ⊆ reach tiles Q) :
    ∃ H ⊆ Q, H.card ≤ W.card ∧ W ⊆ reach tiles H := by
  choose T good hit using fun x : ↥W => reach_one (sub x.property)
  refine ⟨univ.image T,?_,?_,?_⟩
  · intro B m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact good x
  · simpa using card_image_le (f := T) (s := univ)
  intro e h
  let x : ↥W := ⟨e,h⟩
  exact reach_mono tiles (singleton_subset_iff.mpr (mem_image_of_mem T (mem_univ x))) (hit x)

def localized (tiles : Finset (Family n t)) (K : Family n k) (p d : ℝ)
    (m : ℕ) (H Q : Family n k) :=
  H ⊆ Q ∧ ∃ W ⊆ reach tiles H, (m:ℝ) ≤ W.card ∧ side K p d Q W

theorem large_reach (tiles : Finset (Family n t)) (K Q : Family n k) (p d : ℝ)
    (e : Face n t) (sub : Q ⊆ K)
    (wide : 2*m ≤ (reach tiles (Draw.star Q e) ∩ bad t K p d Q).card) :
    ∃ j ∈ range (m+1), ∃ H ∈ (Draw.star K e).powersetCard j,
      localized tiles K p d m H Q := by
  obtain ⟨W,s,c,sign⟩ := same_side (reach tiles (Draw.star Q e)) K p d Q
  obtain ⟨V,v,g⟩ := exists_subset_card_eq (show m ≤ W.card by omega)
  obtain ⟨H,u,l,h⟩ := reach_witness (v.trans s)
  refine ⟨H.card,mem_range.mpr (by omega),H,
    mem_powersetCard.mpr ⟨u.trans (filter_subset_filter _ sub),rfl⟩,
    u.trans (filter_subset _ _),V,h,?_,side_mono sign v⟩
  exact_mod_cast g.ge

theorem reach_size (sep : SeparateTiles tiles) (sh : Shape h tiles) (z : H.card ≤ m) :
    (reach tiles H).card ≤ (1+h^t)*(m*b k t) :=
  (expand_bound sep (fun _ v => tile_size_bound sh v) _).trans
    (Nat.mul_le_mul_left _ ((Draw.rows_bound H).trans (Nat.mul_le_mul_right _ z)))

end
end Designs.Trimming
