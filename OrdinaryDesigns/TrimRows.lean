module

public import OrdinaryDesigns.ReachScale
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

def kept (tiles : Finset (Family n t)) (B : Family n t) :=
  tiles.filter fun T => Disjoint B T

variable {B C : Family n t}

theorem retains (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A) (B : Family n t) :
    Retains tiles (kept tiles B) A (A \ expand tiles B) := by
  refine ⟨filter_subset _ _,sdiff_subset,?_,?_⟩
  · intro T z
    obtain ⟨m,d⟩ := mem_filter.mp z
    have no : Disjoint T (expand tiles B) := disjoint_expand.mpr
      ⟨d.symm,fun U u => or_iff_not_imp_right.mpr fun hit =>
        sep _ m _ u (fun eq => hit (eq ▸ d))⟩
    exact fun e j => mem_sdiff.mpr ⟨sub T m j,disjoint_left.mp no j⟩
  intro T m out
  have h : T ⊆ expand tiles B := fun e j => mem_union_right _
    (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨m,fun d => out (mem_filter.mpr ⟨m,d⟩)⟩,j⟩)
  exact sdiff_disjoint.mono_right h

theorem kept_cover (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) (B : Family n t) :
    ∀ e ∈ A \ expand tiles B, ∃ T ∈ kept tiles B, e ∈ T := by
  intro e z
  obtain ⟨m,no⟩ := mem_sdiff.mp z
  obtain ⟨T,i,j⟩ := cover e m
  exact ⟨T,mem_filter.mpr ⟨i,by_contra fun d => no (mem_union_right _
    (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨i,d⟩,j⟩))⟩,j⟩

theorem exchange (m : e ∈ C) (z : e ∈ expand tiles B) :
    e ∈ expand tiles (expand tiles C ∩ B) := by
  rcases mem_union.mp z with j|j
  · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_left _ m,j⟩)
  obtain ⟨T,k,x⟩ := mem_biUnion.mp j
  obtain ⟨i,d⟩ := mem_filter.mp k
  obtain ⟨f,a,b⟩ := not_disjoint_iff.mp d
  have h : f ∈ expand tiles C := mem_union_right _ (mem_biUnion.mpr
    ⟨T,mem_filter.mpr ⟨i,not_disjoint_iff.mpr ⟨e,m,x⟩⟩,b⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨T,mem_filter.mpr
    ⟨i,not_disjoint_iff.mpr ⟨f,mem_inter.mpr ⟨h,a⟩,b⟩⟩,x⟩)

theorem loss_per_row (sep : SeparateTiles tiles) (sh : Shape h tiles)
    (inside : covered t Q ⊆ A) (co : Draw.Codegrees L t Q)
    (size : (reach tiles (Draw.star Q e) ∩ B).card ≤ m)
    (live : e ∈ A \ expand tiles B) :
    degree (Q \ trim Q (A \ expand tiles B)) e.val ≤ (1+h^t)*m*L := by
  let W := expand tiles (reach tiles (Draw.star Q e) ∩ B)
  have inc : Draw.star (Q \ trim Q (A \ expand tiles B)) e ⊆
      (W.erase e).biUnion (Draw.joint Q e) := by
    intro T z
    obtain ⟨u,s⟩ := mem_filter.mp z
    obtain ⟨a,b⟩ := mem_sdiff.mp u
    have no : ¬covered t {T} ⊆ A \ expand tiles B := fun g => b (mem_filter.mpr ⟨a,g⟩)
    obtain ⟨x,j,out⟩ := not_subset.mp no
    have ax := inside (Thin.cover_le (singleton_subset_iff.mpr a) j)
    have hit := Thin.cover_le (singleton_subset_iff.mpr
      (show T ∈ Draw.star Q e from mem_filter.mpr ⟨a,s⟩)) j
    have wx : x ∈ W := exchange hit (by_contra fun h => out (mem_sdiff.mpr ⟨ax,h⟩))
    obtain ⟨S,mS,r⟩ := Thin.cover_mem.mp j
    exact mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨fun eq => out (eq.symm ▸ live),wx⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨a,s⟩,(mem_singleton.mp mS) ▸ r⟩⟩
  have count : W.card ≤ (1+h^t)*m :=
    (expand_bound sep (fun _ z => tile_size_bound sh z) _).trans (Nat.mul_le_mul_left _ size)
  apply ((card_le_card inc).trans card_biUnion_le).trans
  apply (sum_le_sum (s := W.erase e) fun x z => co e x (mem_erase.mp z).1.symm).trans
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans count)

end
end Designs.Trimming
