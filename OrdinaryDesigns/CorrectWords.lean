module

public import OrdinaryDesigns.TileWords

@[expose] public section
namespace Designs.Words.Layout
open Finset Residual Reserve
open scoped Classical
noncomputable section

variable {n t k : ℕ} {ι α : Type} [Fintype ι] {E : Finset (α × α)}
  {F X : Family n k} {mask : ι → α → Family n t}
  (d : Layout E F mask) {S : Finset ι} {f : ι → α × α}
  {G W : Family n t} {L : Finset (ι → α)}

theorem unused (edges : ∀ i ∉ S, f i ∈ E) {w : ι → α}
    (out : ∀ i ∉ S, w i = (f i).1 ∨ w i = (f i).2) :
    ∃ B ⊆ d.extra S f, ((univ \ S).biUnion fun i => mask i (w i)) =
      d.core S f ∪ covered t B := by
  let I := (univ \ S).filter fun i =>
    mask i (w i) = d.fixedRows i (f i) ∪ covered t {d.aux i (f i)}
  let B := I.image fun i => d.aux i (f i)
  refine ⟨B,image_subset_image (filter_subset _ _),?_⟩
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,g⟩ := mem_biUnion.mp h
    have o := (mem_sdiff.mp hi).2
    rcases d.change i _ (edges i o) _ (out i o) with a | a
    · rw [a] at g
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,g⟩)
    rw [a] at g
    rcases mem_union.mp g with z | z
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,z⟩)
    have sub : {d.aux i (f i)} ⊆ B := singleton_subset_iff.mpr
      (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,a⟩,rfl⟩)
    exact mem_union_right _ (Thin.cover_le sub z)
  intro h
  rcases mem_union.mp h with a | a
  · obtain ⟨i,hi,z⟩ := mem_biUnion.mp a
    have o := (mem_sdiff.mp hi).2
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    rcases d.change i _ (edges i o) _ (out i o) with eq | eq
    · rwa [eq]
    rw [eq]
    exact mem_union_left _ z
  obtain ⟨T,hT,sub⟩ := Thin.cover_mem.mp a
  obtain ⟨i,hI,rfl⟩ := mem_image.mp hT
  obtain ⟨hi,eq⟩ := mem_filter.mp hI
  refine mem_biUnion.mpr ⟨i,hi,?_⟩
  rw [eq]
  exact mem_union_right _ (Thin.cover_mem.mpr ⟨_,mem_singleton_self _,sub⟩)

theorem reduce_holes [Nonempty α] (edges : ∀ i ∉ S, f i ∈ E)
    (ext : ∀ a : ι → α, ∃ w ∈ L, ∀ i ∈ (univ : Finset ι),
      if i ∈ S then w i = a i else w i = (f i).1 ∨ w i = (f i).2)
    (sub : W ⊆ d.rows S) (states : Tilewise k (S.image d.tile) W) :
    ∃ w ∈ L, ∃ B ⊆ d.extra S f, holes mask w =
      ((d.pieces S \ W) ∪ d.core S f) ∪ covered t B := by
  obtain ⟨a,h⟩ := d.choose_states S states
  obtain ⟨w,hw,eq⟩ := ext a
  have good (i) (hi : i ∈ S) : mask i (w i) = d.part i \ (W ∩ d.tile i) := by
    have e := eq i (mem_univ _)
    rw [ite_eq_left hi] at e
    rw [e,h i hi]
  have other (i) (hi : i ∉ S) : w i = (f i).1 ∨ w i = (f i).2 := by
    simpa only [ite_eq_right hi] using eq i (mem_univ _)
  obtain ⟨B,b,un⟩ := d.unused edges other
  refine ⟨w,hw,B,b,?_⟩
  have all : S ∪ (univ \ S) = univ := by rw [union_comm,sdiff_union_of_subset (subset_univ _)]
  unfold holes
  conv_lhs => rw [← all]
  rw [union_biUnion,d.retained S sub good,un,union_assoc]

theorem restore (ht : t ≤ k) (edges : ∀ i ∉ S, f i ∈ E) {B : Family n k}
    (sub : B ⊆ d.extra S f)
    (paid : covered t B ⊆ G)
    (fill : Fill (loadOf ((G \ ((d.pieces S \ W) ∪ d.core S f)) \ covered t B)) F X) :
    Fill (loadOf (G \ ((d.pieces S \ W) ∪ d.core S f))) F (X ∪ d.extra S f) := by
  obtain ⟨dj,pack,sep⟩ := d.extra_ok S f edges
  have small : IsPacking t B := by
    apply Finset.sup_le
    intro e _
    exact (degree_mono sub e.val).trans ((degree_le_delta _ e).trans pack)
  have ok : B ⊆ Balance.legal (G \ ((d.pieces S \ W) ∪ d.core S f)) F := by
    intro T hT
    refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mp dj (sub hT),fun e he => ?_⟩
    have a : e ∈ covered t B := Thin.cover_mem.mpr (show ∃ T ∈ B, e.val ⊆ T.val from ⟨T,hT,he⟩)
    exact mem_sdiff.mpr ⟨paid a,fun b => disjoint_left.mp sep (Thin.cover_le sub a)
      ((union_subset_union sdiff_subset (Subset.refl _)) b)⟩
  rw [union_comm X]
  exact (Repair.partial_pack ok sub small).combine ht
    (fun e => by unfold loadOf; split <;> omega) fill

end
end Designs.Words.Layout
