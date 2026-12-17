module

public import OrdinaryDesigns.Freeze

@[expose] public section
namespace Designs.Words
open Finset Residual Reserve
open scoped Classical
noncomputable section

/-- Placed copies of the finite graph. A vertex tells us which first-colour
cells are omitted. An edge adds or removes all rows of one auxiliary block. -/
structure Layout {n k t : ℕ} {α ι : Type} (E : Finset (α × α)) (F : Family n k)
    (mask : ι → α → Family n t) where
  part : ι → Family n t
  tile : ι → Family n t
  aux : ι → α × α → Face n k
  fixedRows : ι → α × α → Family n t
  apart : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  sub : ∀ i, tile i ⊆ part i
  state : ∀ i, ∀ W ⊆ tile i, Divisible k (loadOf W) → ∃ a, mask i a = part i \ W
  clean : ∀ i e, e ∈ E → aux i e ∉ F
  trace : ∀ i e, e ∈ E → covered t {aux i e} ⊆ part i
  common : ∀ i e, e ∈ E → fixedRows i e ⊆ part i
  split : ∀ i e, e ∈ E → Disjoint (fixedRows i e) (covered t {aux i e})
  change : ∀ i e, e ∈ E → ∀ a, a = e.1 ∨ a = e.2 →
    mask i a = fixedRows i e ∨ mask i a = fixedRows i e ∪ covered t {aux i e}

namespace Layout
variable {n t k : ℕ} {ι α : Type} [Fintype ι] {E : Finset (α × α)}
  {F : Family n k} {mask : ι → α → Family n t}
  (d : Layout E F mask) (S : Finset ι) (f : ι → α × α)

def pieces := S.biUnion d.part
def rows := S.biUnion d.tile
def core := (univ \ S).biUnion fun i => d.fixedRows i (f i)
def extra := (univ \ S).image fun i => d.aux i (f i)

omit [Fintype ι] in
theorem rows_sub : d.rows S ⊆ d.pieces S := by
  intro e he
  obtain ⟨i,hi,a⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨i,hi,d.sub i a⟩

omit [Fintype ι] in
theorem disjoint_parts {i : ι} (no : i ∉ S) : Disjoint (d.part i) (d.pieces S) := by
  apply disjoint_left.mpr
  intro e h b
  obtain ⟨j,hj,g⟩ := mem_biUnion.mp b
  exact disjoint_left.mp (d.apart i j (fun eq => no (eq.symm ▸ hj))) h g

omit [Fintype ι] in
theorem choose_states [Nonempty α] {W : Family n t}
    (h : Tilewise k (S.image d.tile) W) :
    ∃ a : ι → α, ∀ i ∈ S, mask i (a i) = d.part i \ (W ∩ d.tile i) := by
  have each (i) : ∃ v, i ∈ S → mask i v = d.part i \ (W ∩ d.tile i) := by
    by_cases hi : i ∈ S
    · obtain ⟨v,a⟩ := d.state i _ inter_subset_right (h _ (mem_image_of_mem _ hi))
      exact ⟨v,fun _ => a⟩
    exact ⟨Classical.arbitrary α,fun b => False.elim (hi b)⟩
  exact Classical.axiomOfChoice each

omit [Fintype ι] in
theorem retained {W : Family n t} (sub : W ⊆ d.rows S) {w : ι → α}
    (states : ∀ i ∈ S, mask i (w i) = d.part i \ (W ∩ d.tile i)) :
    (S.biUnion fun i => mask i (w i)) = d.pieces S \ W := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,b⟩ := mem_biUnion.mp h
    rw [states i hi] at b
    obtain ⟨p,no⟩ := mem_sdiff.mp b
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,p⟩,fun he => ?_⟩
    obtain ⟨j,hj,q⟩ := mem_biUnion.mp (sub he)
    by_cases eq : i = j
    · exact no (mem_inter.mpr ⟨he,eq.symm ▸ q⟩)
    exact disjoint_left.mp (d.apart i j eq) p (d.sub j q)
  intro h
  obtain ⟨p,no⟩ := mem_sdiff.mp h
  obtain ⟨i,hi,b⟩ := mem_biUnion.mp p
  exact mem_biUnion.mpr ⟨i,hi,by rw [states i hi]; exact mem_sdiff.mpr ⟨b,fun h => no (mem_inter.mp h).1⟩⟩

theorem extra_ok (edges : ∀ i ∉ S, f i ∈ E) :
    Disjoint (d.extra S f) F ∧ IsPacking t (d.extra S f) ∧
      Disjoint (covered t (d.extra S f)) (d.pieces S ∪ d.core S f) := by
  have hit (e : Face n t) (T : Face n k) (h : T ∈ d.extra S f) (s : e.val ⊆ T.val) :
      ∃ i ∉ S, d.aux i (f i) = T ∧ e ∈ d.part i := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have no := (mem_sdiff.mp hi).2
    exact ⟨i,no,rfl,d.trace i _ (edges _ no) (Thin.cover_mem.mpr ⟨_,mem_singleton_self _,s⟩)⟩
  refine ⟨disjoint_left.mpr ?_,?_,disjoint_left.mpr ?_⟩
  · intro T h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact d.clean i _ (edges _ (mem_sdiff.mp hi).2)
  · apply Finset.sup_le
    intro e _
    apply card_le_one.mpr
    intro T h V g
    obtain ⟨i,_,a,p⟩ := hit e _ (mem_filter.mp h).1 (mem_filter.mp h).2
    obtain ⟨j,_,b,q⟩ := hit e _ (mem_filter.mp g).1 (mem_filter.mp g).2
    have eq : i = j := by_contra fun ne => disjoint_left.mp (d.apart i j ne) p q
    rw [← a,← b,eq]
  intro e h a
  obtain ⟨T,hT,inc⟩ := Thin.cover_mem.mp h
  obtain ⟨i,hi,b,p⟩ := hit e T hT inc
  rcases mem_union.mp a with part | core
  · exact disjoint_left.mp (d.disjoint_parts S hi) p part
  obtain ⟨j,hj,q⟩ := mem_biUnion.mp core
  by_cases eq : i = j
  · subst j
    exact disjoint_left.mp (d.split i _ (edges _ hi)) q
      (Thin.cover_mem.mpr ⟨T,mem_singleton.mpr b.symm,inc⟩)
  exact disjoint_left.mp (d.apart i j eq) p (d.common j _ (edges _ (mem_sdiff.mp hj).2) q)

end Layout
end
end Designs.Words
