module

public import OrdinaryDesigns.ManyOffers
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

open Signed Residual
variable {E : ℕ} {I X : Finset (Fin w ↪ Fin n)} {δ : ℝ}

variable {budget σ : ℝ}

def DisjointCopies (t : ℕ) (I : Finset (Fin w ↪ Fin n)) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (copies t i) (copies t j)

theorem keep_separate (t : ℕ) (G : Family n t) (F : Family n k)
    (X : Finset (Fin w ↪ Fin n)) : DisjointCopies t (keep G F X) := by
  intro i hi j hj ne
  rw [copies_eq,copies_eq]
  exact keep_apart (X := X) ⟨i,hi⟩ ⟨j,hj⟩ (fun h => ne (congrArg Subtype.val h))

def atTile (t : ℕ) (U : Finset (Fin w)) (i : Fin w ↪ Fin n) :=
  (tile t U).map (place i t)

/-- A marked sample tolerates every subsequent deletion of at most
the given number of trials, leaving a row-disjoint list to prune. -/
def Robust (U : Finset (Fin w)) (budget : ℝ)
    (R : Finset (Family n t) → Family n t → Prop) (Y : Finset (Fin w ↪ Fin n)) :=
  ∀ V ⊆ Y, DisjointCopies t V → ((Y \ V).card : ℝ) ≤ budget →
    ∃ S ⊆ V, R (S.image (atTile t U)) (S.biUnion (atTile t U))

def GoodMarks (U : Finset (Fin w)) (σ : ℝ)
    (R : Finset (Family n t) → Family n t → Prop) (I Y : Finset (Fin w ↪ Fin n)) :=
  ∀ V ⊆ Y, ((Y \ V).card:ℝ) < 4*σ*I.card →
    ∃ S ⊆ V, R (S.image (atTile t U)) (S.biUnion (atTile t U))

theorem Robust.good {Y : Finset (Fin w ↪ Fin n)} (s : Y ⊆ X)
    (sep : DisjointCopies t I) (pay : ((X \ I).card:ℝ) + 4*σ*I.card ≤ budget)
    (rob : Robust U budget R Y) : GoodMarks U σ R I (Y.filter (· ∈ I)) := by
  intro V v cost
  have sub : V ⊆ I := fun _ m => (mem_filter.mp (v m)).2
  have room : Y \ V ⊆ (X \ I) ∪ ((Y.filter (· ∈ I)) \ V) := by
    intro i m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    by_cases h : i ∈ I
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,h⟩,b⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨s a,h⟩)
  apply rob _ (v.trans (filter_subset _ _)) (fun i m j l => sep i (sub m) j (sub l))
  apply le_trans _ pay
  exact (Nat.cast_le.mpr ((card_le_card room).trans (card_union_le _ _))).trans
    (by rw [Nat.cast_add]; exact add_le_add le_rfl cost.le)

theorem marks_map (U : Finset (Fin w)) (σ θ : ℝ)
    (R : Finset (Family n t) → Family n t → Prop) (I : Finset (Fin w ↪ Fin n)) :
    pr I θ (GoodMarks U σ R I) =
      pr univ θ (Prunable (fun i : ↥I => atTile t U i.val) σ R) := by
  let v : ↥I ↪ (Fin w ↪ Fin n) := Function.Embedding.subtype _
  have eq : univ.map v = I := by ext; simp [v]
  have h := map_trial v univ θ (GoodMarks U σ R I)
  rw [eq] at h
  rw [h]
  apply pr_congr
  let : DecidableEq ↥I := fun a b => Classical.propDecidable (a = b)
  intro Y _
  have sub (V : Finset ↥I) : V.map v ⊆ Y.map v ↔ V ⊆ Y := map_subset_map
  have count (V : Finset ↥I) : (Y.map v \ V.map v).card = (Y \ V).card := by
    rw [← map_sdiff,card_map]
  have same (S : Finset ↥I) :
      R ((S.map v).image (atTile t U)) ((S.map v).biUnion (atTile t U)) ↔
        R (S.image fun i => atTile t U i.val) (S.biUnion fun i => atTile t U i.val) := by
    have eq₁ : (S.map v).image (atTile t U) = S.image (fun i => atTile t U i.val) := by
      rw [map_eq_image,image_image]
      rfl
    have eq₂ : (S.map v).biUnion (atTile t U) = S.biUnion (fun i => atTile t U i.val) := by
      ext e
      simp [v]
    rw [eq₁,eq₂]
  rw [Prunable,Fintype.card_coe]
  constructor
  · intro a V m c
    obtain ⟨S,b,d⟩ := a (V.map v) ((sub _).mpr m) (by rwa [count])
    obtain ⟨Z,j,rfl⟩ := subset_map_iff.mp b
    exact ⟨Z,j,(same _).mp d⟩
  intro a V m c
  obtain ⟨T,j,rfl⟩ := subset_map_iff.mp m
  rw [count] at c
  obtain ⟨Z,b,d⟩ := a T j c
  exact ⟨_,map_subset_map.mpr b,(same _).mpr d⟩

end
end Designs.Trials
