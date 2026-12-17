module

public import OrdinaryDesigns.RowMoment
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

open Fourier Draw Cut
variable {A : Family n t} {e e' u : Face n t} {H I Y W : Site n}
  {R : Finset (Finset ι)} {ξ : ℝ}

variable {w : Face n t → ℝ} {D : Family n t} {η r : ℝ}

variable [Fintype ι] {T : Finset (ι → Fin n)}

theorem placement_labels
    (h : ∀ f ∈ T, Fits G P V U z f) (W : Site n) :
    (T.filter (fun f => V.image f = W)).card ≤ V.card.factorial := by
  rcases (T.filter (fun f => V.image f = W)).eq_empty_or_nonempty with q|⟨f,m⟩
  · simp [q]
  obtain ⟨j,rfl⟩ := mem_filter.mp m
  have sz : V.card = (V.image f).card := (card_image_of_injOn (h f j).1).symm
  rw [← readings_card sz z]
  apply card_le_card
  intro g y
  obtain ⟨q,i⟩ := mem_filter.mp y
  exact mem_filter.mpr ⟨mem_univ _,i,fun k no => (h g q).2.1 k (Or.inr no)⟩

theorem Counts.image_weights (cnt : Counts G b a δ) (ap : 0 < a) (dl : δ ≤ 1)
    (hn : b ≤ n) (bv : V.card ≤ b)
    (h : ∀ f ∈ T, Fits G P V U z f) (i : ∀ f ∈ T, H ⊆ V.image f)
    (ne : T.Nonempty) :
    ∑ f ∈ T, weight G a H (V.image f) ≤
      b.factorial * (momentBound b*n^(V.card-H.card)) := by
  obtain ⟨u,m⟩ := ne
  have v : H.card ≤ V.card := (card_le_card (i _ m)).trans card_image_le
  let S := T.image fun f => V.image f
  have inc (W) (l : W ∈ S) : H ⊆ W ∧ W.card = H.card + (V.card-H.card) := by
    obtain ⟨f,p,rfl⟩ := mem_image.mp l
    exact ⟨i _ p,(card_image_of_injOn (h f p).1).trans (Nat.add_sub_of_le v).symm⟩
  have bound := cnt.extension_moment ap dl (by rw [Nat.add_sub_of_le v]; exact bv) hn inc
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg b.factorial))
  rw [← sum_fiberwise_of_maps_to (g := fun f => V.image f) (t := S)
    (fun _ j => mem_image_of_mem _ j),mul_sum]
  apply sum_le_sum
  intro W _
  calc
    _ = ∑ _f ∈ T with V.image _f = W, weight G a H W := by
      exact sum_congr rfl fun _ q => by rw [(mem_filter.mp q).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((placement_labels h W).trans (Nat.factorial_le bv))) (by unfold weight; positivity)

end
end Designs.Pattern
