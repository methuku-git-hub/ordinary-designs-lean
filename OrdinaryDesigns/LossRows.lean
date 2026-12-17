module

public import OrdinaryDesigns.Labels
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {A L R κ M r : ℕ} {V W : Family n t} {Q : Family n k} {v : Face n t}

variable {x : Lists n k t m} {z : Bits n t m} {a : ℝ} {C J H E : ℕ}

/-- The rows in the star that might be used as secondary rows. -/
def fringe (G V : Family n t) (x : Lists n k t m) (z : Bits n t m) (v : Face n t) :=
  if v ∈ G \ V then covered t (Draw.star (sample x z) v) \ V else ∅

theorem fringe_disjoint (G V : Family n t) (x : Lists n k t m) (z : Bits n t m)
    (v : Face n t) : Disjoint V (fringe G V x z v) := by
  unfold fringe
  split
  · exact disjoint_sdiff_self_right
  exact disjoint_empty_right _

theorem fringe_size (pa : 0 < a) (le : exp a * b k t * b k t ≤ (E:ℝ))
    (v : Face n t) : (fringe G (atypical G a x z) x z v).card ≤ E*m := by
  unfold fringe
  split
  · rename_i hv
    apply ((card_le_card sdiff_subset).trans (Draw.rows_bound _)).trans
    rw [star_image]
    apply (Nat.mul_le_mul_right _ card_image_le).trans
    obtain ⟨h,no⟩ := mem_sdiff.mp hv
    have hi := (typical pa h no).2.le
    rw [count_star] at hi
    have est := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (b k t))
    have cmp := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) m)
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_mul]
    linarith only [est,cmp,show (0:ℝ) ≤ (E:ℝ)*m by positivity]
  exact Nat.zero_le _

theorem secondary {y : Lists n k t r} (inc : Q ⊆ available V y) (W : Family n t) :
    ((W ∩ covered t Q).card:ℝ) ≤ visits (cross k V W) y * b k t := by
  have sub : W ∩ covered t Q ⊆ covered t (cross k V W ∩ seen y) := by
    intro f hf
    obtain ⟨fw,hq⟩ := mem_inter.mp hf
    obtain ⟨T,hT,ft⟩ := cover_mem.mp hq
    obtain ⟨e,he,hh⟩ := mem_biUnion.mp (inc hT)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    apply cover_mem.mpr
    exact ⟨_,mem_inter.mpr ⟨mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,(y e j).property⟩⟩,
       mem_biUnion.mpr ⟨f,fw,mem_filter.mpr ⟨mem_univ _,ft⟩⟩⟩,
       available_mono y (subset_univ _) (inc hT)⟩,ft⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans (Draw.rows_bound _))).trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (hit_le _ _) (Nat.cast_nonneg _)

theorem local_loss {y : Lists n k t r} (inc : Q ⊆ available V y)
    (near : close J V x z) (hv : v ∈ G \ V)
    (lim : Limit H m V (fringe G V x z) y) :
    H*((adjacent (covered t Q) (sample x z) v).card:ℝ) ≤
      (H:ℝ)*J + m*(b k t:ℝ) := by
  let W := fringe G V x z v
  have sub : adjacent (covered t Q) (sample x z) v ⊆
      adjacent V (sample x z) v ∪ (W ∩ covered t Q) := by
    intro f hf
    obtain ⟨inQ,atV⟩ := mem_inter.mp hf
    by_cases h : f ∈ V
    · exact mem_union_left _ (mem_inter.mpr ⟨h,atV⟩)
    have fw : f ∈ W := by
      unfold W fringe
      rw [ite_eq_left hv]
      exact mem_sdiff.mpr ⟨atV,h⟩
    exact mem_union_right _ (mem_inter.mpr ⟨fw,inQ⟩)
  have sz := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (near v) (le_refl _))
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sz) (Nat.cast_nonneg _)).trans
  rw [Nat.cast_add,mul_add]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (secondary inc W) (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lim v) (Nat.cast_nonneg _)

end
end Designs.Repair
