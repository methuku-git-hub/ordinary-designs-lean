module

public import OrdinaryDesigns.UnorderedMoment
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

/-- Rows using points on both sides and not internal to either. -/
def mixed (G : Family n t) (Y W : Site n) :=
  G.filter fun e => e.val ⊆ Y ∪ W ∧ ¬e.val ⊆ Y ∧ ¬e.val ⊆ W

def penalty (G : Family n t) (a : ℝ) (Y W : Site n) := (a⁻¹)^(mixed G Y W).card

theorem mixed_sub (i : Y ⊆ H) (q : H ∩ W ⊆ Y) :
    mixed G Y W ⊆ present G H (H ∪ W) := by
  intro e m
  obtain ⟨r,j,k,_⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨r,j.trans (union_subset_union i (Subset.refl W)),?_⟩
  intro h
  apply k
  intro x u
  exact (mem_union.mp (j u)).elim id fun w => q (mem_inter.mpr ⟨h u,w⟩)

theorem mixed_disjoint (q : Y ∩ H ⊆ W) :
    Disjoint (mixed G Y W) (mixed G H W) := by
  apply disjoint_left.mpr
  intro e m m'
  obtain ⟨_,i,_,o⟩ := mem_filter.mp m
  apply o
  have k := subset_inter i (mem_filter.mp m').2.1
  rwa [← inter_union_distrib_right,union_eq_right.mpr q] at k

theorem mixed_joint (ap : 0 < a) (al : a ≤ 1) (uG : u ∈ G)
    (l : I.card < t) (s : Y ∩ H = I) (i : Y ∩ u.val = I) (j : H ∩ u.val = I) :
    penalty G a Y u.val * penalty G a H u.val ≤
      a * weight G a (Y ∪ H) ((Y ∪ H) ∪ u.val) := by
  have iu : I ⊆ u.val := i ▸ inter_subset_right
  have h : (Y ∪ H) ∩ u.val = I := by rw [union_inter_distrib_right,i,j,union_idempotent]
  have dis := mixed_disjoint (G := G) (s.trans_le iu)
  have off : ¬u.val ⊆ Y ∪ H := by
    intro inc
    rw [inter_eq_right.mpr inc] at h
    exact l.ne (h.symm ▸ u.property)
  have m : u ∈ present G (Y ∪ H) ((Y ∪ H) ∪ u.val) :=
    mem_filter.mpr ⟨uG,subset_union_right,off⟩
  have no : u ∉ mixed G Y u.val ∪ mixed G H u.val := by
    intro r
    rcases mem_union.mp r with r|r <;> exact (mem_filter.mp r).2.2.2 (Subset.refl _)
  have l₁ := mixed_sub (G := G) (subset_union_left (s₁ := Y) (s₂ := H))
    (h.trans_le (i ▸ inter_subset_left))
  have l₂ := mixed_sub (G := G) (subset_union_right (s₁ := Y) (s₂ := H))
    (h.trans_le (j ▸ inter_subset_left))
  have size := card_le_card (insert_subset m (union_subset l₁ l₂))
  rw [card_insert_of_notMem no,card_union_of_disjoint dis] at size
  have p := pow_le_pow_right₀ (one_le_inv₀ ap |>.mpr al) size
  apply le_trans _ (mul_le_mul_of_nonneg_left p ap.le)
  rw [pow_succ,pow_add,mul_left_comm, mul_inv_cancel₀ ap.ne',mul_one]
  rfl

end
end Designs.Pattern
