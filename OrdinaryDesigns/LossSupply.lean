module

public import OrdinaryDesigns.OneLoss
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

variable [Fintype ι]

theorem loss_cover (root : U.image z = e.val) (sub : U ⊆ V) :
    placements G P V U z ⊆ placements A P V U z ∪
      (G \ A).biUnion (involved G P V U z e) := by
  intro f m
  obtain ⟨inj,r,s⟩ := mem_placements.mp m
  by_cases h : ∀ E ∈ req P V U, E.image f ∈ A.image Subtype.val
  · exact mem_union_left _ (mem_placements.mpr ⟨inj,r,h⟩)
  push Not at h
  obtain ⟨E,i,d⟩ := h
  obtain ⟨u,g,v⟩ := mem_image.mp (s _ i)
  obtain ⟨_,iv,no⟩ := mem_filter.mp i
  have neq : e ≠ u := by
    intro eq
    have a : U.image f = e.val :=
      (image_congr (show ∀ j ∈ U, f j = z j from fun j p => r j (Or.inl p))).trans root
    exact no ((image_subset_image_iff_of_injOn inj iv sub).mp
      (by rw [a,eq,v]))
  exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨g,fun j =>
    d (mem_image.mpr ⟨u,j,v⟩)⟩,mem_filter.mpr ⟨m,neq,by rw [v]; exact image_mono f iv⟩⟩)

theorem Counts.total_loss (cnt : Counts G b a δ) (ap : 0 < a) (al : a ≤ 1) (dl : δ ≤ 1)
    (hn : b ≤ n) (np : 0 < n) (size : ∀ E ∈ P, E.card = t)
    (hz : Set.InjOn z ↑U) (root : U.image z = e.val) (sub : U ⊆ V) (bv : V.card ≤ b)
    (A : Family n t) :
    ((placements G P V U z).card:ℝ) ≤ (placements A P V U z).card +
      expected n P V U a * lossConstant b * ∑ u ∈ G \ A, influence G a e u := by
  have s := loss_cover (G := G) (A := A) (P := P) root sub
  have c := ((card_le_card s).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  apply le_trans (Nat.cast_le.mpr c)
  rw [Nat.cast_add,Nat.cast_sum,mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun u _ => cnt.one_loss ap al dl hn np size hz root sub bv u)

omit [Fintype ι] [DecidableEq ι] in
theorem Counts.supply (cnt : Counts G b a δ) (ap : 0 < a) (al : a ≤ 1) (dl : δ ≤ 1)
    (hn : b ≤ n) (np : 0 < n)
    (low : δ + lossConstant b * ∑ u ∈ G \ A, influence G a e u ≤ ε) :
    Supply A b a ε e := by
  intro ι _ _ P U V z size hz root sub bv
  have bound := (cnt size hz sub bv).1.trans
    (cnt.total_loss ap al dl hn np size hz root sub bv A)
  linarith only [bound,mul_le_mul_of_nonneg_left low
    (by unfold expected; positivity : 0 ≤ expected n P V U a)]

end
end Designs.Pattern
