module

public import OrdinaryDesigns.RemainingInputs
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

open Signed
variable {T : Finset (Site n)} {d : ℕ}

def spoiled (G A : Family n t) (X : Site n) :=
  ∃ u ∈ G, u ∉ A ∧ u.val ⊆ X

variable [Fintype ι]

theorem missing_pattern (h : Fits G ∅ V U z f)
    (i : U.image z = e.val) (m : e ∈ A) (lost : spoiled G A (V.image f)) :
    f ∉ placements A (fulfilled G V U f) V U z := by
  intro g
  obtain ⟨u,q,no,d⟩ := lost
  obtain ⟨E,p,b⟩ := lift_row h.1 d
  have v := (mem_powersetCard.mp p).1
  have out : ¬E ⊆ U := by
    intro l
    have r : U.image f = e.val :=
      (image_congr (show ∀ j ∈ U, f j = z j from fun j p => h.2.1 j (Or.inl p))).trans i
    have s : u.val ⊆ e.val := by rw [← r,← b]; exact image_mono _ l
    exact no ((show u = e from Subtype.ext (eq_of_subset_of_card_le s
      (by rw [u.property,e.property]))).symm ▸ m)
  have a : E ∈ fulfilled G V U f := mem_filter.mpr ⟨mem_filter.mpr ⟨p,v,out⟩,
    mem_image.mpr ⟨u,q,b.symm⟩⟩
  obtain ⟨w,r,j⟩ := mem_image.mp ((mem_placements.mp g).2.2 E (mem_filter.mpr ⟨a,v,out⟩))
  exact no ((show w = u from Subtype.ext (j.trans b)) ▸ r)

theorem placements_mono (inc : A ⊆ G) (P : Finset (Finset ι)) (V U : Finset ι)
    (z : ι → Fin n) : placements A P V U z ⊆ placements G P V U z := by
  intro f m
  obtain ⟨h,g,r⟩ := mem_placements.mp m
  exact mem_placements.mpr ⟨h,g,fun E i => image_mono _ inc (r E i)⟩

theorem Counts.lost (cnt : Counts G b a δ) (inc : A ⊆ G) (good : Supply A b a δ e)
    (size : ∀ E ∈ P, E.card = t) (sub : U ⊆ V) (hz : Set.InjOn z ↑U)
    (i : U.image z = e.val) (bv : V.card ≤ b) :
    ((placements G P V U z \ placements A P V U z).card:ℝ) ≤
      2*δ*expected n P V U a := by
  have q := placements_mono inc P V U z
  rw [card_sdiff_of_subset q,Nat.cast_sub (card_le_card q)]
  linarith only [(cnt size hz sub bv).2,good size hz i sub bv]

end
end Designs.Pattern
