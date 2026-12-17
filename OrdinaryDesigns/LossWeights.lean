module

public import OrdinaryDesigns.WeightedImages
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

theorem Fits.required (v : Fits G P V U z f) (size : ∀ E ∈ P, E.card = t)
    (sub : U ⊆ V) (root : U.image z = e.val) :
    (req P V U).card ≤ (present G e.val (V.image f)).card := by
  have q : req P V U ⊆ fulfilled G V U f := by
    intro E m
    obtain ⟨i,j,d⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨j,size _ i⟩,j,d⟩,v.2.2 _ m⟩
  have y : U.image f = e.val :=
    (image_congr (show ∀ i ∈ U, f i = z i from fun i h => v.2.1 i (Or.inl h))).trans root
  rw [← y,← fulfilled_size sub v.1]
  exact card_le_card q

theorem present_split (G : Family n t) (e u : Face n t) (W : Site n) :
    (present G e.val W).card ≤
      (present G (e.val ∪ u.val) W).card + (mixed G e.val u.val).card + 1 := by
  have s : present G e.val W ⊆
      insert u (present G (e.val ∪ u.val) W ∪ mixed G e.val u.val) := by
    intro v m
    obtain ⟨g,i,d⟩ := mem_filter.mp m
    by_cases sub : v.val ⊆ u.val
    · exact mem_insert.mpr (Or.inl (Subtype.ext
        (eq_of_subset_of_card_le sub (by rw [u.property,v.property]))))
    apply mem_insert_of_mem
    by_cases both : v.val ⊆ e.val ∪ u.val
    · exact mem_union_right _ (mem_filter.mpr ⟨g,both,d,sub⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨g,i,both⟩)
  exact ((card_le_card s).trans (card_insert_le _ _)).trans (Nat.add_le_add_right
    (card_union_le _ _) _)

theorem Fits.penalty (v : Fits G P V U z f) (size : ∀ E ∈ P, E.card = t)
    (sub : U ⊆ V) (root : U.image z = e.val) (u : Face n t)
    (ap : 0 < a) (al : a ≤ 1) :
    (a⁻¹)^(req P V U).card ≤
      a⁻¹ * Pattern.penalty G a e.val u.val * weight G a (e.val ∪ u.val) (V.image f) := by
  apply (pow_le_pow_right₀ ((one_le_inv₀ ap).mpr al)
    ((v.required size sub root).trans (present_split G e u _))).trans_eq
  rw [weight,Pattern.penalty,pow_succ,pow_add]
  ring

def lossConstant (b : ℕ) : ℝ := b.factorial * momentBound b

theorem lossConstant_pos (b : ℕ) : 0 < lossConstant b :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos b)) (momentBound_pos b)

def influence (G : Family n t) (a : ℝ) (e u : Face n t) :=
  if e = u then 0 else penalty G a e.val u.val / reference t a (e.val ∩ u.val)

theorem influence_nn (ap : 0 < a) (e u : Face n t) : 0 ≤ influence G a e u := by
  unfold influence penalty reference
  split <;> positivity

end
end Designs.Pattern
