module

public import OrdinaryDesigns.LossWeights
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

theorem loss_scale (ap : 0 < a) (np : 0 < n) (ne : e ≠ u)
    (sz : U.card = t) (room : (e.val ∪ u.val).card ≤ V.card) :
    a^((req P V U).card) * (a⁻¹ * penalty G a e.val u.val *
      ((b.factorial:ℝ) * (momentBound b*n^(V.card-(e.val ∪ u.val).card)))) =
      expected n P V U a * lossConstant b * influence G a e u := by
  have h := card_union_add_card_inter e.val u.val
  rw [e.property,u.property] at h
  have ge := (card_le_card (subset_union_left (s₁ := e.val) (s₂ := u.val))).trans_eq rfl
  rw [e.property] at ge
  have eq : V.card-U.card = (V.card-(e.val ∪ u.val).card) + (t-(e.val ∩ u.val).card) := by
    omega
  rw [expected,eq,pow_add,lossConstant,influence,ite_eq_right ne,reference]
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr np
  field_simp

variable [Fintype ι]

def involved (G : Family n t) (P : Finset (Finset ι)) (V U : Finset ι)
    (z : ι → Fin n) (e u : Face n t) :=
  (placements G P V U z).filter fun f => e ≠ u ∧ u.val ⊆ V.image f

theorem Counts.one_loss (cnt : Counts G b a δ) (ap : 0 < a) (al : a ≤ 1) (dl : δ ≤ 1)
    (hn : b ≤ n) (np : 0 < n) (size : ∀ E ∈ P, E.card = t)
    (hz : Set.InjOn z ↑U) (root : U.image z = e.val) (sub : U ⊆ V) (bv : V.card ≤ b)
    (u : Face n t) :
    ((involved G P V U z e u).card:ℝ) ≤
      expected n P V U a * lossConstant b * influence G a e u := by
  let T := involved G P V U z e u
  rcases T.eq_empty_or_nonempty with q|ne
  · rw [show involved G P V U z e u = ∅ from q,card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by unfold expected; positivity) (lossConstant_pos _).le)
      (influence_nn ap _ _)
  have fits (f) (m : f ∈ T) := mem_placements.mp (mem_filter.mp m).1
  have inc (f) (m : f ∈ T) : e.val ∪ u.val ⊆ V.image f := by
    have r : U.image f = e.val := (image_congr
      (show ∀ i ∈ U, f i = z i from fun i h => (fits _ m).2.1 i (Or.inl h))).trans root
    exact union_subset (r ▸ image_mono f sub) (mem_filter.mp m).2.2
  have tot := cnt.image_weights ap dl hn bv fits inc ne
  obtain ⟨f,m⟩ := ne
  have sz := (card_image_of_injOn hz).symm.trans ((congrArg card root).trans e.property)
  have room := (card_le_card (inc f m)).trans card_image_le
  have cost := sum_le_sum (fun f m => (fits f m).penalty size sub root u ap al)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at cost
  rw [← loss_scale ap np (mem_filter.mp m).2.1 sz room]
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost.trans
    (mul_le_mul_of_nonneg_left tot (by unfold penalty; positivity))) (by positivity))
  rw [inv_pow,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]

end
end Designs.Pattern
