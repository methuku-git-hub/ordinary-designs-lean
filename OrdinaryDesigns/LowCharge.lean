module

public import OrdinaryDesigns.LowCross
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {n k t s b : ℕ} {S T I : Site n} {U V P : Finset (Site n)}
  {G A D Z : Family n t} {e : Face n t} {w : Face n t → ℝ}
  {a C L ξ ε r : ℝ} {τ : ℕ → ℝ} {v : Site n → ℝ} {K : Site n → Family n t}

variable {past : Site n → Finset (Site n)}

def aboveSize (U : Finset (Site n)) (s : ℕ) := U.filter fun T => s ≤ T.card

def sameSize (U : Finset (Site n)) (s : ℕ) := U.filter fun T => T.card = s

def paid (D : Family n t) (K : Site n → Family n t) (U : Finset (Site n)) (s : ℕ) :=
  D ∪ (aboveSize U (s+1)).biUnion K

theorem LowRun.trigger_sum (h : LowRun U past D K w a τ) (c : LowCosts U K w v a C ξ)
    (m : S ∈ U) (eq : S.card = s) :
    τ s * reference t a S ≤ mass w (starRows (paid D K U s) S) +
      C * ∑ T ∈ smaller past S, v (S ∪ T) := by
  have cover : starRows (D ∪ (past S).biUnion K) S ⊆
      starRows (paid D K U s) S ∪ (smaller past S).biUnion (fun T => starRows (K T) S) := by
    intro e l
    obtain ⟨j,y⟩ := mem_filter.mp l
    rcases mem_union.mp j with q|q
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ q,y⟩)
    obtain ⟨T,k,d⟩ := mem_biUnion.mp q
    by_cases r : T.card ≤ S.card
    · exact mem_union_right _ (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨k,r⟩,mem_filter.mpr ⟨d,y⟩⟩)
    have i : T ∈ aboveSize U (s+1) := mem_filter.mpr ⟨h.inc _ m k,by omega⟩
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_union_right _ (mem_biUnion.mpr ⟨T,i,d⟩),y⟩)
  subst s
  apply ((h.trigger _ m).trans (cover_mass c.prices cover)).trans
  rw [mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun T i => c.cross T (h.inc _ m (mem_filter.mp i).1) S)

theorem LowRun.total_cross (h : LowRun U past D K w a τ) (c : LowCosts U K w v a C ξ)
    (tp : ∀ j, 0 < τ j) (g : gap t C τ) (st : s < t)
    (sub : V ⊆ U) (eq : ∀ S ∈ V, S.card = s) :
    C * (∑ S ∈ V, ∑ T ∈ smaller past S, v (S ∪ T)) ≤
      (τ s/2) * mass (reference t a) V + (2*C*2^t)*ξ*mass (reference t a) U := by
  apply le_trans (mul_le_mul_of_nonneg_left (h.cross_sum c.values sub eq) c.pos.le)
  rw [mul_sum]
  apply le_trans (sum_le_sum (fun I m => h.rectangle c tp g (mem_filter.mp m).2 st sub))
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have pp := fun S => (c.price S).le
  have sp := tp s
  have cp := c.pos
  have xp := c.error
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (sum_above pp (sub.trans h.low) _)
      (by positivity : 0 ≤ τ s/(2*2^t))).trans_eq
    field_simp
  exact (mul_le_mul_of_nonneg_left (sum_above pp h.low _)
    (by positivity : 0 ≤ 2*C*ξ)).trans_eq (by ring)

theorem LowCosts.paid_bound (c : LowCosts U K w v a C ξ) (D : Family n t) (s : ℕ) :
    mass w (paid D K U s) ≤ mass w D + C*mass (reference t a) (aboveSize U (s+1)) := by
  apply le_trans (cover_mass c.prices (Subset.refl (paid D K U s)))
  unfold mass
  rw [mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun T m => c.size _ (mem_filter.mp m).1)

theorem LowRun.layer (h : LowRun U past D K w a τ) (c : LowCosts U K w v a C ξ)
    (tp : ∀ j, 0 < τ j) (g : gap t C τ) (st : s < t) :
    (τ s/2)*mass (reference t a) (sameSize U s) ≤
      2^t * (mass w D + C*mass (reference t a) (aboveSize U (s+1))) +
        (2*C*2^t)*ξ*mass (reference t a) U := by
  have sub : sameSize U s ⊆ U := filter_subset _ _
  have eq (S) (m : S ∈ sameSize U s) : S.card = s := (mem_filter.mp m).2
  have x := sum_le_sum (fun S m => h.trigger_sum c (sub m) (eq S m))
  rw [← mul_sum,sum_add_distrib,← mul_sum] at x
  have y := x.trans (add_le_add
    ((sum_stars c.prices _ _).trans (mul_le_mul_of_nonneg_left (c.paid_bound D s)
      (by positivity))) (h.total_cross c tp g st sub eq))
  change τ s * mass (reference t a) (sameSize U s) ≤ _ at y
  linarith only [y]

end
end Designs.Prune
