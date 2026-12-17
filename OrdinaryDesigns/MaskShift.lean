module

public import OrdinaryDesigns.MaskTemplates
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

variable {H : Family n (k+t)} {ξ : ℝ} {Y : Face n (k+t)}

def magnitude (k t : ℕ) (c ξ : ℝ) := ((k+t).choose t:ℝ)*(ξ/c*2^t)

theorem small_shift (k t : ℕ) (cp : 0 < c) :
    ∃ ξ : ℝ, 0 < ξ ∧ magnitude k t c ξ ≤ 1 := by
  have p : 0 < ((k+t).choose t:ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _))
  refine ⟨c/(((k+t).choose t:ℝ)*2^t),by positivity,?_⟩
  unfold magnitude
  apply le_of_eq
  field_simp

theorem Templates.offset_bound (h : Templates A F H p c ξ) (m : e ∈ A) :
    |offset A F H p e| ≤ ξ/c/(n:ℝ)^t := by
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr h.np
  have low := mul_pos h.cp (pow_pos npos k)
  rw [offset,abs_div,abs_of_pos (h.positive m)]
  apply (div_le_div₀ (mul_nonneg h.xp.le (pow_pos npos (k-t)).le)
    (h.gap _ m) low (h.many _ m)).trans_eq
  conv => lhs; rhs; rhs; rw [← Nat.sub_add_cancel h.ht,pow_add]
  have cp := h.cp
  field_simp

theorem Templates.tile_bound (h : Templates A F H p c ξ)
    (Y : Face n (k+t)) (T : Face n k) :
    |onTile A F H p Y T| ≤ magnitude k t c ξ/(n:ℝ)^t := by
  have l : (A.filter fun e => e.val ⊆ Y.val).card ≤ (k+t).choose t := by
    refine (card_le_card ?_).trans_eq (trace_size t Y)
    exact fun _ m => in_trace.mpr (mem_filter.mp m).2
  have each (e) (m : e ∈ A.filter fun e => e.val ⊆ Y.val) :
      |offset A F H p e * coeff e Y T| ≤ ξ/c/(n:ℝ)^t*2^t := by
    rw [abs_mul]
    exact mul_le_mul (h.offset_bound (mem_filter.mp m).1) (bounded _ _ _)
      (abs_nonneg _) (by have := h.xp; have := h.cp; positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul]
  have pos : 0 ≤ ξ/c/(n:ℝ)^t*2^t := by have := h.xp; have := h.cp; positivity
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) pos).trans_eq
    (by unfold magnitude; ring)

theorem Templates.bound (h : Templates A F H p c ξ) (T : Face n k) :
    |shift A F H p T| ≤ magnitude k t c ξ := by
  have eq : shift A F H p T = ∑ Y ∈ H with T.val ⊆ Y.val, onTile A F H p Y T := by
    symm
    exact sum_subset (filter_subset _ _) fun Y hy no =>
      onTile_off _ _ _ _ fun sub => no (mem_filter.mpr ⟨hy,sub⟩)
  have le : degree H T.val ≤ n^t := by
    apply (degree_mono (subset_univ _) _).trans
    rw [full_degree T (Nat.le_add_right k t),Nat.add_sub_cancel_left]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n k) _)
  have l : (degree H T.val:ℝ) ≤ (n:ℝ)^t := by exact_mod_cast le
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun Y _ => h.tile_bound Y T).trans
  rw [sum_const,nsmul_eq_mul]
  have pos : 0 ≤ magnitude k t c ξ/(n:ℝ)^t := by
    unfold magnitude
    have := h.cp
    have := h.xp
    positivity
  exact (mul_le_mul_of_nonneg_right l pos).trans_eq
    (mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.mpr h.np) _).ne')

end
end Designs.Masks
