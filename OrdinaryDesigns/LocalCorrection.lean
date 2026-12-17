module

public import OrdinaryDesigns.Incidence
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section

variable {n k t j D A : ℕ} {G : Family n t} {F : Family n k}


/-- Signed correction on a set of k+t points. For a subset S of the
distinguished row, distribute its inclusion-exclusion sign equally over
all blocks avoiding S that contain a given disjoint row. -/
def coeff (e : Face n t) (Y : Face n (k+t)) (B : Face n k) : ℝ :=
  ∑ S ∈ e.val.powerset, if B.val ⊆ Y.val \ S then
    (-1 : ℝ)^S.card / ((k-S.card).choose (k-t) : ℝ) else 0

theorem zero_off (e : Face n t) (Y : Face n (k+t)) (B : Face n k) (no : ¬B.val ⊆ Y.val) :
    coeff e Y B = 0 := by
  apply sum_eq_zero
  intro S _
  exact ite_eq_right fun h => no (h.trans sdiff_subset)

theorem bounded (e : Face n t) (Y : Face n (k+t)) (B : Face n k) :
    |coeff e Y B| ≤ (2:ℝ)^t := by
  have one (S : Finset (Fin n)) (_ : S ∈ e.val.powerset) :
      |if B.val ⊆ Y.val \ S then
        (-1 : ℝ)^S.card / ((k-S.card).choose (k-t) : ℝ) else 0| ≤ 1 := by
    split
    · rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Nat.cast_nonneg _)]
      rcases Nat.eq_zero_or_pos ((k-S.card).choose (k-t)) with z | p
      · simp [z]
      exact (div_le_iff₀ (Nat.cast_pos.mpr p)).mpr (by rw [one_mul]; exact_mod_cast p)
    simp
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum one).trans_eq
  rw [sum_const,card_powerset,e.property,nsmul_eq_mul,mul_one]
  norm_cast

theorem local_sum (hk : t ≤ k) (e f : Face n t) (Y : Face n (k+t)) (ey : e.val ⊆ Y.val)
    (S : Finset (Fin n)) (hs : S ∈ e.val.powerset) :
    (∑ B : Face n k with f.val ⊆ B.val, if B.val ⊆ Y.val \ S then
      (-1 : ℝ)^S.card / ((k-S.card).choose (k-t) : ℝ) else 0) =
      if f.val ⊆ Y.val \ S then (-1 : ℝ)^S.card else 0 := by
  by_cases ok : f.val ⊆ Y.val \ S
  · rw [ite_eq_left ok,← sum_filter,sum_const,nsmul_eq_mul,filter_filter,interval_card f _ hk ok]
    have size := (card_le_card (mem_powerset.mp hs)).trans_eq e.property
    have pos : (0:ℝ) < (k-S.card).choose (k-t) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [card_sdiff_of_subset ((mem_powerset.mp hs).trans ey),Y.property,
      show k+t-S.card-t = k-S.card by omega,mul_div_cancel₀ _ pos.ne']
  rw [ite_eq_right ok]
  apply sum_eq_zero
  intro B hb
  exact ite_eq_right fun h => ok ((mem_filter.mp hb).2.trans h)

theorem correct (hk : t ≤ k) (e f : Face n t) (Y : Face n (k+t)) (ey : e.val ⊆ Y.val) :
    (∑ B : Face n k with f.val ⊆ B.val, coeff e Y B) = if e = f then 1 else 0 := by
  unfold coeff
  rw [sum_comm,sum_congr rfl (local_sum hk e f Y ey)]
  by_cases fy : f.val ⊆ Y.val
  · have eq : (e.val.powerset.filter fun S => f.val ⊆ Y.val \ S) = (e.val \ f.val).powerset := by
      ext S
      simp only [mem_filter,mem_powerset,subset_sdiff,fy,true_and,disjoint_comm (a := f.val)]
    have empty : e.val \ f.val = ∅ ↔ e = f := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h
        (f.property.trans e.property.symm).le),fun h => h ▸ Subset.refl _⟩
    rw [← sum_filter,eq]
    simp only [← empty]
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := e.val \ f.val))
  have ne : e ≠ f := fun h => fy (h ▸ ey)
  rw [ite_eq_right ne]
  exact sum_eq_zero fun S _ => ite_eq_right fun h => fy (h.trans sdiff_subset)

end
end Designs.Balance
