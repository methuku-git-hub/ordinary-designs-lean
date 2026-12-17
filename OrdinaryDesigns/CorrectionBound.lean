module

public import OrdinaryDesigns.CorrectRows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section

variable {n k t j D A : ℕ} {G : Family n t} {F : Family n k}

variable {H : Family n (k+t)}


def scale (n k t : ℕ) : ℝ :=
  (2 * (defect k t : ℝ) * B n k t) / ((limit k t : ℝ) * templates n k t)

theorem scale_nonneg (n k t : ℕ) : 0 ≤ scale n k t := by unfold scale; positivity

theorem Data.charge_le (ok : Data G F H) (e : Face n t) (he : e ∈ G) :
    |charge G F H e| ≤ scale n k t := by
  have a := ok.many e he
  have p := ok.pos.2
  have q := limit_pos k t
  have b : 0 < (degree H e.val : ℝ) := Nat.cast_pos.mpr (by omega)
  have l : 0 < (limit k t : ℝ) := Nat.cast_pos.mpr (by omega)
  have m : 0 < (templates n k t : ℝ) := Nat.cast_pos.mpr p
  rw [charge,abs_of_nonneg (by positivity),scale,div_le_div_iff₀ b (mul_pos l m)]
  have h : short G F e * (limit k t * templates n k t) ≤
      2*defect k t * B n k t * degree H e.val := by
    rw [Nat.mul_comm (short G F e),Nat.mul_right_comm]
    exact (Nat.mul_le_mul (ok.gap e he) a).trans_eq (by ring)
  exact_mod_cast h

theorem Data.adjust_le (ok : Data G F H) (Y : Face n (k+t)) (T : Face n k) :
    |adjust G F H Y T| ≤ (((k+t).choose t : ℕ) : ℝ) * (scale n k t * 2^t) := by
  have cnt : (G.filter fun e => e.val ⊆ Y.val).card ≤ (k+t).choose t := by
    have h := interval_card (t := t) (⟨∅,rfl⟩ : Face n 0) Y.val (Nat.zero_le _)
      (empty_subset _)
    simp only [empty_subset,true_and,Nat.sub_zero,Y.property] at h
    exact (card_le_card (filter_subset_filter _ (subset_univ G))).trans_eq h
  have each (e : Face n t) (he : e ∈ G.filter fun f => f.val ⊆ Y.val) :
      |charge G F H e * coeff e Y T| ≤ scale n k t * 2^t := by
    rw [abs_mul]
    exact mul_le_mul (ok.charge_le e (mem_filter.mp he).1) (bounded _ _ _) (abs_nonneg _)
      (scale_nonneg _ _ _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt)
    (mul_nonneg (scale_nonneg _ _ _) (by positivity))

theorem Data.cancel (ok : Data G F H) :
    (((n-k).choose t : ℕ) : ℝ) * (((k+t).choose t : ℕ) : ℝ) * (scale n k t * 2^t) ≤ 1/2 := by
  have p : 0 < (templates n k t : ℝ) := Nat.cast_pos.mpr ok.pos.2
  have q : 0 < (limit k t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (limit_pos _ _))
  have a : 4 * defect k t * price k t ≤ limit k t := by unfold limit; omega
  have r := ok.big
  obtain ⟨U,u⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t)
    (by rw [card_univ,Fintype.card_fin]; omega)
  have identity : (B n k t : ℝ) * (n-k).choose t =
      (templates n k t : ℝ)* k.choose (k-t) := by
    exact_mod_cast count_identity ok.high.le (⟨U,u.2⟩ : Face n t)
  have bd : 4 * (defect k t : ℝ) * price k t ≤ limit k t := by exact_mod_cast a
  unfold scale
  calc
    _ = (2 * (defect k t : ℝ) * price k t) / limit k t := by
      unfold price
      push_cast
      field_simp
      linear_combination ((defect k t : ℝ) * ((k+t).choose t : ℝ)) * identity
    _ ≤ _ := by rw [div_le_div_iff₀ q (by norm_num : (0:ℝ) < 2)]; linarith only [bd]

theorem Data.patch_le (ok : Data G F H) (T : Face n k) : |patch G F H T| ≤ 1/2 := by
  have eq : patch G F H T = ∑ Y ∈ H with T.val ⊆ Y.val, adjust G F H Y T := by
    symm
    exact sum_subset (filter_subset _ _) fun Y hy no =>
      adjust_off _ _ _ Y T (fun h => no (mem_filter.mpr ⟨hy,h⟩))
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun Y _ => ok.adjust_le Y T)).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have le : degree H T.val ≤ (n-k).choose t := by
    apply (degree_mono (subset_univ _) _).trans
    rw [full_degree T (Nat.le_add_right k t),Nat.add_sub_cancel_left]
  apply le_trans _ ok.cancel
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (Nat.cast_nonneg _))
    (mul_nonneg (scale_nonneg _ _ _) (by positivity))

end
end Designs.Balance
