module

public import OrdinaryDesigns.TrialCharges
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A X : Finset α} {J U V : Finset ι} {f : α → ℝ}
  {p a s δ C u ε ξ : ℝ} {n t : ℕ}

variable {I H Y Z : Site n} {B D : Finset (Site n)}
  {R : α → Site n → ℝ} {w : ℕ} {W : Finset (Fin w)}

theorem bit_sum (B : Finset (Site n)) (H : Site n) :
    ∑ Y ∈ B, bit (Y ⊆ H) ≤ 2^H.card := by
  have eq : ∑ Y ∈ B, bit (Y ⊆ H) = ((B.filter fun Y => Y ⊆ H).card:ℝ) := by
    rw [card_filter]
    push_cast
    apply sum_congr rfl
    intro Y _
    by_cases h : Y ⊆ H <;> simp [h]
  rw [eq]
  have b : B.filter (fun Y => Y ⊆ H) ⊆ H.powerset :=
    fun _ m => mem_powerset.mpr (mem_filter.mp m).2
  exact_mod_cast (card_le_card b).trans_eq (card_powerset _)

theorem bounded_rect {v : Site n → ℝ} (hw : H.card ≤ w)
    (pos : ∀ Y, 0 ≤ v Y) (val : ∀ Y, v Y ≤ 2^w * bit (Y ⊆ H))
    (I : Site n) (B D : Finset (Site n)) :
    0 ≤ rect v I B D ∧ rect v I B D ≤ (2^w:ℝ)^3 := by
  have b (E : Finset (Site n)) : ∑ Y ∈ E, bit (Y ⊆ H) ≤ 2^w :=
    (bit_sum E H).trans (pow_le_pow_right₀ (by norm_num) hw)
  constructor
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact pos _; exact le_rfl
  calc
    _ ≤ ∑ Y ∈ B, ∑ Z ∈ D, 2^w * bit (Y ⊆ H) * bit (Z ⊆ H) := by
      apply sum_le_sum
      intro Y _
      apply sum_le_sum
      intro Z _
      have eq : bit (Y ∪ Z ⊆ H) = bit (Y ⊆ H) * bit (Z ⊆ H) := by
        by_cases m : Y ⊆ H <;> by_cases l : Z ⊆ H <;> simp [union_subset_iff,m,l]
      rw [mul_assoc,← eq]
      split
      · exact val _
      exact mul_nonneg (by positivity) (bit_pos _)
    _ = 2^w * (∑ Y ∈ B, bit (Y ⊆ H)) * (∑ Z ∈ D, bit (Z ⊆ H)) := by
      simp only [← mul_sum,← sum_mul]
    _ ≤ 2^w * 2^w * (2^w:ℝ) := mul_le_mul
      (mul_le_mul_of_nonneg_left (b B) (by positivity)) (b D)
      (sum_nonneg fun _ _ => bit_pos _) (by positivity)
    _ = _ := by ring

theorem bounded_tiles (W : Finset (Fin w)) (I : Site n) (B D : Finset (Site n))
    (f : Fin w ↪ Fin n) :
    0 ≤ cuts (tilesAt W) I B D f ∧ cuts (tilesAt W) I B D f ≤ (2^w:ℝ)^3 := by
  have le : (points W f).card ≤ w := by rw [points,card_map]; simpa using card_le_univ W
  exact bounded_rect le (fun _ => bit_pos _)
    (fun _ => le_mul_of_one_le_left (bit_pos _) (one_le_pow₀ (by norm_num))) I B D

theorem bounded_rows (t : ℕ) (W : Finset (Fin w)) (I : Site n) (B D : Finset (Site n))
    (f : Fin w ↪ Fin n) :
    0 ≤ cuts (rowsAt t W) I B D f ∧ cuts (rowsAt t W) I B D f ≤ (2^w:ℝ)^3 := by
  have le : (points W f).card ≤ w := by rw [points,card_map]; simpa using card_le_univ W
  exact bounded_rect le (fun _ => Nat.cast_nonneg _) (rows_bound t W f) I B D

end
end Designs.Cut
