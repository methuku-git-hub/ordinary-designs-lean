module

public import OrdinaryDesigns.HistoryMass
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t q H M r D w l κ m : ℕ} {p : Fin l → Family n k}

variable {ι : Type} [Fintype ι] {π : ι → ℝ} {Can : ι → Family n k → Prop}
  {P : Family n k → Prop}

/-- Bound the mass of histories admitting the entire test before deciding
which auxiliary blocks to use. -/
def Affordable (t J : ℕ) (π : ι → ℝ) (Can : ι → Family n k → Prop) :=
  ∀ T : Family n k, T.Nonempty →
    4 * (((J*n^d k t)^T.card : ℕ) : ℝ) * (∑ i with Can i T, π i) ≤ 1

def PaidBy (t : ℕ) (Can : ι → Family n k → Prop) (P : Family n k → Prop)
    (i : ι) (X : Family n k) :=
  ∃ Q, IsPacking t Q ∧ (∀ T ⊆ Q, T.Nonempty → Can i T) ∧ P (X ∪ Q)

theorem price {Q : ι → Family n k}
    (pos : ∀ i, 0 ≤ π i) (total : ∑ i, π i = 1)
    (pack : ∀ i, IsPacking t (Q i))
    (test : ∀ i, ∀ T ⊆ Q i, T.Nonempty → Can i T)
    (bd : Affordable t (cost κ t M) π Can) :
    TestLaw t (cost κ t M) 1 2 Q π := by
  have b (T : Family n k) (h : T.Nonempty) :
      4 * (((cost κ t M*n^d k t)^T.card : ℕ) : ℝ) * (∑ i with T ⊆ Q i, π i) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (bd T h)
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_filter.mpr ⟨mem_univ _,test i _ (mem_filter.mp hi).2 h⟩)
      (fun i _ _ => pos i)
  refine ⟨pos,total,fun i _ => pack i,?_,fun T h _ => b T h⟩
  intro T h
  rw [one_pow,Nat.cast_one]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => pos i)) (b T h)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_left _ (cost_pos κ t M)) _)) (by norm_num)

theorem pay (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M)
    (big : 2^(κ*(2*width 1 (M*2) 2)) < n)
    (pos : ∀ i, 0 ≤ π i) (total : ∑ i, π i = 1)
    (bd : Affordable t (cost κ t M) π Can)
    (mono : ∀ {X Y}, X ⊆ Y → P X → P Y) {X : Family n k}
    (half : 1 ≤ 2 * ∑ i with PaidBy t Can P i X, π i) :
    Residual.Reliable t κ M (fun Y => P (X ∪ Y)) := by
  have chooseQ (i : ι) : ∃ Q : Family n k, IsPacking t Q ∧
      (∀ T ⊆ Q, T.Nonempty → Can i T) ∧ (PaidBy t Can P i X → P (X ∪ Q)) := by
    by_cases h : PaidBy t Can P i X
    · obtain ⟨Q,a,b,c⟩ := h
      exact ⟨Q,a,b,fun _ => c⟩
    refine ⟨∅,?_,?_,fun a => False.elim (h a)⟩
    · apply Finset.sup_le
      intros
      simp [degree]
    exact fun T sub ne => False.elim (ne.ne_empty (subset_empty.mp sub))
  choose Q pack test done using chooseQ
  have law := price pos total pack test bd
  refine (realise_on ht tp mp le_rfl le_rfl big law _ half).mono ?_
  rintro Y ⟨i,h,_,sub⟩
  exact mono (union_subset_union (Subset.refl _) sub) (done i (mem_filter.mp h).2)

/-- Spend disjoint parts of the lists on a dense approximation and its
auxiliary packing. The witnesses need not be independent of the first
sample. Only the price of the possible auxiliary tests is fixed in advance. -/
theorem two_samples (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M)
    (hn : 2^κ < n) (big : 2^(3*κ*(2*width 1 (M*2*2) 2)) < n)
    (pos : ∀ i, 0 ≤ π i) (total : ∑ i, π i = 1)
    (bd : Affordable t (cost (3*κ) t (M*2)) π Can)
    (mono : ∀ {X Y}, X ⊆ Y → P X → P Y)
    (one : ∀ i, 0 < π i → Residual.Reliable t (3*κ) (M*2+1) (PaidBy t Can P i)) :
    Residual.Reliable t κ M P := by
  have a := reliable_half (by have := Nat.two_pow_pos κ; omega : 2 ≤ n) pos total one
  exact Residual.bind hn a (fun _ h => pay ht tp (by omega) big pos total bd mono h) mono mp

end
end Designs.Sampling
