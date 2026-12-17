module

public import OrdinaryDesigns.SampleCounts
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

/-- Mean of a weighted sum of independent indicators. -/
theorem weighted_mean (A : Finset α) (p : ℝ) (f : α → ℝ) :
    Coin.mean A p (fun D => ∑ i ∈ D, f i) = p * ∑ i ∈ A, f i := by
  let w (i : α) (D : Finset α) : ℝ := f i * if i ∈ D then 1 else 0
  have eq (D : Finset α) (m : D ∈ A.powerset) :
      ∑ i ∈ D, f i = ∑ i ∈ A, w i D := by
    have l : A.filter (· ∈ D) = D := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hi => mem_powerset.mp m hi)
    simp only [w,mul_ite,mul_one,mul_zero,← sum_filter,l]
  have h : Coin.mean A p (fun D => ∑ i ∈ D, f i) =
      Coin.mean A p (fun D => ∑ i ∈ A, w i D) :=
    sum_congr rfl fun D m => congrArg _ (eq D m)
  rw [h,Coin.expectation_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  unfold w
  rw [Coin.linear,Coin.indicator,Round.present p hi,mul_comm]

theorem upper_tail (hp : 0 ≤ p) (hs : p ≤ 1) (cp : 0 < C)
    (pos : ∀ i ∈ A, 0 ≤ f i) (lim : ∀ i ∈ A, f i ≤ C)
    (mean : p * ∑ i ∈ A, f i ≤ a) (δ : ℝ) :
    pr A p (fun X => 2*a + δ < ∑ i ∈ X, f i) ≤ exp (-(δ/C)) := by
  let w := fun i => f i / C
  have wp (i) (m : i ∈ A) : 0 ≤ w i := div_nonneg (pos i m) cp.le
  have wl (i) (m : i ∈ A) : w i ≤ 1 := (div_le_one cp).mpr (lim i m)
  have cost : Coin.Changes A w (fun X => ∑ i ∈ X, w i) := by
    intro i m D
    by_cases e : i ∈ D
    · simpa only [insert_eq_of_mem e,sub_self,abs_zero] using wp i m
    dsimp only
    rw [sum_insert e,add_sub_cancel_right,abs_of_nonneg (wp i m)]
  have m : p * ∑ i ∈ A, w i ≤ a/C := by
    unfold w
    simp only [div_eq_mul_inv,← sum_mul,← mul_assoc]
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right mean cp.le
  have q : ∑ i ∈ A, p*(w i)^2 ≤ a/C := by
    apply le_trans _ m
    rw [mul_sum]
    exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left
      (sq_le (wp i h) (wl i h)) hp
  let r := (2*a+δ)/C
  apply (mul_le_mul_iff_right₀ (exp_pos r)).mp
  apply le_trans _ ((Coin.bounded hp hs cost wl).trans ?_)
  · rw [← Coin.indicator,← Coin.linear]
    apply Coin.mono hp hs
    intro D _
    split
    next h =>
      rw [mul_one,exp_le_exp]
      unfold w r
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (le_of_lt h) cp.le
    rw [mul_zero]; exact (exp_pos _).le
  rw [← exp_add,exp_le_exp,weighted_mean]
  exact (add_le_add m q).trans_eq (by unfold r; ring)

end
end Designs.Cut
