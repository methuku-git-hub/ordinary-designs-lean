module

public import OrdinaryDesigns.ProductLaw
public import OrdinaryDesigns.Window
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs
open Finset Real
open scoped Classical
noncomputable section

variable {α : Type} {p : ℝ} {M h v : ℕ}

theorem pr_filter (A : Finset α) (p : ℝ) (q : α → Prop) [DecidablePred q]
    (f : Finset α → Prop) :
    pr A p (fun D => f (D.filter q)) = pr (A.filter q) p f := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a A ha ih =>
    rw [pr_insert ha, filter_insert]
    by_cases h : q a
    · rw [ite_eq_left h, pr_insert (show a ∉ A.filter q from fun h => ha (mem_filter.mp h).1)]
      simp only [filter_insert, h, ite_true, ih]
      rw [ih (fun D => f (insert a D))]
    · simp only [filter_insert, h, ite_false, ih]
      ring

theorem pr_card (A : Finset α) (p : ℝ) (v : ℕ) :
    pr A p (fun D => D.card < v) = lowerTail A.card v p := by
  unfold lowerTail
  have eqP : pr A p (fun D => D.card < v) =
      ∑ D ∈ A.powerset, if D.card < v then atom p A.card D.card else 0 := by
    apply sum_congr rfl
    intro D _
    by_cases h : D.card < v <;> simp [h]
  rw [eqP, sum_powerset_apply_card (x := A) (fun i => if i < v then atom p A.card i else 0)]
  have eq (j : ℕ) : A.card.choose j • (if j < v then atom p A.card j else 0) =
      if j < v then bin p A.card j else 0 := by
    split <;> simp [bin, nsmul_eq_mul, mul_comm]
  simp_rw [eq]
  rw [← sum_filter]
  apply sum_subset
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
  · intro j hj hn
    have h : A.card < j := by
      have h' : ¬ j < A.card + 1 := fun lt =>
        hn (mem_filter.mpr ⟨mem_range.mpr lt,mem_range.mp hj⟩)
      omega
    simp [bin, Nat.choose_eq_zero_of_lt h]

theorem pr_count (A : Finset α) (p : ℝ) (q : α → Prop) [DecidablePred q] (v : ℕ) :
    pr A p (fun D => (D.filter q).card < v) = lowerTail (A.filter q).card v p := by
  rw [pr_filter A p q (fun D => D.card < v), pr_card]

theorem pr_none (A : Finset α) (p : ℝ) (q : α → Prop) [DecidablePred q] :
    pr A p (fun D => (D.filter q).card = 0) = (1-p)^(A.filter q).card := by
  simpa [lowerTail, bin, atom, Nat.lt_one_iff] using pr_count A p q 1

theorem lowerTail_ge (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : 1 ≤ v) (M : ℕ) :
    (1-p)^M ≤ lowerTail M v p := by
  have h := single_le_sum (f := bin p M) (fun i _ => bin_nonneg hp hp' M i)
    (mem_range.mpr (show 0 < v from hv))
  simpa [bin, atom, lowerTail] using h

/-- A generating-function bound, valid also when v exceeds the population. -/
theorem lowerTail_le (hp : 0 ≤ p) (hp' : p ≤ 1) (vh : v ≤ h) (M : ℕ) :
    lowerTail M v p ≤ (2:ℝ)^h * exp (-(p * M / 2)) := by
  let r := fun j => (p/2)^j * (1-p)^(M-j) * (M.choose j : ℝ)
  have pos (j : ℕ) : 0 ≤ r j :=
    mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg hp zero_le_two) _)
      (pow_nonneg (sub_nonneg.mpr hp') _)) (Nat.cast_nonneg _)
  have bound (j : ℕ) (hj : j ∈ range v) : bin p M j ≤ (2:ℝ)^h * r j := by
    have e : bin p M j = (2:ℝ)^j * r j := by
      unfold bin atom r
      rw [← mul_assoc ((2:ℝ)^j), ← mul_assoc ((2:ℝ)^j), ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      ((mem_range.mp hj).le.trans vh)) (pos j)
  have extendSum : ∑ j ∈ range v, r j ≤ ∑ j ∈ range (M+1), r j := by
    by_cases hv : v ≤ M+1
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hv) fun i _ _ => pos i

    apply Eq.ge
    apply sum_subset (range_mono (le_of_not_ge hv))
    intro j _ hj
    have h' : M < j := by rw [mem_range] at hj; omega
    simp [r, Nat.choose_eq_zero_of_lt h']
  have mag : ∑ j ∈ range (M+1), r j ≤ exp (-(p * M / 2)) := by
    unfold r
    rw [← add_pow, show -(p * M / 2) = M * (-(p/2)) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith) _ _
    exact (show p/2+(1-p) = -(p/2)+1 by ring).le.trans (add_one_le_exp _)
  apply (sum_le_sum bound).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (extendSum.trans mag) (by positivity)

end
end Designs
