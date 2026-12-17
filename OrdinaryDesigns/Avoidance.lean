module

public import OrdinaryDesigns.PrivateRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs
open Finset Real
noncomputable section

variable {n k t v : ℕ} {p δ M a : ℝ} {A : Family n k} {s : Family n t}

def meanBad (A : Family n k) (p : ℝ) (v : ℕ) (s : Family n t) :=
  ∑ e ∈ s, rowRisk A p v e

theorem mean_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Family n k) (v : ℕ) (s : Family n t) :
    0 ≤ meanBad A p v s := sum_nonneg fun e _ => (risk_bounds hp hp' A v e).1

@[simp] theorem chance_empty (A : Family n k) (p : ℝ) (v t : ℕ) :
    chance A p v (∅ : Family n t) = 1 := by
  unfold chance
  rw [show adequate (k := k) v (∅ : Family n t) = fun _ => True by
    funext D; simp [adequate], pr_true]

theorem chance_mono {s' : Family n t} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (sub : s ⊆ s') : chance A p v s' ≤ chance A p v s :=
  pr_mono hp hp' fun _ _ h e he => h e (sub he)

private theorem exp_quad (x : ℝ) (hx : 0 ≤ x) : exp (-x) ≤ 1-x+x*x := by
  have le := mul_le_mul_of_nonneg_left (add_one_le_exp x) (exp_pos (-x)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at le
  apply le_of_mul_le_mul_right _ (show 0 < x+1 by positivity)
  linarith only [le, show 0 ≤ x*x*x by positivity]

/-- Uniform lower bound: the loss from the exponential is at most the
largest one-row probability, regardless of the number of rows. -/
theorem lower_avoidance (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (rare : ∀ e ∈ s, rowRisk A p v e ≤ a) :
    exp (-meanBad A p v s) - a ≤ chance A p v s := by
  induction s using Finset.induction_on with
  | empty => simpa [meanBad] using ha
  | @insert e s he ih =>
    have prev := ih fun i hi => rare i (mem_insert_of_mem hi)
    let x := rowRisk A p v e
    let y := exp (-meanBad A p v s)
    obtain ⟨hx, hx'⟩ := risk_bounds hp hp' A v e
    have hy : y ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mean_nonneg hp hp' A v s))
    have hy0 : 0 ≤ y := (exp_pos _).le
    have xu : x ≤ a := rare e (mem_insert_self _ _)
    have est : exp (-x) * y - a ≤ (1-x) * (y-a) := by
      have q := mul_le_mul_of_nonneg_right (exp_quad x hx) hy0
      have b := mul_le_mul_of_nonneg_left hy (mul_nonneg hx hx)
      have c := mul_le_mul_of_nonneg_left xu hx
      change rowRisk A p v e * rowRisk A p v e * y ≤ _ at b
      dsimp only [x] at *
      linarith only [q,b,c]
    rw [show meanBad A p v (insert e s) = x + meanBad A p v s from sum_insert he,
      neg_add, exp_add]
    exact est.trans ((mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr hx')).trans
      (chance_lower hp hp' e))

/-- Stop the exponential comparison once the mean reaches M. The bound
avoids any compactness or subsequence argument for oscillating means. -/
theorem upper_avoidance (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 ≤ δ)
    (half : δ ≤ 1/2) (hm : 0 ≤ M)
    (small : ∀ e f : Face n t, e ≠ f → (overlap A e f : ℝ) * p ≤ δ)
    (s : Family n t) :
    chance A p v s ≤ exp (-min (meanBad A p v s) M) + 2*δ*M := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [chance_empty, meanBad, sum_empty, min_eq_left hm, neg_zero, exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  | @insert e s he ih =>
    let x := rowRisk A p v e
    let y := meanBad A p v s
    have hx : 0 ≤ x := (risk_bounds hp hp' A v e).1
    have hx' : x ≤ 1 := (risk_bounds hp hp' A v e).2
    rw [show meanBad A p v (insert e s) = x + y from sum_insert he]
    by_cases h : M ≤ y
    · rw [min_eq_right (h.trans (le_add_of_nonneg_left hx))]
      rw [min_eq_right h] at ih
      exact (chance_mono hp hp' (subset_insert e s)).trans ih
    have hy := le_of_not_ge h
    rw [min_eq_left hy] at ih
    have add := chance_upper (v := v) (s := s) (e := e) hp hp'
      (fun f hf => small e f (fun eq => he (eq ▸ hf))) hd half
    have z : 1-x ≤ exp (-x) := by simpa [sub_eq_neg_add] using add_one_le_exp (-x)
    have i1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx')
    have i2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ x*(2*δ) by positivity)
    have i3 := mul_le_mul_of_nonneg_right z (exp_pos (-y)).le
    have i4 : exp (-x) * exp (-y) ≤ exp (-min (x+y) M) := by
      rw [← exp_add, ← neg_add]
      exact exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
    change chance _ _ _ _ ≤ (1 - x) * chance A p v s + x * (2 * δ * y) at add
    change (1-x) * chance A p v s ≤ (1-x) * (exp (-y) + 2*δ*M) at i1
    linarith only [add,i1,i2,i3,i4]

theorem all_rows (F : Family n k) (p : ℝ) (v : ℕ) (ht : t ≤ k) :
    chance (allowed F) p v (univ : Family n t) = bernoulli F p (MinDegree t v) ∧
      meanBad (allowed F) p v (univ : Family n t) = psi t v F p := by
  constructor
  · have eq : adequate (k := k) v (univ : Family n t) = MinDegree t v := by
      funext D
      simp [adequate, MinDegree]
    rw [chance, eq]
    rfl
  · exact sum_congr rfl fun e _ => by rw [risk_eq, allowed_degree F e ht]

end
end Designs
