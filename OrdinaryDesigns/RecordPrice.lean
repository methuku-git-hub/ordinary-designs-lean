module

public import OrdinaryDesigns.RecordCosts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

open Lopsided
variable {x y J : ℝ}

/-- Large local weight pays for the additional blocks used to certify
connectivity. The bound is independent of the sampling rate. -/
def Heavy (M k : ℕ) [NeZero M] (tiles : Finset (Family n t)) (l J : ℝ) :=
  ∀ f ∈ atoms M k tiles, J+2 ≤ l*wt f

theorem heavy_record (a : Heavy M k tiles l J) (m : X ∈ records M tiles A K)
    (jp : 0 ≤ J) (yp : y ≤ 1) :
    1 + (y+J) * X.toRight.card ≤ l * wt (total X.toLeft) := by
  have sub := (subset_disjSum.mp (record_sub m)).1
  have many : (X.toRight.card:ℝ)+1 ≤ X.toLeft.card := by
    exact_mod_cast (show X.toRight.card+1 ≤ X.toLeft.card from (mem_filter.mp m).2.1)
  have z := sum_le_sum (s := X.toLeft) fun f h => a f (sub h)
  rw [← mul_sum,← Nat.cast_sum,← weight_total (mem_filter.mp m).2.2.1,sum_const,nsmul_eq_mul] at z
  apply le_trans _ z
  nlinarith [mul_le_mul_of_nonneg_right many (show 0 ≤ J+2 by linarith),
    mul_le_mul_of_nonneg_right yp (Nat.cast_nonneg X.toRight.card : (0:ℝ) ≤ _)]

theorem pay_record {i j : ℕ} {v w : ℝ}
    (hp : 0 ≤ p) (few : 1 + (y+J)*i ≤ l*w)
    (small : x*j ≤ l*w) (mean : 64*l*w ≤ v) :
    2 * (p^i * exp (-v/16)) * exp (y*i + x*j) ≤
      exp (-(2*l*w)) * (exp (-J)*p)^i := by
  have two : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two
    (mul_nonneg (pow_nonneg hp _) (exp_pos _).le)) (exp_pos _).le).trans
  rw [mul_pow,← exp_nat_mul]
  calc
    _ = exp (1+(-v/16)+(y*i+x*j)) * p^i := by simp only [exp_add]; ring
    _ ≤ exp (-(2*l*w) + i * -J) * p^i :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (pow_nonneg hp _)
    _ = _ := by rw [exp_add,mul_assoc]

theorem record_price (a : Heavy M k tiles l J) (jp : 0 ≤ J) (lp : 0 ≤ l)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (xp : 0 ≤ x) (yp : y ≤ 1) (size : x*delta t K ≤ l)
    (low : ∀ f ∈ reps M k tiles A, 64*l*wt f ≤ (detects K f).card*p) :
    Affordable K p (records M tiles A K) (fails K l) toRight (tests K)
      (bill (2*l) (exp (-J)*p)) x y := by
  intro X m
  let f := total X.toLeft
  have pos : 0 ≤ (wt f:ℝ) := Nat.cast_nonneg _
  have head : 64*l*wt f ≤ (tests K X).card*p := low _ (mem_filter.mp m).2.2.2
  have small : x*(tests K X).card ≤ l*wt f := by
    calc
      _ ≤ x*((wt f:ℝ) * delta t K) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast test_size K f) xp
      _ = x*delta t K*wt f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right size pos
  rw [bill_eq _ _ m]
  constructor
  · have z : exp (-J)*p ≤ 1 :=
      (mul_le_of_le_one_left hp (exp_le_one_iff.mpr (neg_nonpos.mpr jp))).trans hp'
    exact (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans (pow_le_one₀ (by positivity) z)
  have joint := joint_tail hp hp' (show tests K X ⊆ K from filter_subset _ _)
    (subset_disjSum.mp (record_sub m)).2 (z := l*wt f) (by nlinarith [mul_nonneg lp pos])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left joint (by norm_num : (0:ℝ) ≤ 2))
    (exp_pos _).le).trans (pay_record hp (heavy_record a m jp yp) small head)

end
end Designs.Fourier
