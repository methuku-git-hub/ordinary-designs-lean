module

public import OrdinaryDesigns.RoundMean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

def factor (B θ : ℝ) := 1-(B-1)*θ

structure Scale (C : ℕ) (B D ε θ δ p : ℝ) : Prop where
  width : 1 ≤ B
  positive : 0 < D
  tolerance : 0 ≤ ε
  small : ε ≤ 1/2
  step : 0 < θ
  slack : θ ≤ δ
  width_step : 2*B*θ ≤ 1
  degree : (C:ℝ) ≤ δ*D
  rate : 0 ≤ p
  prob : p ≤ 1
  eq : p*D = θ

variable {B : ℝ}

theorem Scale.loss (s : Scale C B D ε θ δ p) {r : ℕ}
    (lo : (B-1)*((1-ε)*D) ≤ (r:ℝ)+(B-1)^2*C)
    (hi : (r:ℝ) ≤ (B-1)*((1+ε)*D)) :
    |(r:ℝ)*p-(B-1)*θ| ≤ B*ε*θ+B^2*δ*θ ∧ (r:ℝ)*p ≤ 2*B*θ := by
  have bp := s.width
  have pp := s.rate
  have ep := s.tolerance
  have dp := s.positive
  have de := s.step.le.trans s.slack
  have th := s.step
  have upper : (r:ℝ)*p ≤ (B-1)*((1+ε)*θ) := by
    rw [← s.eq]
    linarith only [mul_le_mul_of_nonneg_right hi pp]
  have charge : (B-1)^2*C*p ≤ B^2*δ*θ := by
    have h := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ B-1)
      (by linarith : B-1 ≤ B) 2) s.degree (Nat.cast_nonneg _) (sq_nonneg _)
    rw [← s.eq]
    linarith only [mul_le_mul_of_nonneg_right h pp]
  have lower : (B-1)*((1-ε)*θ) ≤ (r:ℝ)*p+(B-1)^2*C*p := by
    rw [← s.eq]
    linarith only [mul_le_mul_of_nonneg_right lo pp]
  have err : 0 ≤ ε*θ := mul_nonneg ep th.le
  have err' : 0 ≤ B^2*δ*θ := by positivity
  constructor
  · rw [abs_le]
    constructor <;> linarith only [lower,charge,upper,err,err']
  have bound := mul_le_mul_of_nonneg_right (mul_le_mul
    (show B-1 ≤ B by linarith) (show 1+ε ≤ 2 by linarith [s.small])
    (by linarith) (by linarith)) th.le
  linarith only [bound,upper]

theorem Scale.miss (s : Scale C B D ε θ δ p) {r : ℕ}
    (lo : (B-1)*((1-ε)*D) ≤ (r:ℝ)+(B-1)^2*C)
    (hi : (r:ℝ) ≤ (B-1)*((1+ε)*D)) :
    |(1-p)^r - factor B θ| ≤ 5*B^2*(ε+δ)*θ := by
  obtain ⟨err,le⟩ := s.loss lo hi
  have h := miss_bounds s.rate s.prob r (le.trans s.width_step)
  have th := s.step.le
  have bound := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) s.rate) le 2
  have sq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s.slack th) (sq_nonneg B)
  have high := mul_le_mul_of_nonneg_right (show B ≤ 5*B^2 by nlinarith [s.width])
    (mul_nonneg s.tolerance th)
  unfold factor
  rw [abs_le]
  obtain ⟨u,v⟩ := abs_le.mp err
  obtain ⟨x,y⟩ := abs_le.mp h
  constructor <;> linarith only [u,v,x,y,bound,sq,high]

end
end Designs.Round
