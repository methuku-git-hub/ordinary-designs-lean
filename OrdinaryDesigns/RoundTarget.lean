module

public import OrdinaryDesigns.RoundAccuracy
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

variable {B : ℝ}

def nextError (B ε θ δ : ℝ) := ε + 24*B^2*(ε+δ)*θ

theorem Scale.factor_le (s : Scale C B D ε θ δ p) :
    1/2 ≤ factor B θ ∧ factor B θ ≤ 1 := by
  unfold factor
  have b := s.width_step
  have z := mul_nonneg (sub_nonneg.mpr s.width) s.step.le
  constructor <;> linarith [s.step]

theorem Scale.advance (s : Scale C B D ε θ δ p)
    {d y μ : ℝ} (lo : (1-ε)*D ≤ d) (hi : d ≤ (1+ε)*D)
    (mean : |μ - d*factor B θ| ≤ d*(5*B^2*(ε+δ)*θ))
    (err : |y-μ| ≤ δ*θ*D) :
    |y - factor B θ*D| ≤ nextError B ε θ δ * (factor B θ*D) := by
  have b := s.width
  have dp := s.positive
  have ep := s.tolerance
  have th := s.step
  have de := s.step.le.trans s.slack
  have d2 : d ≤ 2*D := hi.trans (mul_le_mul_of_nonneg_right
    (show 1+ε ≤ 2 by linarith [s.small]) dp.le)
  have target : |d*factor B θ-factor B θ*D| ≤ ε*(factor B θ*D) := by
    have z : 0 ≤ factor B θ := (by linarith [s.factor_le.1])
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right lo z,
      mul_le_mul_of_nonneg_right hi z]
  have a := mean.trans (mul_le_mul_of_nonneg_right d2 (by positivity))
  have err' : |y-μ| ≤ B^2*(ε+δ)*θ*D :=
    err.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith [show 1 ≤ B^2 by nlinarith,
        mul_nonneg (show 0 ≤ B^2-1 by nlinarith) de, mul_nonneg (sq_nonneg B) ep] :
        δ ≤ B^2*(ε+δ)) th.le) dp.le)
  have extra := mul_le_mul_of_nonneg_left s.factor_le.1
    (show (0:ℝ) ≤ B^2*(ε+δ)*θ*D by positivity)
  obtain ⟨d₁,d₂⟩ := abs_le.mp target
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  obtain ⟨e₁,e₂⟩ := abs_le.mp err'
  unfold nextError
  have pay := (show (0:ℝ) ≤ B^2*(ε+δ)*θ*D by positivity)
  rw [abs_le]
  constructor <;> linarith only [d₁,d₂,a₁,a₂,e₁,e₂,pay,extra]

theorem mean_bound (reg : Regular C ε D G F X E u)
    (s : Scale C (b k t) D ε θ δ p) (v : Face n t) :
    |Coin.mean E p (score E u v) - (star E u v).card*factor (b k t) θ| ≤
      (star E u v).card*(5*(b k t:ℝ)^2*(ε+δ)*θ) := by
  have one (i) (hi : i ∈ star E u v) :
      |(1-p)^(other E u v i).card - factor (b k t) θ| ≤ 5*(b k t:ℝ)^2*(ε+δ)*θ := by
    obtain ⟨h,hv⟩ := mem_star.mp hi
    have sub := (erase_subset v _).trans (legal_rows reg h)
    have eq : (((rows t u i).erase v).card:ℝ) = b k t - (1:ℝ) := by
      rw [card_erase_of_mem hv,num_rows,Nat.cast_sub (by exact_mod_cast s.width : 1 ≤ b k t),
        Nat.cast_one]
    have lo := zone_fine reg sub
    have up := zone_upper reg sub
    rw [eq] at lo up
    exact s.miss lo up
  rw [expectation,← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum one)

end
end Designs.Round
