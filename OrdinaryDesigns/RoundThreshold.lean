module

public import OrdinaryDesigns.Schedule
public import OrdinaryDesigns.RepeatLaw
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

variable {B a D₀ : ℝ}

def Works (C : ℕ) (B θ δ a D₀ : ℝ) :=
  ∀ D ≥ D₀, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/2 → Feasible C B D ε θ δ (θ/D) a

theorem Plan.threshold (h : Plan C B θ δ a) : ∃ D₀ : ℝ, Works C B θ δ a D₀ := by
  have dp := h.slack
  have tp := h.step
  have ap := h.tilt
  obtain ⟨D₁,tail⟩ := tail_threshold (show 0 < a*δ*θ/2 by positivity) tp
  refine ⟨max D₁ (max (4*θ) (C/δ)),?_⟩
  intro D hd ε ep es
  obtain ⟨large,big⟩ := max_le_iff.mp hd
  obtain ⟨cut,cap⟩ := max_le_iff.mp big
  have pos : 0 < D := by linarith
  have rate : 0 ≤ θ/D := by positivity
  have small : θ/D ≤ 1/4 := by rw [div_le_iff₀ pos]; linarith
  have tiny : 8*(θ/D)^2 ≤ 1 := by nlinarith only [pow_le_pow_left₀ rate small 2]
  have sc : Scale C B D ε θ δ (θ/D) :=
    ⟨h.width,pos,ep,es,tp,h.small,h.width_step,(div_le_iff₀' dp).mp cap,
      rate,by linarith,div_mul_cancel₀ _ pos.ne'⟩
  refine ⟨sc,tiny,?_,ap,h.range,h.variance,?_,tail _ large pos⟩
  · unfold price
    linarith only [mul_le_mul_of_nonneg_right h.cost rate]
  unfold price
  linarith only [mul_le_mul_of_nonneg_right h.charge rate]

theorem Plan.iterate (h : Plan C (b k t) θ δ a)
    (works : Works C (b k t) θ δ a D₀) (ht : t ≤ k) (r : ℕ)
    (ep : 0 ≤ ε)
    (slack : (ε+δ)*exp (24*(b k t:ℝ)^2*θ*r) ≤ 1/2)
    (big : D₀*2^r ≤ D) (reg : Regular C ε D G F X E u) :
    Law (r*reward (b k t) θ) G F X := by
  induction r generalizing ε D G E with
  | zero => rw [Nat.cast_zero,zero_mul]; exact initial _ _ _
  | succ r ih =>
    let B := (b k t:ℝ)
    have dp := h.slack
    have tp := h.step
    have small : ε ≤ 1/2 := by
      apply le_trans _ slack
      apply le_trans (show ε ≤ ε+δ by linarith)
      exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
    have pos : 0 < D₀ := by exact (works D₀ le_rfl 0 le_rfl (by norm_num)).positive
    have large : D₀ ≤ D := (le_mul_of_one_le_right pos.le (one_le_pow₀
      (by norm_num : (1:ℝ) ≤ 2))).trans big
    have s := works D large ε ep small
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    apply compose ht (round reg s)
    intro V S reg'
    refine ih ?_ ?_ ?_ reg'
    · unfold nextError; positivity
    · have aux := add_one_le_exp (24*B^2*θ)
      have step : nextError B ε θ δ + δ ≤ (ε+δ)*exp (24*B^2*θ) := by
        unfold nextError
        linarith only [mul_le_mul_of_nonneg_left aux (show 0 ≤ ε+δ by positivity)]
      apply (mul_le_mul_of_nonneg_right step (exp_pos _).le).trans
      rw [mul_assoc,← exp_add]
      rw [Nat.cast_succ,mul_add,mul_one,add_comm (_ * (r:ℝ))] at slack
      exact slack
    rw [pow_succ] at big
    linarith only [big,mul_le_mul_of_nonneg_right s.toScale.factor_le.1 s.positive.le]

end
end Designs.Round
