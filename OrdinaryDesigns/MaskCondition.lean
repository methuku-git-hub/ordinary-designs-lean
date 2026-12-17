module

public import OrdinaryDesigns.MaskMajority
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

open Words Residual Trials Sampling
variable [Fintype ι] {mask : ι → γ → Family n t} {σ μ : ℝ} {M d₀ : ℕ}

variable [Fintype α] {D : Die α} {R : α → Family n k}

theorem spread_restrict (np : 0 < n)
    (h : Spread D R ((M:ℝ)/(n:ℝ)^(k-t))) (size : ∀ i, delta t (R i) ≤ q)
    {P : α → Prop} (hp : 1/2 ≤ D.prob P)
    {E : Family n k → Prop} (good : ∀ i, P i → E (R i)) :
    SpreadSupply t q (8*M) E := by
  have pp : 0 < D.prob P := by linarith
  refine ⟨α,inferInstance,R,restrict D P,fun i =>
    div_nonneg (mul_nonneg (D.positive i) (bit_pos _)) pp.le,restrict_sum P hp,?_,?_⟩
  · intro i m
    refine ⟨size i,good i ?_⟩
    by_contra no
    simp [restrict,bit_no no] at m
  intro T ne
  have l := (restrict_test P hp (fun i => T ⊆ R i)).trans
    (mul_le_mul_of_nonneg_left (h T) (by norm_num : (0:ℝ) ≤ 2))
  apply (mul_le_mul_of_nonneg_left l (by positivity :
    (0:ℝ) ≤ 4 * (((n^Designs.d k t)^T.card : ℕ):ℝ))).trans
  have f : (8:ℝ) ≤ (8:ℝ)^T.card := by
    exact_mod_cast (Nat.le_self_pow (card_pos.mpr ne).ne' 8)
  unfold Designs.d
  push_cast
  rw [div_pow,mul_pow (8:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ (M:ℝ)^T.card))
  apply le_of_eq
  field_simp
  ring

theorem Supply.restrict (np : 0 < n) {H : ι → Family n t} (h : Supply H F ε q M)
    {E : Family n k → Prop}
    (good : ∀ X, Fintype.card ι ≤ 2*(univ.filter fun j => Supported (H j) F X ε).card → E X) :
    SpreadSupply t q (8*M) E := by
  obtain ⟨α,inst,D,X,u,size,ok⟩ := h
  have half := D.majority (fun j i => Supported (H j) F (X i) ε) ok
  exact spread_restrict np u size half (fun i => good (X i))

theorem two_exp : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]

theorem power_cost {m : ℕ} (cp : 0 < c) (l : 1 ≤ c*d₀) :
    (2:ℝ)^(m/d₀) ≤ exp (c*m) := by
  have z : (((m/d₀:ℕ):ℝ)*d₀) ≤ m := by exact_mod_cast Nat.div_mul_le_self m d₀
  apply (pow_le_pow_left₀ (by norm_num) two_exp _).trans
  rw [← exp_nat_mul,mul_one,exp_le_exp]
  apply (le_mul_of_one_le_right (by positivity) l).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left z cp.le

theorem group_cost {m l : ℕ} (cp : 0 < c) (large : 1 ≤ c*m) (l₀ : 1 ≤ c*d₀)
    (ab : 4*c*m ≤ σ^2*l) (size : a ≤ exp (c*m)) (pos : 0 ≤ a) :
    2*a*((2:ℝ)^(m/d₀)*exp (-(σ^2*l))) ≤ 1 := by
  have u : (2:ℝ) ≤ exp (c*m) := two_exp.trans (exp_le_exp.mpr large)
  apply (mul_le_mul (mul_le_mul u size pos (exp_pos _).le)
    (mul_le_mul_of_nonneg_right (power_cost cp l₀) (exp_pos (-(σ^2*l))).le)
    (by positivity) (by positivity)).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_one_iff]
  linarith

end
end Designs.Masks
