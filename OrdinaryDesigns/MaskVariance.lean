module

public import OrdinaryDesigns.MaskSecond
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

variable [Fintype α] {D : Die α} {V : α → Family n t} {h : ℕ}

def residual (K : Family n k) (w : Face n k → ℝ) (s : ℝ) (e : Face n t) (L : Family n t) :=
  volume K w e L - s^(k.choose t-1)*bit (e ∈ L)

theorem residual_sq (K : Family n k) (w : Face n k → ℝ) (s : ℝ) (e : Face n t)
    (L : Family n t) :
    residual K w s e L ^ 2 = volume K w e L^2 -
      2*s^(k.choose t-1)*volume K w e L + (s^(k.choose t-1))^2*bit (e ∈ L) := by
  unfold residual
  by_cases m : e ∈ L
  · rw [bit_yes m]
    ring
  rw [bit_no m, volume_zero m]
  ring

theorem variance_calc {b : ℕ} {x y z : ℝ} (bp : 1 ≤ b)
    (sp : 0 ≤ s) (sl : s ≤ 1) (dp : 0 ≤ δ)
    (first : s^b - δ ≤ x) (second : y ≤ s^(b+(b-1)) + δ + (b:ℝ)*δ) (unit : z ≤ s+δ) :
    y - 2*s^(b-1)*x + (s^(b-1))^2*z ≤ (b+4:ℝ)*δ := by
  have v : s^b = s^(b-1)*s := by rw [← pow_succ,Nat.sub_add_cancel bp]
  rw [pow_add,v] at second
  rw [v] at first
  have h := pow_le_one₀ sp sl (n := b-1)
  have i := pow_le_one₀ (pow_nonneg sp (b-1)) h (n := 2)
  have a := mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ 2*s^(b-1))
  have b' := mul_le_mul_of_nonneg_left unit (sq_nonneg (s^(b-1)))
  linarith only [second,a,b',mul_le_mul_of_nonneg_right h dp,mul_le_mul_of_nonneg_right i dp]

theorem Weights.variance (f : Weights A F K w C) (m : e ∈ A) (ht : t ≤ k)
    (acc : Accurate D V A h s δ) (l : 2*k.choose t ≤ h)
    (sp : 0 ≤ s) (sl : s ≤ 1) (dp : 0 ≤ δ) (pairs : PairBound t K w δ) :
    D.avg (fun i => residual K w s e (V i)^2) ≤ ((k.choose t:ℝ)+4)*δ := by
  have bp := Nat.choose_pos ht
  simp_rw [residual_sq]
  rw [D.add,D.sub,D.mul,D.mul]
  exact variance_calc bp sp sl dp (f.first m acc (by omega))
    (f.second m acc l sp dp pairs) (acc.one (by omega) m)

theorem Die.deviation (D : Die α) (f : α → ℝ) (ep : 0 < ε)
    (sq : D.avg (fun i => f i ^ 2) ≤ ε^2) :
    D.avg (fun i => |f i|) ≤ ε := by
  have h : ∀ i, 2*ε*|f i| ≤ f i ^ 2 + ε^2 := by
    intro i
    nlinarith only [sq_nonneg (|f i|-ε),sq_abs (f i)]
  have q := D.mono h
  rw [D.mul,D.add,D.const] at q
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε by positivity)
  linarith only [q,sq]

end
end Designs.Masks
