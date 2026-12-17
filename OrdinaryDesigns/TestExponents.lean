module

public import OrdinaryDesigns.TestRoute
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {i : Pick n t} {F : Face n t → Site n} {y : Face n t}

variable {r : Face n (2*t)} {P : Pick n t → Prop} {D : ℝ} {q : ℕ}

def exponent (k t q h : ℕ) :=
  q*(k.choose t-1) + ((h+(k+t)).choose t - h.choose t)

def pointsUsed (k t q : ℕ) := 2*t + q*(k-t) + (k+t)

def bulk (b : ℕ) := fee b ^ (2^b+2)

def maxPower (b : ℕ) : ℕ := 2^b*2^b + 2^b + 2^b

theorem bulk_pos (b : ℕ) : 0 < bulk b := pow_pos (fee_pos _) _

theorem cost_eq (n k t b q j : ℕ) (a : ℝ) :
    cost n k t b q j a = fee b ^ (q+2) *
      ((a⁻¹)^(exponent k t q j) / (n:ℝ)^(pointsUsed k t q)) := by
  unfold cost exponent pointsUsed scale
  simp only [Nat.choose_self,Nat.add_sub_cancel_left,mul_pow,pow_add,
    pow_mul',← inv_pow,div_eq_mul_inv,mul_inv]
  ring

theorem cost_upper (ap : 0 < a) (qb : q ≤ 2^b) :
    cost n k t b q j a ≤ bulk b *
      ((a⁻¹)^(exponent k t q j) / (n:ℝ)^(pointsUsed k t q)) := by
  rw [cost_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (fee_ge b) (by omega : q+2 ≤ 2^b+2))
    (by positivity)

theorem exp_bound (qb : q ≤ 2^b) (kb : k ≤ b) (le : j+(k+t) ≤ b) (s : d ≤ b) :
    exponent k t q j + d.choose t ≤ maxPower b := by
  have l : ∀ i ≤ b, i.choose t ≤ 2^b := fun i p =>
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) p)
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul qb ((Nat.sub_le _ _).trans (l k kb)))
    ((Nat.sub_le _ _).trans (l _ le))) (l _ s)

theorem huge (ap : 0 < a) (dp : 0 < δ) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ a^(maxPower b) * δ * (n:ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1 / (a^(maxPower b) * δ)))] with n h
  exact (div_le_iff₀' (by positivity)).mp h

theorem mark_one (ap : 0 < a) (al : a ≤ 1) (G : Family n t) (X : Site n) :
    1 ≤ mark G a X := one_le_pow₀ ((one_le_inv₀ ap).mpr al)

theorem inv_bound (ap : 0 < a) (al : a ≤ 1)
    (h : d.choose t + j ≤ totalRows G X) :
    (a⁻¹)^j ≤ a^(d.choose t)*mark G a X := by
  have p := pow_le_pow_right₀ ((one_le_inv₀ ap).mpr al) h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p (pow_pos ap (d.choose t)).le)
  rw [pow_add,← mul_assoc,inv_pow a (d.choose t),mul_inv_cancel₀ (pow_pos ap _).ne',one_mul]

end
end Designs.Testing
