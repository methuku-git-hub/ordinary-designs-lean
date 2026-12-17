module

public import OrdinaryDesigns.TestExponents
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

theorem gain (ap : 0 < a) (al : a ≤ 1) (dp : 0 < δ) (l : δ ≤ D)
    (large : 1 ≤ a^(maxPower b)*δ*(n:ℝ)) (bound : j + d.choose t ≤ maxPower b) :
    (a⁻¹)^j ≤ a^(d.choose t) * mark G a X * D * (n:ℝ) := by
  have p := pow_le_pow_of_le_one ap.le al bound
  rw [inv_pow,inv_le_iff_one_le_mul₀' (by positivity)]
  apply large.trans
  calc
    _ ≤ a^(j+d.choose t)*D*(n:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul p l dp.le (by positivity)) (by positivity)
    _ = a^j*(a^(d.choose t)*D*(n:ℝ)) := by rw [pow_add]; ring
    _ ≤ _ := by
      have z := dp.trans_le l
      have m : a^(d.choose t) ≤ a^(d.choose t) * mark G a X :=
        le_mul_of_one_le_right (by positivity) (mark_one ap al G X)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right m z.le) (Nat.cast_nonneg _)) (by positivity)

theorem rate (np : 0 < n) (ap : 0 < a) (al : a ≤ 1) (dp : 0 < δ) (l : δ ≤ D)
    (large : 1 ≤ a^(maxPower b)*δ*(n:ℝ)) (bound : j + d.choose t ≤ maxPower b)
    (le : X.card ≤ d+q)
    (tight : X.card = d+q → d.choose t + j ≤ totalRows G X ∧ 1 ≤ D) :
    (a⁻¹)^j / (n:ℝ)^q ≤ price G a d X * D := by
  have np' : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have mg := mark_one ap al G X
  have pos := dp.trans_le l
  rw [price,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  let c := a^(d.choose t)*mark G a X*D
  have cp : 0 ≤ c := mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans mg)) pos.le
  rw [show a^(d.choose t)*(n:ℝ)^d*mark G a X*D*(n:ℝ)^q = c*(n:ℝ)^(d+q) by
    unfold c; rw [pow_add]; ring]
  rcases le.eq_or_lt with e|e
  · obtain ⟨rows,unit⟩ := tight e
    have p : (a⁻¹)^j ≤ c := (inv_bound ap al rows).trans
      (le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans mg)) unit)
    rw [e]
    exact mul_le_mul_of_nonneg_right p (by positivity)
  have p : (a⁻¹)^j ≤ c*(n:ℝ) := gain ap al dp l large bound
  refine (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (n:ℝ)^X.card)).trans ?_
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ np' e) cp

end
end Designs.Testing
