module

public import OrdinaryDesigns.ChargeBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A X : Finset α} {J U V : Finset ι} {f : α → ℝ}
  {p a s δ C u ε ξ : ℝ} {n t : ℕ}

variable {I H Y Z : Site n} {B D : Finset (Site n)}
  {R : α → Site n → ℝ} {w : ℕ} {W : Finset (Fin w)}

open Poisson

theorem rows_mean (hn : w ≤ n) (tw : t ≤ W.card) (sp : 0 ≤ s) (ss : s ≤ 1) (Y : Site n) :
    rate n t W s * (∑ f : Fin w ↪ Fin n, rowsAt t W f Y) * n^Y.card ≤
      2*tick s*n^t := by
  have price := (rate_bound hn tw s).trans (by linarith [tick_large sp ss] : s ≤ 2*tick s)
  have big : (degree (univ : Family n t) Y:ℝ) * n^Y.card ≤ (n:ℝ)^t := by
    by_cases d : Y.card ≤ t
    · have h := Nat.mul_le_mul_right (n^Y.card) (full_degree_le
        (⟨Y,rfl⟩ : Face n Y.card) d)
      rw [← pow_add,Nat.sub_add_cancel d] at h
      exact_mod_cast h
    have z : degree (univ : Family n t) Y = 0 := card_eq_zero.mpr
      (eq_empty_of_forall_notMem fun e m => d ((card_le_card (mem_filter.mp m).2).trans_eq e.property))
    rw [z,Nat.cast_zero,zero_mul]
    positivity
  rw [rows_sum,mul_left_comm, mul_comm (degree (univ : Family n t) Y:ℝ),mul_assoc]
  exact mul_le_mul price big (by positivity) (mul_nonneg zero_le_two (tick_pos sp))

theorem large_multiplicity (hn : 4*t ≤ n) (W : Finset (Fin w))
    (j : ℕ) (start : t ≤ j) (end' : j ≤ 2*t) :
    multiplicity n j W * n^j ≤
      multiplicity n t W * n^t * (2*w+1)^(j-t) := by
  induction j, start using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    by_cases np : n = 0
    · omega
    have hj : j < n := by omega
    have hs : n ≤ 2*(n-j) := by omega
    have step : multiplicity n (j+1) W * n ≤ multiplicity n j W * (2*w+1) := by
      have iw : W.card - j ≤ w := (Nat.sub_le _ _).trans (by simpa using card_le_univ W)
      calc
        _ ≤ multiplicity n (j+1) W * (2*(n-j)) := Nat.mul_le_mul_left _ hs
        _ = 2 * ((n-j)*multiplicity n (j+1) W) := by ring
        _ = multiplicity n j W * (2*(W.card-j)) := by rw [multiplicity_next hj]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    calc
      _ = multiplicity n (j+1) W * n * n^j := by rw [pow_succ']; ring
      _ ≤ multiplicity n j W * (2*w+1) * n^j := Nat.mul_le_mul_right _ step
      _ ≤ _ := by
        rw [mul_right_comm,show j+1-t = j-t+1 by omega,pow_succ,← mul_assoc]
        exact Nat.mul_le_mul_right _ (ih (by omega))

def gain (w t : ℕ) : ℝ := (2*w+1)^(2*t)

theorem gain_one (w t : ℕ) : 1 ≤ gain w t := one_le_pow₀ (by simp)

theorem tiles_mean (hn : w ≤ n) (large : 4*t ≤ n) (tw : t ≤ W.card)
    (sp : 0 ≤ s) (ss : s ≤ 1) (y : Y.card ≤ 2*t) :
    rate n t W s * (∑ f : Fin w ↪ Fin n, tilesAt W f Y) * n^Y.card ≤
      (2*gain w t)*tick s*n^t := by
  have rp := rate_nonneg n t W sp
  have tp := tick_pos sp
  by_cases d : Y.card ≤ t
  · apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum fun f _ => tiles_le_rows tw d f) rp) (by positivity))
    apply (rows_mean hn tw sp ss Y).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right zero_le_two (gain_one w t)) tp) (by positivity)
  have bound : (multiplicity n Y.card W:ℝ) * n^Y.card ≤
      multiplicity n t W * (n:ℝ)^t * gain w t := by
    unfold gain
    exact_mod_cast (large_multiplicity large W _ (by omega : t ≤ Y.card) y).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega : Y.card-t ≤ 2*t)))
  rw [tiles_sum,mul_assoc]
  apply (mul_le_mul_of_nonneg_left bound rp).trans
  have price := (rate_bound hn tw s).trans (by linarith [tick_large sp ss] : s ≤ 2*tick s)
  rw [← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price (by positivity :
    0 ≤ (n:ℝ)^t)) (zero_le_one.trans (gain_one w t))).trans_eq (by ring)

end
end Designs.Cut
