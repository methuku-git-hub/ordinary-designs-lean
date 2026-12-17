module

public import OrdinaryDesigns.ArrivalLists
public import OrdinaryDesigns.DrawConstants
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Poisson
open Finset Real Filter Topology Draw
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [DecidableEq β] {A B : Finset β} {i : β}
  {f g : Finset β → Prop} {x u p R : ℝ} {m : ℕ}

variable {n k t q κ : ℕ} {K : Family n k} {F : Family n k → Prop}

def speed (t q κ : ℕ) := exp ((((t:ℝ)+(q+1))+1)*κ)

theorem speed_lower (t q : ℕ) (kp : 1 ≤ κ) : 2 ≤ speed t q κ := by
  have a : (1:ℝ) ≤ κ := by exact_mod_cast kp
  unfold speed
  exact le_trans (by nlinarith : (2:ℝ) ≤ (((t:ℝ)+(q+1))+1)*κ + 1) (add_one_le_exp _)

theorem large_B (ht : t < k) (tp : 1 ≤ t) :
    ∀ᶠ n : ℕ in atTop, log n ≤ 2*Designs.B n k t := by
  filter_upwards [eventually_many tp,log_le_blocks ht tp,eventually_ge_atTop 1] with n h j pos
  have eq : (n:ℝ) ≤ (N n t:ℝ)^2 := by exact_mod_cast h
  have a := log_le_log (Nat.cast_pos.mpr pos) eq
  rw [log_pow,Nat.cast_ofNat] at a
  unfold logRows at j
  linarith

theorem price (pn : 1 ≤ n) (sz : n ≤ 2^(κ*m)) (q : ℕ)
    (budget : speed t q κ * Designs.B n k t * x = log n) :
    N n t * extra (Designs.B n k t) m (speed t q κ) x ≤ ((n:ℝ)^(q+1))⁻¹ := by
  let v := (((t:ℝ)+(q+1))+1)*κ
  have pay : ((t:ℝ)+((q+1:ℕ):ℝ))*log n ≤ (m:ℝ)*v-log n := by
    unfold v
    push_cast
    linarith [mul_le_mul_of_nonneg_left (Thin.log_input pn sz)
      (show 0 ≤ ((t:ℝ)+(q+1))+1 by positivity)]
  have eq : extra (Designs.B n k t) m (speed t q κ) x = exp (-((m:ℝ)*v-log n)) := by
    rw [extra,budget]
    change (exp v)⁻¹ ^ m * _ = _
    rw [← exp_neg,← exp_nat_mul,← exp_add]
    congr 1
    ring
  rw [eq,mul_comm]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow n t :
    (N n t:ℝ) ≤ n^t) (exp_pos _).le).trans (Fourier.power_decay pn t (q+1) pay)

theorem count_bound (pn : 2 ≤ n) (hn : k ≤ n) (ht : t ≤ k)
    (R : ℝ) (rp : 1 ≤ R) (z : 0 ≤ x) (d : Down F)
    (cost : N n t * extra (Designs.B n k t) m R x ≤ ((n:ℝ)^(q+1))⁻¹)
    (risk : pr K (tick x) F ≤ ((n:ℝ)^(q+1))⁻¹) :
    n^q * (univ.filter fun y : Lists n k t m => F (seen y)).card ≤
      Fintype.card (Lists n k t m) := by
  have a := (compare_lists ht hn K m rp z d).trans (add_le_add risk cost)
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have b : Draw.chance (fun y : Lists n k t m => F (seen y)) ≤ ((n:ℝ)^q)⁻¹ := by
    apply a.trans
    rw [← two_mul]
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast pn : (2:ℝ) ≤ n) (by positivity :
      0 ≤ ((n:ℝ)^(q+1))⁻¹)).trans_eq
    rw [pow_succ]
    field_simp
  have ne : Nonempty (Lists n k t m) := by
    refine ⟨fun e _ => Classical.choice (Fintype.card_pos_iff.mp ?_)⟩
    rw [card_at ht]
    exact block_pos hn _
  have size : 0 < (Fintype.card (Lists n k t m):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [chance_card,div_le_iff₀ size,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm] at b
  exact_mod_cast b

end
end Designs.Poisson
