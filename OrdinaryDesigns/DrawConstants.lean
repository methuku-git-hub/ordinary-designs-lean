module

public import OrdinaryDesigns.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Draw
open Finset Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t h m C l D κ J K u : ℕ} {F : Family n k}

theorem eventually_many (ht : 1 ≤ t) : ∀ᶠ n : ℕ in atTop, n ≤ N n t ^ 2 := by
  filter_upwards [eventually_ge_atTop (2*t+4)] with n hn
  have h : n-t ≤ N n t := by
    have := choose_grows (n-t) t ht
    rwa [Nat.sub_add_cancel (by omega : t ≤ n)] at this
  exact (show n ≤ 2*N n t by omega).trans (by
    rw [sq]; exact Nat.mul_le_mul_right _ (by omega))

theorem column_length (ht : 1 ≤ t) (hk : t ≤ k) (hh : 1 ≤ h) :
    ∃ κ : ℕ, 1 ≤ κ ∧ ∀ᶠ n : ℕ in atTop, n ≤ 2^(κ*columns k t h n) := by
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pos := amount_pos hk hh
  obtain ⟨κ,hκ⟩ := exists_nat_gt (2/(amount k t h * Real.log 2))
  have large : 2 ≤ ((κ:ℝ)+1) * (amount k t h * Real.log 2) :=
    ((div_lt_iff₀ (mul_pos pos log2)).mp hκ).le.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  refine ⟨κ+1,by omega,?_⟩
  filter_upwards [eventually_many ht,(logRows_grow ht).eventually (eventually_ge_atTop 0),
    (rows_grow ht).eventually (eventually_ge_atTop 1)] with n size lp np
  apply size.trans
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have p : (0:ℝ) < N n t := Nat.cast_pos.mpr np
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have b : amount k t h * logRows t n ≤ (columns k t h n:ℝ) := Nat.le_ceil _
  change 2*logRows t n ≤ _
  linarith only [mul_le_mul_of_nonneg_right large lp,
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ((κ:ℝ)+1)*Real.log 2)]

theorem log_le_blocks (hk : t < k) (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, logRows t n ≤ B n k t := by
  filter_upwards [(logRows_over_B hk ht 1).eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop k] with n h kn
  rw [pow_one] at h
  exact (div_le_iff₀ (Nat.cast_pos.mpr (block_pos kn t) : (0:ℝ) < B n k t)).mp h.le
    |>.trans_eq (one_mul _)

theorem ClockBounds.budget (H : ClockBounds n k t h m C l D)
    (big : logRows t n ≤ B n k t) (hj : 8*b k t ≤ J) (hk : 1 ≤ K)
    (hf : J*K*delta t F ≤ B n k t) :
    4*b k t*(delta t F + jointQuota k t h C m) ≤ B n k t := by
  have small := mul_le_mul_of_nonneg_right (gap_small H.strength) (zero_le_one.trans H.log)
  have le : 8*b k t*jointQuota k t h C m ≤ B n k t := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have cost := H.charge
    unfold tilt at cost
    linarith only [cost,big,small,H.log]
  have g : 8*b k t ≤ J*K := hj.trans (Nat.le_mul_of_pos_right J hk)
  have cap := (Nat.mul_le_mul_right (delta t F) g).trans hf
  rw [Nat.mul_add]
  have eq : 8*b k t = 2*(4*b k t) := by ring
  rw [eq,Nat.mul_assoc 2] at cap le
  omega

theorem envelope_small (hk : t ≤ k) (ht : 1 ≤ t) (h C A u : ℕ) :
    ∀ᶠ n in atTop, (2*u:ℝ) * envelope k t h C A n ≤ 1 := by
  have e := (envelope_limit hk ht h C A).const_mul (2*(u:ℝ))
  rw [mul_zero] at e
  exact (e.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le

end
end Designs.Draw
