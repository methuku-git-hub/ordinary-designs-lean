module

public import OrdinaryDesigns.MaskWeights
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

variable {H : Family n (k+t)} {ξ : ℝ} {Y : Face n (k+t)}

/-- Each template permits the local signed correction at all of its
rows. The discrepancy may have either sign. -/
structure Templates (A : Family n t) (F : Family n k) (H : Family n (k+t))
    (p c ξ : ℝ) : Prop where
  ht : t ≤ k
  np : 0 < n
  pp : 0 < p
  cp : 0 < c
  xp : 0 < ξ
  valid : ∀ Y ∈ H, ∀ B : Face n k, B.val ⊆ Y.val → B ∈ legal A F
  many : ∀ e ∈ A, c*(n:ℝ)^k ≤ degree H e.val
  gap : ∀ e ∈ A, |p*(n:ℝ)^(k-t) - degree (legal A F) e.val| ≤ ξ*(n:ℝ)^(k-t)

def offset (A : Family n t) (F : Family n k) (H : Family n (k+t)) (p : ℝ) (e : Face n t) :=
  (p*(n:ℝ)^(k-t) - degree (legal A F) e.val) / (degree H e.val:ℝ)

def onTile (A : Family n t) (F : Family n k) (H : Family n (k+t)) (p : ℝ)
    (Y : Face n (k+t)) (T : Face n k) :=
  ∑ e ∈ A with e.val ⊆ Y.val, offset A F H p e * coeff e Y T

def shift (A : Family n t) (F : Family n k) (H : Family n (k+t)) (p : ℝ) (T : Face n k) :=
  ∑ Y ∈ H, onTile A F H p Y T

theorem onTile_off (A : Family n t) (F : Family n k) (H : Family n (k+t))
    (p : ℝ) (m : ¬T.val ⊆ Y.val) : onTile A F H p Y T = 0 :=
  sum_eq_zero fun e _ => by rw [zero_off _ _ _ m,mul_zero]

theorem Templates.shift_off (h : Templates A F H p c ξ) (m : T ∉ legal A F) :
    shift A F H p T = 0 :=
  sum_eq_zero fun _ a => onTile_off _ _ _ _ (fun b => m (h.valid _ a _ b))

theorem Templates.positive (h : Templates A F H p c ξ) (m : e ∈ A) :
    (0:ℝ) < degree H e.val :=
  (mul_pos h.cp (pow_pos (Nat.cast_pos.mpr h.np) _)).trans_le (h.many e m)

theorem Templates.shift_sum (h : Templates A F H p c ξ) (m : e ∈ A) :
    ∑ T ∈ through (legal A F) e, shift A F H p T =
      p*(n:ℝ)^(k-t) - degree (legal A F) e.val := by
  have eq : ∑ T ∈ through (legal A F) e, shift A F H p T =
      ∑ T : Face n k with e.val ⊆ T.val, shift A F H p T := by
    apply sum_subset
    · intro T j
      exact mem_filter.mpr ⟨mem_univ _,in_trace.mp (through_iff.mp j).2⟩
    intro T j no
    exact h.shift_off fun b => no (through_iff.mpr ⟨b,in_trace.mpr (mem_filter.mp j).2⟩)
  have localY (Y : Face n (k+t)) (_ : Y ∈ H) :
      (∑ T : Face n k with e.val ⊆ T.val, onTile A F H p Y T) =
        if e.val ⊆ Y.val then offset A F H p e else 0 := by
    unfold onTile
    rw [sum_comm]
    have each (u) (j : u ∈ A.filter fun f => f.val ⊆ Y.val) :
        (∑ T : Face n k with e.val ⊆ T.val, offset A F H p u * coeff u Y T) =
          if u = e then offset A F H p u else 0 := by
      rw [← mul_sum,correct h.ht _ _ _ (mem_filter.mp j).2,mul_ite,mul_one,mul_zero]
    rw [sum_congr rfl each,sum_ite_eq']
    simp [m]
  rw [eq]
  unfold shift
  rw [sum_comm,sum_congr rfl localY,← sum_filter,sum_const,nsmul_eq_mul,offset]
  exact mul_div_cancel₀ _ (h.positive m).ne'

end
end Designs.Masks
