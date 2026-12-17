module

public import OrdinaryDesigns.ListMoment
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {A L R κ M r : ℕ} {V W : Family n t} {Q : Family n k} {v : Face n t}

variable {H E : ℕ}

def cross (k : ℕ) (V W : Family n t) :=
  touching k V ∩ touching k W

def coefficient (k E : ℕ) := E*(2^k*(2*k))

theorem cross_count (hk : t < k) (hn : 2*k ≤ n) (mp : 0 < m)
    (small : L*m*delta (t-1) V ≤ n) (disj : Disjoint V W) (few : W.card ≤ E*m) :
    L*(cross k V W).card ≤ coefficient k E*B n k t := by
  let D := touching k V
  have sub : cross k V W ⊆ W.biUnion (fun f => D.filter fun T => f.val ⊆ T.val) := by
    intro T ht
    obtain ⟨h,h'⟩ := mem_inter.mp ht
    obtain ⟨f,hf,sub⟩ := mem_biUnion.mp h'
    exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨h,(mem_filter.mp sub).2⟩⟩
  apply Nat.le_of_mul_le_mul_left _ mp
  rw [← Nat.mul_assoc,Nat.mul_comm m L]
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum fun f hf => contacts hk hn (disjoint_right.mp disj hf) small).trans
  rw [sum_const,Nat.nsmul_eq_mul]
  apply (Nat.mul_le_mul_right _ few).trans_eq
  unfold coefficient; ring

def tilt (κ M H : ℕ) : ℝ := ((κ:ℝ)*M+1)*H

theorem cross_cost (hk : t < k) (hn : 2*k ≤ n) (mp : 0 < m)
    (small : L*m*delta (t-1) V ≤ n) (disj : Disjoint V W) (few : W.card ≤ E*m)
    (hr : r ≤ m) (a : ℝ)
    (lp : 0 < L) (large : exp a * b k t * coefficient k E ≤ (L:ℝ)) :
    exp a / B n k t * (r * b k t * ((cross k V W).card:ℝ)) ≤ m := by
  have p : 0 < (B n k t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d; omega))
  have l : 0 < (L:ℝ) := by positivity
  have est : (L:ℝ)*(cross k V W).card ≤ (coefficient k E:ℝ)*B n k t :=
    by exact_mod_cast cross_count hk hn mp small disj few
  let q := ((cross k V W).card:ℝ)
  have h : exp a * b k t * q ≤ (B n k t:ℝ) := by
    apply (mul_le_mul_iff_right₀ l).mp
    have bound := mul_le_mul_of_nonneg_left est
      (show (0:ℝ) ≤ exp a * b k t from by positivity)
    unfold q
    linarith only [bound,mul_le_mul_of_nonneg_right large p.le]
  apply le_trans _ (Nat.cast_le.mpr hr)
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  unfold q at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r)]

end
end Designs.Repair
