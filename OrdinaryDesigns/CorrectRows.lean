module

public import OrdinaryDesigns.BalanceData
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section

variable {n k t j D A : ℕ} {G : Family n t} {F : Family n k}

variable {H : Family n (k+t)}


def charge (G : Family n t) (F : Family n k) (H : Family n (k+t)) (e : Face n t) : ℝ :=
  (short G F e : ℝ) / degree H e.val

def adjust (G : Family n t) (F : Family n k) (H : Family n (k+t))
    (Y : Face n (k+t)) (T : Face n k) : ℝ :=
  ∑ e ∈ G with e.val ⊆ Y.val, charge G F H e * coeff e Y T

def patch (G : Family n t) (F : Family n k) (H : Family n (k+t)) (T : Face n k) : ℝ :=
  ∑ Y ∈ H, adjust G F H Y T

def weight (G : Family n t) (F : Family n k) (H : Family n (k+t)) (T : Face n k) : ℝ :=
  ((if T ∈ legal G F then 1 else 0) + patch G F H T) / B n k t

theorem adjust_off (G : Family n t) (F : Family n k) (H : Family n (k+t))
    (Y : Face n (k+t)) (T : Face n k) (no : ¬T.val ⊆ Y.val) :
    adjust G F H Y T = 0 := by
  exact sum_eq_zero fun e _ => by rw [zero_off _ _ _ no,mul_zero]

theorem Data.off (ok : Data G F H) (T : Face n k) (no : T ∉ legal G F) :
    weight G F H T = 0 := by
  have z : patch G F H T = 0 := sum_eq_zero fun Y hy =>
    adjust_off _ _ _ Y T fun sub => no (ok.localLegal Y hy T sub)
  rw [weight,ite_eq_right no,z,add_zero,zero_div]

theorem Data.pos (ok : Data G F H) : 0 < B n k t ∧ 0 < templates n k t := by
  have := ok.big
  exact ⟨Nat.choose_pos (by unfold d; omega),Nat.choose_pos (by omega)⟩

theorem Data.patch_sum (ok : Data G F H) (f : Face n t) (hf : f ∈ G) :
    (∑ T : Face n k with f.val ⊆ T.val, patch G F H T) = short G F f := by
  have part (Y : Face n (k+t)) (_ : Y ∈ H) :
      (∑ T : Face n k with f.val ⊆ T.val, adjust G F H Y T) =
        if f.val ⊆ Y.val then charge G F H f else 0 := by
    unfold adjust
    rw [sum_comm]
    have each (e) (he : e ∈ G.filter fun e => e.val ⊆ Y.val) :
        (∑ T : Face n k with f.val ⊆ T.val, charge G F H e * coeff e Y T) =
          if e = f then charge G F H e else 0 := by
      rw [← mul_sum,correct ok.high.le _ _ _ (mem_filter.mp he).2,mul_ite,mul_one,mul_zero]
    rw [sum_congr rfl each,sum_ite_eq']
    simp [hf]
  have dp : 0 < degree H f.val := by have := ok.many f hf; have := ok.pos.2; omega
  unfold patch
  rw [sum_comm,sum_congr rfl part,← sum_filter,sum_const,nsmul_eq_mul,charge]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr dp : (0 : ℝ) < degree H f.val).ne'

theorem Data.balanced (ok : Data G F H) (f : Face n t) (hf : f ∈ G) :
    (∑ T : Face n k with f.val ⊆ T.val, weight G F H T) = 1 := by
  have le : degree (legal G F) f.val ≤ B n k t :=
    (degree_mono (subset_univ _) f.val).trans_eq (full_degree f ok.high.le)
  have first : (∑ T : Face n k with f.val ⊆ T.val, if T ∈ legal G F then (1:ℝ) else 0) =
      degree (legal G F) f.val := by
    rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]
    have sub : ((univ : Family n k).filter fun T => f.val ⊆ T.val ∧ T ∈ legal G F) =
        (legal G F).filter fun T => f.val ⊆ T.val := by ext; simp [and_comm]
    rw [sub]
    rfl
  unfold weight
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  rw [first,ok.patch_sum f hf,short,← Nat.cast_add,Nat.add_sub_of_le le,
    mul_inv_cancel₀ (Nat.cast_pos.mpr ok.pos.1 : (0:ℝ) < B n k t).ne']

end
end Designs.Balance
