module

public import OrdinaryDesigns.NeighborCount
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {κ M s : ℕ} {a : ℝ}

def error (n M : ℕ) := exp (-(M:ℝ)*log n)

theorem error_pay (pn : 0 < n) (M : ℕ) : ((n^M:ℕ):ℝ) * error n M = 1 := by
  rw [power_exact _ pn,error,← exp_add,neg_mul,add_neg_cancel,exp_zero]

theorem loose_union (hn : 2 ≤ n) (law : Balanced G F w) {E P Q : Event n k t m}
    (sub : ∀ x z, E x z → P x z ∨ Q x z)
    (p : prob w P ≤ error n (M+1)) (q : prob w Q ≤ error n (M+1)) :
    prob w E ≤ error n M := by
  apply (or_bound law sub).trans
  apply (add_le_add p q).trans
  rw [← two_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ n by exact_mod_cast hn) (exp_pos _).le)
  have pn : 0 < n := by omega
  change (n:ℝ) * error n (M+1) ≤ _
  rw [error,error,Nat.cast_add,Nat.cast_one,
    show (-((M:ℝ)+1)*log n) = -log n + (-(M:ℝ)*log n) by ring,
    exp_add,exp_neg,exp_log (Nat.cast_pos.mpr pn),← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_pos.mpr pn).ne',one_mul]

theorem rows_union (pn : 0 < n) (law : Balanced G F w) (E : Event n k t m)
    (P : Face n t → Event n k t m) (sub : ∀ x z, E x z → ∃ e, P e x z)
    (rare : ∀ e, prob w (P e) ≤ error n (M+t)) : prob w E ≤ error n M := by
  have size : ((univ : Family n t).card : ℝ) ≤ exp (t*log n) := by
    rw [card_univ,face_count,← power_exact _ pn,Nat.cast_le]
    exact Nat.choose_le_pow _ _
  apply (union_card law E _ P (fun x z h => by simpa only [mem_univ,true_and] using sub x z h)
    size (show 0 ≤ error n (M+t) from (exp_pos _).le) (fun e _ => rare e)).trans_eq
  rw [error,error,← exp_add,Nat.cast_add]
  congr 1; ring

theorem log_input (pn : 0 < n) (sz : n ≤ 2^(κ*m)) :
    log n ≤ (κ:ℝ)*m := by
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr pn)).mpr
  rw [← Nat.cast_mul]
  exact (Nat.cast_le.mpr sz).trans (power_pay _)

theorem choose_cost (k t κ M : ℕ) (nz : a ≠ 0) :
    ∃ s m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ, 0 < n → n ≤ 2^(κ*m) →
      exp (cost k t m a * s) ≤ error n M := by
  let c := rate a/6
  have pc : 0 < c := div_pos (rate_pos nz) (by norm_num)
  obtain ⟨s,hs⟩ := exists_nat_gt ((M:ℝ)*κ/c)
  obtain ⟨m₀,hm⟩ := exists_nat_gt (((exp |a| + 1)*b k t - log c + 1)/c)
  refine ⟨s,m₀+1,fun m big n pn sz => exp_le_exp.mpr ?_⟩
  have hm' := (div_lt_iff₀ pc).mp (hm.trans_le (Nat.cast_le.mpr (show m₀ ≤ m by omega)))
  have mp : 0 < m := by omega
  have logb := log_le_sub_one_of_pos (mul_pos pc (Nat.cast_pos.mpr mp))
  rw [log_mul pc.ne' (Nat.cast_pos.mpr mp).ne'] at logb
  have low : cost k t m a ≤ -c*m := by
    unfold cost
    have eq : rate a = 6*c := by unfold c; ring
    rw [eq]
    linarith only [hm',logb]
  apply (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg s)).trans
  have high := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pc).mp hs).le (Nat.cast_nonneg (α := ℝ) m)
  linarith only [high,mul_le_mul_of_nonneg_left (log_input pn sz) (Nat.cast_nonneg (α := ℝ) M)]

end
end Designs.Thin
