module

public import OrdinaryDesigns.ForcedTrials
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

theorem total_bound (H : Family n k) (W : Family n t) :
    ∑ e ∈ W, (degree H e.val : ℝ) ≤ H.card*b k t := by
  let z : Face n 0 := ⟨∅,rfl⟩
  have eq : ∑ e : Face n t, degree H e.val = H.card*b k t := by
    simpa [z,degree,b,L] using flag_count H z (Nat.zero_le t)
  rw [← Nat.cast_sum]
  exact_mod_cast (sum_le_sum_of_subset_of_nonneg (subset_univ W)
    (fun _ _ _ => Nat.zero_le _)).trans_eq eq

theorem total_shift (h : H ⊆ K) (sub : Q ⊆ K) (W : Family n t) :
    |totalDegree K W (H ∪ Q) - totalDegree K W Q| ≤ H.card*b k t := by
  rw [total_eq (union_subset h sub),total_eq sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (total_bound H W)
  apply sum_le_sum
  intro e _
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr
    (degree_mono (subset_union_right (s₁ := H) (s₂ := Q)) e.val)))]
  apply sub_le_iff_le_add.mpr
  unfold degree
  rw [filter_union]
  exact_mod_cast card_union_le _ _

def deviation (K : Family n k) (p : ℝ) (W : Family n t) (d : ℝ) (Q : Family n k) :=
  d*W.card ≤ |totalDegree K W Q - Coin.mean K p (totalDegree K W)|

theorem forced_deviation (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : H ⊆ K) (small : (H.card:ℝ)*b k t ≤ d*W.card)
    (ap : 0 ≤ a) (scale : a*b k t ≤ 1) :
    pr K p (fun Q => H ⊆ Q ∧ deviation K p W (2*d) Q) ≤
      p^H.card * (2 * exp ((around K W).card * (p*(a*b k t)^2) - a*(d*W.card))) := by
  rw [force h]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
  have z := Coin.two_sides hp hp' (filter_subset _ K) (total_change K W) ap scale (d*W.card)
  apply le_trans _ z
  apply pr_mono hp hp'
  intro Q s m
  have b := abs_sub_le (totalDegree K W (H ∪ Q)) (totalDegree K W Q)
    (Coin.mean K p (totalDegree K W))
  unfold deviation at m
  linarith [total_shift h s W]

theorem deviation_cost (hp : 0 ≤ p) (hp' : p ≤ 1) (h : H ⊆ K)
    (size : H.card ≤ W.card) (budget : (delta t K:ℝ)*p ≤ D)
    (large : (b k t:ℝ) ≤ c*D) (ap : 0 ≤ a) (scale : a*b k t ≤ 1)
    (cheap : 2*(a*b k t)^2 ≤ a*c) :
    pr K p (fun Q => H ⊆ Q ∧ deviation K p W (2*(c*D)) Q) ≤
      p^H.card * (2*exp (-(a*c/2*D*W.card))) := by
  have small : (H.card:ℝ)*b k t ≤ c*D*W.card :=
    (mul_comm _ _).le.trans (mul_le_mul large (Nat.cast_le.mpr size) (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans large))
  apply (forced_deviation hp hp' h small ap scale).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  have dp := (mul_nonneg (Nat.cast_nonneg _) hp).trans budget
  have b : ((around K W).card : ℝ) * p ≤ W.card*D := by
    calc
      _ ≤ (W.card:ℝ)*delta t K*p := mul_le_mul_of_nonneg_right
        (by exact_mod_cast around_size K W) hp
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right b (sq_nonneg (a*↑(Designs.b k t))),
    mul_le_mul_of_nonneg_right cheap (mul_nonneg dp (Nat.cast_nonneg W.card : (0:ℝ) ≤ _))]

end
end Designs.Trimming
