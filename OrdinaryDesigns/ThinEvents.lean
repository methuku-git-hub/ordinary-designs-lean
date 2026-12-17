module

public import OrdinaryDesigns.ThinnedMoments
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

abbrev Event (n k t m : ℕ) := Lists n k t m → Bits n t m → Prop

def prob (w : Face n k → ℝ) (E : Event n k t m) := avg w (fun x z => if E x z then 1 else 0)

theorem avg_mono (law : Balanced G F w) {f g : Lists n k t m → Bits n t m → ℝ}
    (le : ∀ x z, f x z ≤ g x z) : avg w f ≤ avg w g :=
  sum_le_sum fun x _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (le _ _) (mass_nonneg law x z)

theorem union {ι : Type} (law : Balanced G F w) (E : Event n k t m)
    (S : Finset ι) (P : ι → Event n k t m)
    (sub : ∀ x z, E x z → ∃ i ∈ S, P i x z) :
    prob w E ≤ ∑ i ∈ S, prob w (P i) := by
  let f := fun x z => ∑ i ∈ S, if P i x z then (1:ℝ) else 0
  have le (x) (z) : (if E x z then (1:ℝ) else 0) ≤ f x z := by
    dsimp only [f]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    by_cases h : E x z
    · obtain ⟨i,hi,p⟩ := sub x z h
      rw [ite_eq_left h]
      exact_mod_cast (card_pos.mpr (show (S.filter fun i => P i x z).Nonempty from
        ⟨i,mem_filter.mpr ⟨hi,p⟩⟩) : 1 ≤ _)
    rw [ite_eq_right h]; exact Nat.cast_nonneg _
  apply (avg_mono law le).trans_eq
  simp only [avg,prob,f,mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun x _ => sum_comm

theorem or_bound (law : Balanced G F w) {E P Q : Event n k t m}
    (sub : ∀ x z, E x z → P x z ∨ Q x z) : prob w E ≤ prob w P + prob w Q := by
  have z := union law E (univ : Finset Bool) (fun b => if b then Q else P)
    (fun x z h => (sub x z h).elim (fun hp => ⟨false,mem_univ _,hp⟩)
      (fun hq => ⟨true,mem_univ _,hq⟩))
  simpa [add_comm] using z

def rate (a : ℝ) := a*exp a - (exp a - 1)

theorem rate_pos {a : ℝ} (h : a ≠ 0) : 0 < rate a := by
  have le := mul_lt_mul_of_pos_right (add_one_lt_exp (neg_ne_zero.mpr h)) (exp_pos a)
  rw [← exp_add,neg_add_cancel,exp_zero] at le
  unfold rate; linarith

theorem chernoff (ht : t ≤ k) (hn : k ≤ n) (law : Balanced G F w)
    (a : ℝ) (h : Face n k → ℝ) (pos : ∀ T, 0 ≤ h T) (le : ∀ T, h T ≤ 1)
    (μ : ℝ) (mean : (∑ e : Face n t, ∑ _j : Fin m, pointMean w h e) = μ)
    (E : Event n k t m) (deviation : ∀ x z, E x z → a*exp a*μ ≤ a * score h x z) :
    prob w E ≤ exp (-rate a*μ) := by
  have h0 := moment (m := m) ht hn law a h pos le
  rw [mean] at h0
  have step (x) (z) : exp (a*exp a*μ) * (if E x z then 1 else 0) ≤ exp (a * score h x z) := by
    by_cases b : E x z
    · rw [ite_eq_left b,mul_one]; exact exp_le_exp.mpr (deviation _ _ b)
    rw [ite_eq_right b,mul_zero]
    exact (exp_pos _).le
  apply (mul_le_mul_iff_right₀ (exp_pos (a*exp a*μ))).mp
  rw [← exp_add,show a*exp a*μ + -rate a*μ = (exp a-1)*μ by unfold rate; ring]
  apply le_trans _ h0
  apply le_trans _ (avg_mono law step)
  simp only [prob,avg,mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end
end Designs.Thin
