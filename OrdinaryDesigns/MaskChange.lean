module

public import OrdinaryDesigns.MaskUpdate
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

variable [Fintype α] {D : Die α} {V : α → Family n t} {h : ℕ}

def nextDensity (b : ℕ) (a s : ℝ) := s * exp (-(a * s^(b-1)))

theorem next_power (b j : ℕ) (a s : ℝ) :
    nextDensity b a s ^ j = exp (-(a*((j:ℝ)*s^(b-1)))) * s^j := by
  rw [nextDensity,mul_pow,← exp_nat_mul,mul_comm]
  congr 2
  ring

theorem PairBound.change (h : PairBound t K w δ) (pos : ∀ B, 0 ≤ w B)
    (dp : 0 ≤ δ) (ap : 0 ≤ a) (al : a ≤ 1) (sp : 0 ≤ s) (S L : Family n t) :
    |bit (S ⊆ L)*exp (-(a*rate K w S L)) -
        exp (-(a*((S.card:ℝ)*s^(k.choose t-1)))) * bit (S ⊆ L)| ≤
      (S.card:ℝ)^2*δ + ∑ e ∈ S, |residual K w s e L| := by
  by_cases m : S ⊆ L
  · rw [bit_yes m,one_mul,mul_one]
    apply (decay_diff (mul_nonneg ap (rate_nn pos _ _ _)) (by positivity)).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg ap]
    apply (mul_le_of_le_one_left (abs_nonneg _) al).trans
    apply (abs_sub_le _ (∑ e ∈ S, volume K w e L) _).trans
    apply add_le_add (h.rate_error pos dp S L)
    have eq : (∑ e ∈ S, residual K w s e L) =
        (∑ e ∈ S, volume K w e L) - S.card*s^(k.choose t-1) := by
      unfold residual
      rw [sum_sub_distrib,sum_congr (s₁ := S) (f := fun e => s^(k.choose t-1)*bit (e ∈ L))
        rfl (fun e v => by rw [bit_yes (m v),mul_one] : ∀ e ∈ S,
          s^(k.choose t-1)*bit (e ∈ L) = s^(k.choose t-1)),sum_const,nsmul_eq_mul]
    rw [← eq]
    exact abs_sum_le_sum_abs _ _
  rw [bit_no m,mul_zero,zero_mul,sub_zero,abs_zero]
  exact add_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)

theorem Weights.mean_change (f : Weights A F K w C) (ht : t ≤ k)
    (acc : Accurate D V A h s δ) (l : 2*k.choose t ≤ h)
    (sp : 0 ≤ s) (sl : s ≤ 1) (dp : 0 ≤ δ) (pairs : PairBound t K w δ)
    (ep : 0 < ε) (small : ((k.choose t:ℝ)+4)*δ ≤ ε^2)
    (ap : 0 ≤ a) (al : a ≤ 1) (sub : S ⊆ A) :
    |D.avg (fun i => bit (S ⊆ V i)*exp (-(a*rate K w S (V i)))) -
        exp (-(a*((S.card:ℝ)*s^(k.choose t-1)))) * D.prob (fun i => S ⊆ V i)| ≤
      (S.card:ℝ)^2*δ + S.card*ε := by
  rw [Die.prob,← D.mul,← D.sub]
  apply (D.abs_le _).trans
  apply (D.mono (fun i => pairs.change f.pos dp ap al sp S (V i))).trans
  rw [D.add,D.const,D.sum S (fun e i => |residual K w s e (V i)|)]
  apply add_le_add le_rfl
  have bound (e) (m : e ∈ S) := D.deviation (fun i => residual K w s e (V i)) ep
    ((f.variance (sub m) ht acc l sp sl dp pairs).trans small)
  exact (sum_le_sum bound).trans_eq (by rw [sum_const,nsmul_eq_mul])

end
end Designs.Masks
