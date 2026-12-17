module

public import OrdinaryDesigns.DegreeDeviation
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

def bad (t : ℕ) (K : Family n k) (p d : ℝ) (Q : Family n k) :=
  (univ : Family n t).filter fun e => d ≤ |(degree Q e.val : ℝ) - degree K e.val*p|

def side (K : Family n k) (p d : ℝ) (Q : Family n k) (W : Family n t) :=
  (∀ e ∈ W, d ≤ (degree Q e.val:ℝ) - degree K e.val*p) ∨
  (∀ e ∈ W, d ≤ -((degree Q e.val:ℝ) - degree K e.val*p))

theorem side_mono (h : side K p d Q W) (s : V ⊆ W) : side K p d Q V :=
  h.imp (fun g e m => g e (s m)) (fun g e m => g e (s m))

theorem side_deviation (h : side K p d Q W) (s : Q ⊆ K) : deviation K p W d Q := by
  unfold deviation
  rw [total_eq s,expected,← sum_sub_distrib]
  rcases h with h|h
  · apply le_trans _ (le_abs_self _)
    simpa only [sum_const,nsmul_eq_mul,mul_comm d] using! sum_le_sum h
  apply le_trans _ (neg_le_abs _)
  simpa only [sum_const,nsmul_eq_mul,mul_comm d,sum_neg_distrib] using! sum_le_sum h

theorem same_side (A : Family n t) (K : Family n k) (p d : ℝ) (Q : Family n k) :
    ∃ W ⊆ A, (A ∩ bad t K p d Q).card ≤ 2*W.card ∧ side K p d Q W := by
  let B := A.filter fun e => d ≤ (degree Q e.val:ℝ) - degree K e.val*p
  let C := A.filter fun e => d ≤ -((degree Q e.val:ℝ) - degree K e.val*p)
  have hit : A ∩ bad t K p d Q ⊆ B ∪ C := by
    intro e m
    obtain ⟨x,y⟩ := mem_inter.mp m
    exact mem_union.mpr ((le_abs.mp (mem_filter.mp y).2).imp
      (fun h => mem_filter.mpr ⟨x,h⟩) (fun h => mem_filter.mpr ⟨x,by linarith⟩))
  have c := (card_le_card hit).trans (card_union_le _ _)
  rcases le_total B.card C.card with b|b
  · exact ⟨C,filter_subset _ _,by omega,Or.inr fun e m => (mem_filter.mp m).2⟩
  exact ⟨B,filter_subset _ _,by omega,Or.inl fun e m => (mem_filter.mp m).2⟩

theorem few_bad (hp : 0 ≤ p) (hp' : p ≤ 1) (h : H ⊆ K) (budget : (delta t K:ℝ)*p ≤ D)
    (large : (b k t:ℝ) ≤ c*D) (ap : 0 ≤ a) (scale : a*b k t ≤ 1)
    (cheap : 2*(a*b k t)^2 ≤ a*c) (A : Family n t) (s : ℝ) (hs : (H.card:ℝ) ≤ s) :
    pr K p (fun Q => H ⊆ Q ∧ ∃ W ⊆ A, s ≤ (W.card:ℝ) ∧ side K p (2*(c*D)) Q W) ≤
      p^H.card * (2^A.card * (2*exp (-(a*c/2*D*s)))) := by
  let I := A.powerset.filter fun W => s ≤ (W.card:ℝ)
  let P (W : Family n t) (Q : Family n k) := H ⊆ Q ∧ deviation K p W (2*(c*D)) Q
  have bd (W) (m : W ∈ I) : pr K p (P W) ≤ p^H.card * (2*exp (-(a*c/2*D*s))) := by
    have sw := (mem_filter.mp m).2
    apply (deviation_cost hp hp' h (Nat.cast_le.mp (hs.trans sw)) budget large ap scale cheap).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp,neg_le_neg_iff]
    have pos : 0 ≤ a*c/2*D := by
      rw [show a*c/2*D = a*(c*D)/2 by ring]
      exact div_nonneg (mul_nonneg ap ((Nat.cast_nonneg _).trans large)) (by norm_num)
    exact mul_le_mul_of_nonneg_left sw pos
  apply (pr_union_le hp hp' I P ?_).trans
  · apply (sum_le_sum bd).trans
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have z : I.card ≤ 2^A.card := (card_le_card (filter_subset _ _)).trans_eq (card_powerset A)
    exact_mod_cast z
  rintro Q q ⟨inc,W,w,sb,j⟩
  exact ⟨W,mem_filter.mpr ⟨mem_powerset.mpr w,sb⟩,inc,side_deviation j q⟩

end
end Designs.Trimming
