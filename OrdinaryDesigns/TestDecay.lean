module

public import OrdinaryDesigns.CandidateTiles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

open Lopsided
variable {z D : ℝ} {s : ℕ}

theorem record_many (m : X ∈ records M tiles A K) :
    X.toRight.card < wt (total X.toLeft) := by
  have c := (mem_filter.mp m).2.2.1
  rw [weight_total c]
  exact (mem_filter.mp m).2.1.trans_le (by
    simpa using sum_le_sum (s := X.toLeft) (fun f mf =>
      show 1 ≤ wt f from card_pos.mpr (member c mf).2.1))

theorem total_bills (lp : 0 ≤ l) (a : Light M k tiles l δ) (rp : 0 ≤ r)
    (price : δ + 2*r*delta t K ≤ l) (limit : exp (l*b k t) ≤ 2)
    (A : Family n t) :
    ∑ X ∈ records M tiles A K, bill (2*l) r X ≤ A.card * δ := by
  calc
    _ ≤ ∑ X ∈ records M tiles A K,
        ∑ e ∈ A with e ∈ supp (total X.toLeft), bill (2*l) r X := by
      apply sum_le_sum
      intro X m
      obtain ⟨e,h⟩ := card_pos.mp (show 0 < (supp (total X.toLeft)).card from
        (Nat.zero_le _).trans_lt (record_many m))
      exact single_le_sum (fun _ _ => bill_pos _ rp _)
        (mem_filter.mpr ⟨rep_support (mem_filter.mp m).2.2.2 h,h⟩)
    _ ≤ _ := by
      simp_rw [sum_filter (s := A)]
      rw [sum_comm]
      have h := sum_le_sum (s := A) fun e _ => row_record lp a rp price limit A e
      simpa only [sum_filter,sum_const,nsmul_eq_mul] using! h

/-- A lower tail for connected tests, keeping an exponential factor
in the weight threshold after paying for every possible witness. -/
theorem record_tail (hp : 0 ≤ p) (hp' : p ≤ 1) (lp : 0 ≤ l) (zl : l ≤ z)
    (low : ∀ f ∈ reps M k tiles A, 64*z*wt f ≤ (detects K f).card*p)
    (m : X ∈ records M tiles A K) (large : s ≤ wt (total X.toLeft)) :
    pr K p (fails K (32*z) X) ≤ exp (-(z*s))*bill (2*l) (exp (-z)*p) X := by
  let f := total X.toLeft
  have head : 64*z*wt f ≤ (tests K X).card*p := low _ (mem_filter.mp m).2.2.2
  have joint := joint_tail hp hp' (show tests K X ⊆ K from filter_subset _ _)
    (subset_disjSum.mp (record_sub m)).2 (z := 32*z*wt f) (by linarith)
  apply joint.trans
  rw [bill_eq _ _ m,mul_pow,← exp_nat_mul,mul_comm (p^_),← mul_assoc,
    ← mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  rw [exp_le_exp]
  have small : (X.toRight.card:ℝ) ≤ wt f := Nat.cast_le.mpr (record_many m).le
  have big : (s:ℝ) ≤ wt f := Nat.cast_le.mpr large
  have zp := lp.trans zl
  change _ ≤ -(z*s) + -(2*l*wt f) + X.toRight.card * -z
  linarith [mul_le_mul_of_nonneg_left small zp, mul_le_mul_of_nonneg_left big zp,
    mul_le_mul_of_nonneg_right zl (Nat.cast_nonneg (wt f) : (0:ℝ) ≤ _)]

def ConnectedDetection (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (Q : Family n k) (s : ℕ) (γ : ℝ) :=
  ∀ f ∈ reps M k tiles A, Linked tiles Q (supp f) → s ≤ wt f →
    γ*wt f ≤ (detects Q f).card

theorem connected_tail (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (lp : 0 ≤ l) (zl : l ≤ z)
    (low : ∀ f ∈ reps M k tiles A, 64*z*wt f ≤ (detects K f).card*p)
    (a : Light M k tiles l δ)
    (price : δ + 2*(exp (-z)*p)*delta t K ≤ l) (limit : exp (l*b k t) ≤ 2) (s : ℕ) :
    pr K p (fun Q => ¬ConnectedDetection M tiles A Q s (32*z)) ≤
      exp (-(z*s))*(A.card*δ) := by
  let F := (records M tiles A K).filter fun X => s ≤ wt (total X.toLeft)
  apply le_trans (pr_union_le hp hp' F (fails K (32*z)) ?_)
  · have rp : 0 ≤ exp (-z)*p := by positivity
    have cost := total_bills lp a rp price limit A
    have est := sum_le_sum (s := F) fun X m =>
      record_tail hp hp' lp zl low (mem_filter.mp m).1 (mem_filter.mp m).2
    rw [← mul_sum] at est
    exact est.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        bill_pos _ rp _)).trans cost) (exp_pos _).le)
  intro Q q no
  unfold ConnectedDetection at no
  push Not at no
  obtain ⟨f,m,b,c,d⟩ := no
  obtain ⟨X,x,h,rfl⟩ := record_exists sep sub cover q m b
  refine ⟨X,mem_filter.mpr ⟨x,c⟩,h,?_⟩
  apply lt_of_le_of_lt _ d
  exact Nat.cast_le.mpr (card_le_card fun T u =>
    mem_filter.mpr ⟨(mem_inter.mp u).2,(mem_filter.mp (mem_inter.mp u).1).2⟩)

end
end Designs.Fourier
