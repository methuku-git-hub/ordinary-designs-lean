module

public import OrdinaryDesigns.RecordTraffic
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

def tagWeight (l r : ℝ) : Tag n t k M → ℝ :=
  Sum.elim (fun f => exp (-(l*wt f))) fun _ => r

def bill (l r : ℝ) (X : Finset (Tag n t k M)) :=
  ∏ i ∈ X, tagWeight l r i

omit [NeZero M] in
theorem tag_pos (l : ℝ) (rp : 0 ≤ r) (i : Tag n t k M) :
    0 ≤ tagWeight l r i := by
  cases i
  · exact (exp_pos _).le
  exact rp

omit [NeZero M] in
theorem bill_pos (l : ℝ) (rp : 0 ≤ r) (X : Finset (Tag n t k M)) :
    0 ≤ bill l r X := prod_nonneg fun i _ => tag_pos l rp i

theorem bill_eq (l r : ℝ) (m : X ∈ records M tiles A K) :
    bill l r X = exp (-(l*wt (total X.toLeft))) * r^X.toRight.card := by
  rw [bill,prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [tagWeight,Sum.elim_inl,Sum.elim_inr,prod_const,← exp_sum,sum_neg_distrib,
    ← mul_sum,weight_total (mem_filter.mp m).2.2.1,Nat.cast_sum]

def Light (M k : ℕ) [NeZero M] (tiles : Finset (Family n t)) (l δ : ℝ) :=
  ∀ e, ∑ f ∈ atoms M k tiles with e ∈ supp f, exp (-(l*wt f)) ≤ δ

theorem site_budget (a : Light M k tiles l δ) (K : Family n k) (rp : 0 ≤ r)
    (e : Face n t) :
    ∑ j ∈ bank M tiles K with e ∈ site j, tagWeight l (2*r) j ≤
      δ + 2*r*delta t K := by
  have eq : (K.filter fun T => e ∈ covered t {T}) = Draw.star K e := by
    ext T
    simp [Draw.star,Thin.cover_mem]
  have one : ∑ T ∈ K with e ∈ covered t {T}, 2*r ≤ 2*r*delta t K := by
    rw [eq,sum_const,nsmul_eq_mul,mul_comm (2*r)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree_le_delta K e)) (by positivity)
  rw [sum_filter,bank,sum_disjSum]
  simpa only [sum_filter,tagWeight,site,Sum.elim_inl,Sum.elim_inr]
    using! add_le_add (a e) one

theorem near_budget (a : Light M k tiles l δ) (K : Family n k) (rp : 0 ≤ r)
    (i : Tag n t k M) :
    ∑ j ∈ Network.near (bank M tiles K) site i, tagWeight l (2*r) j ≤
      (δ + 2*r*delta t K) * (site i).card := by
  have eq : Network.near (bank M tiles K) site i =
      (bank M tiles K).filter fun j => ¬Disjoint (site i) (site j) := by
    ext j
    simp [Network.near,disjoint_comm]
  rw [eq]
  exact coordinate _ _ _ (fun j _ => tag_pos l (by positivity) j) (site_budget a K rp)

theorem rooted_record (lp : 0 ≤ l) (a : Light M k tiles l δ) (rp : 0 ≤ r)
    (price : δ + 2*r*delta t K ≤ l) (limit : exp (l*b k t) ≤ 2)
    (A : Family n t) (i : Tag n t k M) :
    ∑ X ∈ records M tiles A K with i ∈ X, bill (2*l) r X ≤ tagWeight l (2*r) i := by
  by_cases m : i ∈ bank M tiles K
  · have step (j : Tag n t k M) (_ : j ∈ bank M tiles K) :
        tagWeight (2*l) r j *
          exp (∑ z ∈ Network.near (bank M tiles K) site j, tagWeight l (2*r) z) ≤
            tagWeight l (2*r) j := by
      apply (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr ((near_budget a K rp j).trans
          (mul_le_mul_of_nonneg_right price (Nat.cast_nonneg _))))
        (tag_pos _ rp j)).trans
      cases j with
      | inl f =>
        change exp (-(2*l*wt f)) * exp (l*wt f) ≤ exp (-(l*wt f))
        rw [← exp_add,exp_le_exp]
        linarith
      | inr T =>
        change r * exp (l*(covered t {T}).card) ≤ 2*r
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (single_size t T)) lp)).trans limit) rp
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      (fun _ _ _ => bill_pos _ rp _)).trans
        (Network.tree_bound (tag_pos _ rp) step _ _ m)
  have z : (records M tiles A K).filter (fun X => i ∈ X) = ∅ :=
    eq_empty_of_forall_notMem fun X h => m (record_sub (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [z,sum_empty]
  exact tag_pos l (by positivity) i

end
end Designs.Fourier
