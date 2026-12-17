module

public import OrdinaryDesigns.Thinning
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}


def avg (w : Face n k → ℝ) (f : Lists n k t m → Bits n t m → ℝ) :=
  ∑ x, ∑ z, mass w x z * f x z

def single (w : Face n k → ℝ) (e : Face n t) (f : Candidate k e → Bool → ℝ) :=
  ∑ T, ∑ v, atom t w T.val v * f T v

theorem single_one (ht : t ≤ k) (hn : k ≤ n) (w : Face n k → ℝ) (e : Face n t) :
    single w e (fun _ _ => 1) = 1 := by
  have p : 0 < B n k t := Nat.choose_pos (by unfold d; omega)
  have eq := (Fintype.card_congr (Sampling.alphabet ht e)).trans (Fintype.card_fin _)
  simp only [single,mul_one,atom_total,sum_const,card_univ,nsmul_eq_mul,eq]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr p).ne'

theorem single_nonneg (law : Balanced G F w) (e : Face n t)
    (f : Candidate k e → Bool → ℝ) (pos : ∀ a b, 0 ≤ f a b) :
    0 ≤ single w e f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (positive law _ _) (pos _ _)

/-- Simultaneous factorization for arbitrary real tests, one per position. -/
theorem factorization (w : Face n k → ℝ)
    (f : (e : Face n t) → Fin m → Candidate k e → Bool → ℝ) :
    avg w (fun x z => ∏ e, ∏ j, f e j (x e j) (z e j)) =
      ∏ e, ∏ j, single w e (f e j) := by
  let g := fun (e : Face n t) (j : Fin m) (a : Candidate k e) (b : Bool) =>
    atom t w a.val b * f e j a b
  have row (x : Lists n k t m) (e : Face n t) :
      (∑ z : Fin m → Bool, ∏ j, g e j (x e j) (z j)) =
        ∏ j, ∑ b, g e j (x e j) b :=
    (Fintype.prod_sum _).symm
  have split (x : Lists n k t m) :
      (∑ z, mass w x z * (∏ e, ∏ j, f e j (x e j) (z e j))) =
        ∏ e, ∏ j, ∑ b, g e j (x e j) b := by
    simp only [mass,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun e (a : Fin m → Bool) => ∏ j, g e j (x e j) (a j))]
    simp only [row]
  unfold avg
  rw [sum_congr rfl (fun x _ => split x)]
  rw [← Fintype.prod_sum (fun e (a : Fin m → Candidate k e) => ∏ j, ∑ b, g e j (a j) b)]
  exact prod_congr rfl fun e _ =>
    (Fintype.prod_sum (fun j (a : Candidate k e) => ∑ b, g e j a b)).symm

theorem normalized (ht : t ≤ k) (hn : k ≤ n) (w : Face n k → ℝ) :
    avg w (fun (_ : Lists n k t m) _ => 1) = 1 := by
  have eq := factorization w (fun (_ : Face n t) (_ : Fin m) _ _ => (1:ℝ))
  simpa only [single_one ht hn,prod_const_one] using eq

/-- An averaged error bound with auxiliary acceptance randomness implies
the required count of uniform lists lacking any successful outcome. -/
theorem forget (ht : t ≤ k) (hn : k ≤ n) (law : Balanced G F w)
    (goal : Family n k → Prop) (R : ℕ)
    (bad : Lists n k t m → Bits n t m → Prop)
    (done : ∀ x z, 0 < mass w x z → ¬bad x z → goal (seen x))
    (err : (R : ℝ) * avg w (fun x z => if bad x z then 1 else 0) ≤ 1) :
    R * (univ.filter fun x : Lists n k t m => ¬goal (seen x)).card ≤
      Fintype.card (Lists n k t m) := by
  let S := univ.filter fun x : Lists n k t m => ¬goal (seen x)
  let L := Fintype.card (Lists n k t m)
  have le : (S.card : ℝ) * (L : ℝ)⁻¹ ≤ avg w (fun x z => if bad x z then 1 else 0) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (b := ∑ x ∈ S, ∑ z, mass w x z)
    · exact le_of_eq (sum_congr rfl fun x _ => (marginal ht w x).symm)
    have point (x) (hx : x ∈ S) :
        (∑ z, mass w x z) ≤ ∑ z, mass w x z * if bad x z then 1 else 0 := by
      apply sum_le_sum
      intro z _
      split
      · rw [mul_one]
      rename_i no
      rw [mul_zero]
      exact le_of_not_gt fun p => (mem_filter.mp hx).2 (done x z p no)
    exact (sum_le_sum point).trans (sum_le_univ_sum_of_nonneg fun x =>
      sum_nonneg fun z _ => mul_nonneg (mass_nonneg law _ _) (by split <;> simp))
  have pos : 0 < L := by
    apply Fintype.card_pos_iff.mpr
    have p : 0 < B n k t := Nat.choose_pos (by unfold d; omega)
    exact ⟨fun e _ => (Sampling.alphabet ht e).symm ⟨0,p⟩⟩
  have h := (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg R)).trans err
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr pos),one_mul,← Nat.cast_mul] at h
  exact Nat.cast_le.mp h

end
end Designs.Thin
