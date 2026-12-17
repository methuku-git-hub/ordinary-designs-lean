module

public import OrdinaryDesigns.ApproximateTransfer
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t q H M r D w l κ m : ℕ} {p : Fin l → Family n k}

variable {ι : Type} [Fintype ι] {π : ι → ℝ}

/-- For each fixed history the first sample has a small failure rate.
For almost every first sample, at least half the histories succeed. -/
theorem half_mass {α : Type} [Fintype α] (a : ℕ)
    (pos : ∀ i, 0 ≤ π i) (total : ∑ i, π i = 1)
    (P : ι → α → Prop)
    (rate : ∀ i, 0 < π i → 2*a * (univ.filter fun x => ¬ P i x).card ≤ Fintype.card α) :
    a * (univ.filter fun x => ¬ 1 ≤ 2 * ∑ i with P i x, π i).card ≤ Fintype.card α := by
  let bad := univ.filter fun x => ¬ 1 ≤ 2 * ∑ i with P i x, π i
  let r (x : α) := ∑ i with ¬ P i x, π i
  have low (x) (hx : x ∈ bad) : (1 : ℝ) ≤ 2*r x := by
    have h := (mem_filter.mp hx).2
    have eq := (sum_filter_add_sum_filter_not (s := univ) (fun i => P i x) π).trans total
    unfold r
    linarith
  have l := (sum_le_sum low).trans (sum_le_univ_sum_of_nonneg fun x =>
    mul_nonneg (by norm_num) (sum_nonneg fun i _ => pos i))
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at l
  have hi (i) (_ : i ∈ univ) :
      (2 * (a : ℝ)) * (∑ x, if ¬ P i x then π i else 0) ≤ (Fintype.card α : ℝ) * π i := by
    rcases (pos i).eq_or_lt with z | h
    · simp [← z]
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ h.le
    exact_mod_cast rate i h
  have u := sum_le_sum hi
  rw [← mul_sum,← mul_sum,total,mul_one,sum_comm] at u
  have e : (∑ x, r x) = ∑ x, ∑ i, if ¬ P i x then π i else 0 := by
    simp only [r,sum_filter]
  rw [← e] at u
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg a)).trans
  rwa [← mul_assoc,mul_comm _ (2 : ℝ)]

theorem reliable_half (hn : 2 ≤ n) (pos : ∀ i, 0 ≤ π i) (total : ∑ i, π i = 1)
    {P : ι → Family n k → Prop}
    (rate : ∀ i, 0 < π i → Residual.Reliable t κ (M+1) (P i)) :
    Residual.Reliable t κ M (fun X => 1 ≤ 2 * ∑ i with P i X, π i) := by
  intro m size
  have b := half_mass (n^M) pos total (fun i (x : Lists n k t m) => P i (seen x))
    (fun i h => (Nat.mul_le_mul_right _ (show 2*n^M ≤ n^(M+1) by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ hn)).trans (rate i h m size))
  exact b

end
end Designs.Sampling
