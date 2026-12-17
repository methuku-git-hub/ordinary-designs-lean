module

public import OrdinaryDesigns.Prepared
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Mixture
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {n k : ℕ}

abbrev Label (S : ι → Finset (Family n k)) := Σ i, ↥(S i)
def choice (S : ι → Finset (Family n k)) (z : Label S) : Family n k := z.2.val
def mass (S : ι → Finset (Family n k)) (π : ι → ℝ) (z : Label S) := π z.1 / (S z.1).card

variable {S : ι → Finset (Family n k)} {π : ι → ℝ}

omit [Fintype ι] in
theorem nonneg (pos : ∀ i, 0 ≤ π i) (z : Label S) : 0 ≤ mass S π z :=
  div_nonneg (pos z.1) (Nat.cast_nonneg _)

theorem total (rich : ∀ i, (S i).Nonempty) (h : ∑ i, π i = 1) :
    ∑ z, mass S π z = 1 := by
  rw [Fintype.sum_sigma,← h]
  refine sum_congr rfl ?_
  intro i _
  have p : 0 < ((S i).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (rich i))
  simp only [mass,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀ _ p.ne']

theorem probability (S : ι → Finset (Family n k)) (π : ι → ℝ) (T : Family n k) :
    (∑ z with T ⊆ choice S z, mass S π z) =
      ∑ i, (((S i).filter fun Q => T ⊆ Q).card : ℝ) * (π i / (S i).card) := by
  rw [sum_filter,Fintype.sum_sigma]
  refine sum_congr rfl ?_
  intro i _
  let f (Q : Family n k) := if T ⊆ Q then π i / (S i).card else 0
  change (∑ Q : S i, f Q.val) = _
  rw [show (∑ Q : S i, f Q.val) = ∑ Q ∈ S i, f Q from sum_attach _ _]
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul]

/-- Each conditional uniform family pays a common coefficient. An event
forced by the test pays its original probability as an additional factor. -/
theorem test (pos : ∀ i, 0 ≤ π i) (T : Family n k) {a b : ℕ}
    (spread : ∀ i, a * ((S i).filter fun Q => T ⊆ Q).card ≤ b * (S i).card)
    (E : ι → Prop) [DecidablePred E] (force : ∀ i, ∀ Q ∈ S i, T ⊆ Q → E i) :
    (a : ℝ) * (∑ z with T ⊆ choice S z, mass S π z) ≤ b * (∑ i with E i, π i) := by
  rw [probability,sum_filter,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hit : E i
  · rw [ite_eq_left hit,← mul_assoc]
    have h : (a : ℝ) * ((S i).filter fun Q => T ⊆ Q).card ≤ (b : ℝ) * (S i).card := by
      exact_mod_cast spread i
    apply (mul_le_mul_of_nonneg_right h (div_nonneg (pos i) (Nat.cast_nonneg _))).trans
    rcases Nat.eq_zero_or_pos (S i).card with zero | gt
    · rw [zero,Nat.cast_zero,mul_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (pos i)
    rw [mul_assoc,mul_div_cancel₀ _ (Nat.cast_pos.mpr gt : (0 : ℝ) < (S i).card).ne']
  have z : (S i).filter (fun Q => T ⊆ Q) = ∅ :=
    eq_empty_of_forall_notMem fun Q h =>
      hit (force i Q (mem_filter.mp h).1 (mem_filter.mp h).2)
  simp [z,hit]

end
end Designs.Mixture
