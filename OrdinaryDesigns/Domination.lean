module

public import OrdinaryDesigns.Allocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι]

/-- Select an admissible label on the successful inputs. At each such input the
weights sum to one. On failure they sum to zero. After averaging over inputs,
the mass assigned to each label is at most twice its original probability. -/
def Controlled (E : α → ι → Prop) (w : ι → ℝ) (R : ℕ) : Prop :=
  ∃ bad : Finset α, R * bad.card ≤ Fintype.card α ∧
    ∃ u : α → ι → ℝ, Feasible E (fun i => 2 * (Fintype.card α : ℝ) * w i) u ∧
      ∀ x, (∑ i, u x i) = if x ∈ bad then 0 else 1

theorem controlled_of_half (E : α → ι → Prop) (w : ι → ℝ) (R : ℕ)
    (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (sample : ∀ S : Finset ι, 1 ≤ 2 * (∑ i ∈ S, w i) →
      R * (univ.filter fun x => ¬∃ i ∈ S, E x i).card ≤ Fintype.card α) :
    Controlled E w R := by
  let N : ℝ := Fintype.card α
  let b := fun i => 2*N*w i
  have bpos (i : ι) : 0 ≤ b i := mul_nonneg (by unfold N; positivity) (nonneg i)
  obtain ⟨u,ok,full⟩ := allocate_on E b bpos univ
  let S := univ.filter fun i => (∑ x, u x i) ≠ b i
  let bad := univ.filter fun x => ¬∃ i ∈ S, E x i
  have count : R * bad.card ≤ Fintype.card α := by
    by_cases h : Fintype.card α = 0
    · have h' := (card_le_univ bad).trans_eq h
      rw [Nat.eq_zero_of_le_zero h',mul_zero]
      exact Nat.zero_le _
    have pos : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have sat : (∑ i ∈ Sᶜ, b i) ≤ N := by
      calc
        _ = ∑ i ∈ Sᶜ, ∑ x, u x i := sum_congr rfl fun i hi =>
          (Classical.byContradiction fun ne => (mem_compl.mp hi)
            (mem_filter.mpr ⟨mem_univ _,ne⟩) : (∑ x, u x i) = b i).symm
        _ ≤ ∑ i, ∑ x, u x i := sum_le_univ_sum_of_nonneg fun i =>
          sum_nonneg fun x _ => ok.pos x i
        _ = ∑ x, ∑ i, u x i := sum_comm
        _ ≤ ∑ _x : α, (1 : ℝ) := sum_le_sum fun x _ => ok.row x
        _ = N := by simp [N]
    simp only [b,← mul_sum] at sat
    have small : 2 * (∑ i ∈ Sᶜ, w i) ≤ 1 := by
      apply (mul_le_mul_iff_right₀ pos).mp
      rw [mul_one,← mul_assoc,mul_comm N]
      exact sat
    apply sample S
    have add := (sum_add_sum_compl S w).trans total
    linarith
  let v := fun x i => if x ∈ bad then (0 : ℝ) else u x i
  have le (x : α) (i : ι) : v x i ≤ u x i := by
    unfold v; split; exact ok.pos _ _; exact le_rfl
  refine ⟨bad,count,v,⟨?_,?_,?_,?_⟩,?_⟩
  · intro x i; unfold v; split; exact le_rfl; exact ok.pos _ _
  · exact fun x i p => ok.legal _ _ (p.trans_le (le x i))
  · exact fun x => (sum_le_sum fun i _ => le x i).trans (ok.row x)
  · exact fun i => (sum_le_sum fun x _ => le x i).trans (ok.col i)
  intro x
  by_cases hx : x ∈ bad
  · simp [v,hx]
  have h : ∃ i ∈ S, E x i := Classical.byContradiction fun ne =>
    hx (mem_filter.mpr ⟨mem_univ _,ne⟩)
  obtain ⟨i,hi,e⟩ := h
  simp only [v,ite_eq_right hx]
  exact (full (x,i) (mem_univ _) e).resolve_right (mem_filter.mp hi).2

end
end Designs.Sampling
