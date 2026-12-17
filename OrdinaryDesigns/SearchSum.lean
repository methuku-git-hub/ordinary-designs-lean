module

public import OrdinaryDesigns.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Draw.Fixing
open Finset
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    {d : ℕ} {D : Fixing α d} {A : α → Prop} {V : α → Finset β}
    {P : β → (Fin d → α) → Prop} {r : ℝ} {b : ℕ}

omit [Nonempty α] in
theorem supported_sum (D : Fixing α d) {V : Finset β} {Q : β → (Fin d → α) → Prop}
    (onlyV : ∀ i x, Q i (D.read x) → i ∈ V)
    (small : ∀ i ∈ V, D.prob (Q i) ≤ r) :
    ∑ i, D.prob (Q i) ≤ V.card * r := by
  rw [← sum_subset (subset_univ V)]
  · exact (sum_le_sum small).trans_eq (by rw [sum_const,nsmul_eq_mul])
  intro i _ hi
  exact expect_eq_zero fun x _ => bit_no fun p => hi (onlyV i x p)

/-- With the jth coordinate fresh, first average over its value. For
each possible letter at most b choices of an endpoint have positive cost. -/
theorem fresh_sum {j : Fin d} (new : j ∉ D.used) (hr : 0 ≤ r)
    (size : ∀ u, (V u).card ≤ b)
    (cost : ∀ i, ∀ D' : Fixing α d, D'.used.card ≤ D.used.card+1 → D'.prob (P i) ≤ r) :
    ∑ i, D.prob (fun x => A (x j) ∧ i ∈ V (x j) ∧ P i x) ≤ chance A * (b*r) := by
  simp only [D.split new]
  rw [← expect_sum_comm,chance,expect_mul]
  apply expect_le_expect
  intro u _
  have atj (x : Fin d → α) : (D.add j u).read x j = u := by simp [read_add]
  by_cases hit : A u
  · rw [bit_yes hit,one_mul]
    refine (supported_sum _ (V := V u) ?_ ?_).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (size u)) hr)
    · intro i x hx
      simpa only [atj] using hx.2.1
    exact fun i _ => ((D.add j u).prob_mono fun _ hx => hx.2.2).trans
      (cost i _ (card_insert_le _ _))
  simp only [prob,chance,atj,hit,false_and,bit_no not_false,expect_const_zero,
    sum_const_zero,zero_mul]
  exact le_rfl

/-- Count endpoints with multiplicity. This form retains the saving from
having many different witnesses for one bad event. -/
theorem search_sum (D : Fixing α d) (hr : 0 ≤ r)
    (A : α → Prop) (V : α → Finset β) (P : β → (Fin d → α) → Prop)
    (size : ∀ u, (V u).card ≤ b)
    (cost : ∀ i, ∀ D' : Fixing α d, D'.used.card ≤ D.used.card+1 → D'.prob (P i) ≤ r) :
    ∑ i, D.prob (fun x => ∃ j, A (x j) ∧ i ∈ V (x j) ∧ P i x) ≤
      (D.used.card + (d : ℝ) * chance A) * (b*r) := by
  let R := fun (i : β) (j : Fin d) (x : Fin d → α) => A (x j) ∧ i ∈ V (x j) ∧ P i x
  have one (j : Fin d) (_ : j ∈ univ) :
      ∑ i, D.prob (R i j) ≤
        (if j ∈ D.used then (b:ℝ)*r else 0) + chance A * (b*r) := by
    by_cases hj : j ∈ D.used
    · rw [ite_eq_left hj]
      apply le_add_of_le_of_nonneg _ (mul_nonneg (chance_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hr))
      refine (supported_sum _ (V := V (D.word j)) ?_ ?_).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size _)) hr)
      · intro i x hx
        simpa only [D.fixed hj] using hx.2.1
      exact fun i _ => (D.prob_mono fun _ hx => hx.2.2).trans (cost i _ (Nat.le_succ _))
    rw [ite_eq_right hj,zero_add]
    exact fresh_sum hj hr size cost
  have each (i : β) (_ : i ∈ univ) :
      D.prob (fun x => ∃ j, A (x j) ∧ i ∈ V (x j) ∧ P i x) ≤
      ∑ j, D.prob (R i j) := D.union (P := R i) (by
        rintro _ ⟨j,hj⟩; exact ⟨j,mem_univ _,hj⟩)
  apply (sum_le_sum each).trans
  rw [sum_comm]
  apply (sum_le_sum one).trans
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end Designs.Draw.Fixing
