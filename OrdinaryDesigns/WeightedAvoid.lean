module

public import OrdinaryDesigns.Opposed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Lopsided
open Finset Local Real
open scoped Classical
noncomputable section

variable {α ι : Type} [DecidableEq α] {A : Finset α} {I S T : Finset ι}
  {P : ι → Finset α → Prop} {p : ℝ} {f g : Finset α → Prop}

variable {R B : ι → Finset α} {b : ι → ℝ} {u v : ℝ}

omit [DecidableEq α] in
theorem add (sub : S ⊆ T)
    (step : ∀ U, U ⊂ T → ∀ i ∈ T, i ∉ U → Step A p (b i) P U i) :
    pr A p (avoid P S) ≤ exp (∑ i ∈ T \ S, b i) * pr A p (avoid P T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases eq : S = T
    · subst T; simp
    obtain ⟨i,hi,out⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    have lt := erase_ssubset hi
    have inc := subset_erase.mpr ⟨sub,out⟩
    have pay := ih _ lt inc fun U m j h n =>
      step U (ssubset_trans m lt) j (mem_of_mem_erase h) n
    have one := step _ lt i hi (notMem_erase _ _)
    rw [Step,insert_erase hi] at one
    apply pay.trans
    apply (mul_le_mul_of_nonneg_left one (exp_pos _).le).trans_eq
    have eq : T \ S = insert i (T.erase i \ S) := by
      ext x
      by_cases h : x = i
      · simp [h,hi,out]
      simp [h]
    rw [← mul_assoc,← exp_add,eq,sum_insert (by simp),add_comm]

theorem coordinate (I : Finset ι) (R : ι → Finset α) (X : Finset α)
    (pos : ∀ i ∈ I, 0 ≤ b i)
    (cost : ∀ x, ∑ i ∈ I with x ∈ R i, b i ≤ u) :
    ∑ i ∈ I with ¬ Disjoint X (R i), b i ≤ u*X.card := by
  calc
    _ ≤ ∑ i ∈ I, ∑ x ∈ X with x ∈ R i, b i := by
      rw [sum_filter]
      apply sum_le_sum
      intro i hi
      split
      next h =>
        obtain ⟨x,m,r⟩ := not_disjoint_iff.mp h
        exact single_le_sum (fun _ _ => pos i hi) (mem_filter.mpr ⟨m,r⟩)
      exact sum_nonneg fun _ _ => pos _ hi
    _ ≤ _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      have c := sum_le_sum (s := X) fun x _ => cost x
      simpa only [sum_filter,sum_const,nsmul_eq_mul,mul_comm u] using c

/-- Charges at positive and negative occurrences are accounted for separately. -/
structure Costs (I : Finset ι) (P : ι → Finset α → Prop) (R B : ι → Finset α)
    (b : ι → ℝ) (u v : ℝ) : Prop where
  pos : ∀ i ∈ I, 0 ≤ b i
  uses : ∀ i ∈ I, Poles (P i) (R i) (B i)
  yes : ∀ x, ∑ i ∈ I with x ∈ R i, b i ≤ u
  no : ∀ x, ∑ i ∈ I with x ∈ B i, b i ≤ v

theorem Costs.test (d : Costs I P R B b u v) (hp : 0 ≤ p) (hp' : p ≤ 1) (s : S ⊆ I)
    (step : ∀ U, U ⊂ S → ∀ i ∈ S, i ∉ U → Step A p (b i) P U i)
    {X Y : Finset α} (pol : Poles f X Y) :
    pr A p (fun D => f D ∧ avoid P S D) ≤
      pr A p f * exp (v*X.card + u*Y.card) * pr A p (avoid P S) := by
  let T := S.filter fun i => Disjoint X (B i) ∧ Disjoint Y (R i)
  let N := I.filter fun i => ¬Disjoint X (B i)
  let J := I.filter fun i => ¬Disjoint Y (R i)
  have inc : S \ T ⊆ N ∪ J := by
    intro i hi
    obtain ⟨m,no⟩ := mem_sdiff.mp hi
    by_cases h : Disjoint X (B i)
    · exact mem_union_right _ (mem_filter.mpr ⟨s m,fun a => no (mem_filter.mpr ⟨m,h,a⟩)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨s m,h⟩)
  have ub : N ∪ J ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
  have pay : ∑ i ∈ S \ T, b i ≤ v*X.card + u*Y.card := by
    apply (sum_le_sum_of_subset_of_nonneg inc (fun i m _ => d.pos i (ub m))).trans
    apply le_trans _ (add_le_add (coordinate I B X d.pos d.no) (coordinate I R Y d.pos d.yes))
    have z : 0 ≤ ∑ i ∈ N ∩ J, b i :=
      sum_nonneg fun i h => d.pos i (mem_filter.mp (mem_inter.mp h).1).1
    exact (le_add_of_nonneg_right z).trans_eq sum_union_inter
  have sub : T ⊆ S := filter_subset _ _
  have e := opposed_avoid (A := A) pol d.uses (sub.trans s) (fun _ h => (mem_filter.mp h).2)
  apply (pr_mono hp hp' (g := fun D => f D ∧ avoid P T D)
    (fun _ _ h => ⟨h.1,fun i m => h.2 _ (sub m)⟩)).trans
  apply (opposite hp hp' e).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((add sub step).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr pay) (pr_nonneg hp hp' _ _)))
    (pr_nonneg hp hp' _ _)

end
end Designs.Lopsided
