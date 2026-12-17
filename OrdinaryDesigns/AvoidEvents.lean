module

public import OrdinaryDesigns.ProductLaw
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Local
open Finset Real
open scoped Classical
noncomputable section

variable {α ι : Type} {A : Finset α} {I S T : Finset ι}
    {P : ι → Finset α → Prop} {p β : ℝ}

def avoid (P : ι → Finset α → Prop) (S : Finset ι) (D : Finset α) :=
  ∀ i ∈ S, ¬ P i D

def Step (A : Finset α) (p β : ℝ) (P : ι → Finset α → Prop)
    (S : Finset ι) (i : ι) :=
  pr A p (avoid P S) ≤ exp β * pr A p (avoid P (insert i S))

theorem step_of_test (i : ι)
    (small : pr A p (fun D => P i D ∧ avoid P S D) ≤
      (1 - exp (-β))*pr A p (avoid P S)) :
    Step A p β P S i := by
  have eq := pr_split A p (avoid P S) (P i)
  have a : (fun D => avoid P S D ∧ P i D) = (fun D => P i D ∧ avoid P S D) :=
    funext fun _ => propext and_comm
  have b : (fun D => avoid P S D ∧ ¬ P i D) = avoid P (insert i S) :=
    funext fun _ => by simp [avoid,and_comm]
  rw [a,b] at eq
  unfold Step
  apply (mul_le_mul_iff_right₀ (exp_pos (-β))).mp
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  linarith only [eq,small]

theorem add_events (sub : S ⊆ T)
    (step : ∀ U, U ⊂ T → ∀ i ∈ T, i ∉ U → Step A p β P U i) :
    pr A p (avoid P S) ≤ exp (β*((T \ S).card:ℝ))*pr A p (avoid P T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases eq : S = T
    · subst T; simp
    obtain ⟨i,hi,out⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    have lt := erase_ssubset hi
    have inc := subset_erase.mpr ⟨sub,out⟩
    have pay := ih _ lt inc fun U u j hj nj =>
      step U (ssubset_trans u lt) j (mem_of_mem_erase hj) nj
    have one := step _ lt i hi (notMem_erase _ _)
    unfold Step at one
    rw [insert_erase hi] at one
    apply pay.trans
    apply (mul_le_mul_of_nonneg_left one (exp_pos _).le).trans_eq
    have sz : (T \ S).card = (T.erase i \ S).card + 1 := by
      rw [card_sdiff_of_subset sub,card_sdiff_of_subset inc,card_erase_of_mem hi]
      have := card_le_card inc
      rw [card_erase_of_mem hi] at this
      have := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
      omega
    rw [← mul_assoc,← exp_add,sz,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

end
end Designs.Local
