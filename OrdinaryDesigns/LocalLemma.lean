module

public import OrdinaryDesigns.LocalCost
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

variable {R : ι → Finset α} {u₀ : ℝ}

/-- Conditional local lemma for a finite product of Bernoulli trials. -/
structure Admissible (A : Finset α) (p β u₀ : ℝ) (I : Finset ι)
    (P : ι → Finset α → Prop) (R : ι → Finset α) : Prop
    extends Budget I P R β u₀ where
  rate : 0 ≤ p
  prob : p ≤ 1
  small : ∀ i ∈ I, pr A p (P i) * exp (u₀*(R i).card) ≤ 1 - exp (-β)

theorem Admissible.step (h : Admissible A p β u₀ I P R)
    (sub : S ⊆ I) (i : ι) (hi : i ∈ I) (_out : i ∉ S) :
    Step A p β P S i := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    apply step_of_test
    apply (h.toBudget.test h.rate h.prob sub _ (h.support i hi)).trans
    · exact mul_le_mul_of_nonneg_right (h.small _ hi) (pr_nonneg h.rate h.prob _ _)
    exact fun U u j hj nj => ih U u ((Finset.ssubset_iff_subset_ne.mp u).1.trans sub)
      _ (sub hj) nj

theorem Admissible.positive (h : Admissible A p β u₀ I P R) :
    0 < pr A p (avoid P I) := by
  have cmp := add_events (empty_subset I)
    (fun _ u i hi out => h.step (Finset.ssubset_iff_subset_ne.mp u).1 i hi out)
  have a : avoid P ∅ = fun _ => True := funext fun _ => by simp [avoid]
  rw [a,pr_true] at cmp
  exact pos_of_mul_pos_right (zero_lt_one.trans_le cmp) (exp_pos _).le

theorem Admissible.conditional (h : Admissible A p β u₀ I P R)
    {f : Finset α → Prop} {V : Finset α} (u : Uses f V) :
    pr A p (fun D => f D ∧ avoid P I D) / pr A p (avoid P I) ≤
      pr A p f * exp (u₀*V.card) := by
  rw [div_le_iff₀ h.positive]
  exact h.toBudget.test h.rate h.prob (Subset.refl _)
    (fun _ s i hi out => h.step (Finset.ssubset_iff_subset_ne.mp s).1 i hi out) u

theorem price_lower (p : 0 ≤ β) (b : β ≤ 1) : β/2 ≤ 1-exp (-β) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp β) (exp_pos (-β)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  have cmp := mul_le_mul_of_nonneg_left (sub_nonneg.mpr b) p
  apply (mul_le_mul_iff_right₀ (show 0 < β+1 by positivity)).mp
  linarith only [h,cmp]

end
end Designs.Local
