module

public import OrdinaryDesigns.LocalLemma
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

variable {f : Finset α → Prop}

/-- Restrict the Bernoulli law to a positive event. -/
theorem restrict (hp : 0 ≤ p) (hp' : p ≤ 1) (pos : 0 < pr A p f) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Finset α) (w : ι → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, U i ⊆ A ∧ f (U i)) ∧
      ∀ g : Finset α → Prop, ∑ i with g (U i), w i =
        pr A p (fun D => g D ∧ f D) / pr A p f := by
  let S := A.powerset.filter f
  let w (i : S) := atom p A.card i.val.card / pr A p f
  have valid (i : S) : i.val ⊆ A ∧ f i.val :=
    ⟨mem_powerset.mp (mem_filter.mp i.property).1,(mem_filter.mp i.property).2⟩
  have eq (g : Finset α → Prop) :
      (∑ i : S with g i.val, w i) = pr A p (fun D => g D ∧ f D) / pr A p f := by
    let h (D : Finset α) := if g D then atom p A.card D.card / pr A p f else 0
    rw [sum_filter]
    change (∑ i : S, h i.val) = _
    rw [show (∑ i : S, h i.val) = ∑ D ∈ S, h D from sum_attach _ _]
    unfold S
    conv_rhs => lhs; unfold pr
    rw [sum_filter,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro D _
    by_cases y : f D <;> by_cases x : g D <;> simp [h,x,y,div_eq_mul_inv]
  refine ⟨S,inferInstance,Subtype.val,w,fun i => div_nonneg
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)) pos.le,?_,valid,eq⟩
  simpa [div_self pos.ne'] using eq (fun _ => True)

end
end Designs.Local
