module

public import OrdinaryDesigns.ProductLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Coin
open Finset Real
open scoped Classical
noncomputable section

variable {α ι : Type} {A : Finset α} {I S T : Finset ι}
    {P : ι → Finset α → Prop} {p β : ℝ}

def mean (A : Finset α) (p : ℝ) (f : Finset α → ℝ) :=
  ∑ D ∈ A.powerset, atom p A.card D.card * f D

variable {f g : Finset α → ℝ}

theorem linear (A : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    mean A p (fun D => c*f D) = c * mean A p f := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem indicator (A : Finset α) (p : ℝ) (f : Finset α → Prop) [DecidablePred f] :
    mean A p (fun D => if f D then 1 else 0) = pr A p f := by
  unfold mean pr
  exact sum_congr rfl fun D _ => by by_cases h : f D <;> simp [h]

theorem constant (A : Finset α) (p c : ℝ) : mean A p (fun _ => c) = c := by
  have one : mean A p (fun _ => 1) = 1 := by simpa using indicator A p (fun _ => True)
  simpa [one] using linear A p c (fun _ => 1)

theorem mono (hp : 0 ≤ p) (hp' : p ≤ 1) (le : ∀ D ⊆ A, f D ≤ g D) :
    mean A p f ≤ mean A p g := by
  exact sum_le_sum fun D h => mul_le_mul_of_nonneg_left (le D (mem_powerset.mp h))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

theorem plus (A : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    mean A p (fun D => f D + g D) = mean A p f + mean A p g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem expectation_sum (A : Finset α) (p : ℝ) (S : Finset ι) (f : ι → Finset α → ℝ) :
    mean A p (fun D => ∑ i ∈ S, f i D) = ∑ i ∈ S, mean A p (f i) := by
  unfold mean
  simp only [mul_sum]
  rw [sum_comm]

theorem insert_mean {x : α} (hx : x ∉ A) (p : ℝ) (f : Finset α → ℝ) :
    mean (insert x A) p f = (1-p)*mean A p f + p*mean A p (fun D => f (insert x D)) := by
  simp only [mean,sum_powerset_insert hx,card_insert_of_notMem hx,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro D hD
    have le := card_le_card (mem_powerset.mp hD)
    rw [atom,atom,show A.card+1-D.card = A.card-D.card+1 by omega,pow_succ]
    ring
  apply sum_congr rfl
  intro D hD
  have out : x ∉ D := fun h => hx (mem_powerset.mp hD h)
  rw [card_insert_of_notMem out,atom,atom,Nat.add_sub_add_right,pow_succ]
  ring

end
end Designs.Coin
