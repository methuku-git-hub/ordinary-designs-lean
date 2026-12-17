module

public import OrdinaryDesigns.AvoidEvents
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

/-- Dependence on a set of proposal coordinates. -/
def Uses (f : Finset α → Prop) (V : Finset α) :=
  ∀ a ∉ V, ∀ D, f (insert a D) ↔ f D

variable {R : ι → Finset α} {u₀ : ℝ}

/-- Instead of bounding the maximum event degree, count the charge paid
by a single coordinate. -/
structure Budget (I : Finset ι) (P : ι → Finset α → Prop) (R : ι → Finset α)
    (β u₀ : ℝ) : Prop where
  nonneg : 0 ≤ β
  support : ∀ i ∈ I, Uses (P i) (R i)
  cost : ∀ a, β*((I.filter fun i => a ∈ R i).card:ℝ) ≤ u₀

def near (I : Finset ι) (R : ι → Finset α) (V : Finset α) :=
  V.biUnion fun a => I.filter fun i => a ∈ R i

theorem Budget.price (h : Budget I P R β u₀) (V : Finset α) :
    β*((near I R V).card:ℝ) ≤ u₀*V.card := by
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_biUnion_le
    (s := V) (t := fun a => I.filter fun i => a ∈ R i))) h.nonneg).trans
  rw [Nat.cast_sum,mul_sum]
  apply (sum_le_sum fun a _ => h.cost a).trans_eq
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem Budget.independent (h : Budget I P R β u₀) (A : Finset α) (p : ℝ)
    (sub : S ⊆ I) {f : Finset α → Prop} {V : Finset α} (u : Uses f V) :
    pr A p (fun D => f D ∧ avoid P (S \ near I R V) D) =
      pr A p f * pr A p (avoid P (S \ near I R V)) := by
  apply pr_independent
  intro a _
  by_cases ha : a ∈ V
  · right
    have free (i) (hi : i ∈ S \ near I R V) : ∀ D, P i (insert a D) ↔ P i D := by
      obtain ⟨hs,no⟩ := mem_sdiff.mp hi
      exact h.support i (sub hs) a (fun yes =>
        no (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨sub hs,yes⟩⟩))
    intro D
    exact ⟨fun g i hi b => g i hi ((free i hi D).mpr b),
      fun g i hi b => g i hi ((free i hi D).mp b)⟩
  exact Or.inl (u _ ha)

theorem Budget.test (h : Budget I P R β u₀) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (sub : S ⊆ I) (step : ∀ U, U ⊂ S → ∀ i ∈ S, i ∉ U → Step A p β P U i)
    {f : Finset α → Prop} {V : Finset α} (u : Uses f V) :
    pr A p (fun D => f D ∧ avoid P S D) ≤
      pr A p f * exp (u₀*V.card) * pr A p (avoid P S) := by
  let T := S \ near I R V
  have cost : β*((S \ T).card:ℝ) ≤ u₀*V.card := by
    have inc : S \ T ⊆ near I R V := by
      intro i hi
      obtain ⟨hs,no⟩ := mem_sdiff.mp hi
      exact Classical.byContradiction fun bad => no (mem_sdiff.mpr ⟨hs,bad⟩)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inc)) h.nonneg).trans
      (h.price V)
  have le := add_events (show T ⊆ S from sdiff_subset) step
  apply (pr_mono hp hp' (g := fun D => f D ∧ avoid P T D)
    (fun _ _ hf => ⟨hf.1,fun i hi => hf.2 i (mem_sdiff.mp hi).1⟩)).trans
  rw [h.independent A p sub u,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pr_nonneg hp hp' _ _)
  exact le.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr cost) (pr_nonneg hp hp' _ _))

end
end Designs.Local
