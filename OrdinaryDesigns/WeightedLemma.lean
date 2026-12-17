module

public import OrdinaryDesigns.WeightedAvoid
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

def Affordable (A : Finset α) (p : ℝ) (I : Finset ι)
    (P : ι → Finset α → Prop) (R B : ι → Finset α) (b : ι → ℝ) (u v : ℝ) :=
  ∀ i ∈ I, b i ≤ 1 ∧
    2 * pr A p (P i) * exp (v*(R i).card + u*(B i).card) ≤ b i

theorem Costs.step (d : Costs I P R B b u v) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (price : Affordable A p I P R B b u v) (s : S ⊆ I)
    (i : ι) (m : i ∈ I) (_out : i ∉ S) : Step A p (b i) P S i := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    apply step_of_test
    apply (d.test hp hp' s _ (d.uses _ m)).trans
    · apply mul_le_mul_of_nonneg_right _ (pr_nonneg hp hp' _ _)
      apply le_trans _ (price_lower (d.pos _ m) (price i m).1)
      linarith only [(price i m).2]
    exact fun U h j hj nj => ih U h ((Finset.ssubset_iff_subset_ne.mp h).1.trans s)
      _ (s hj) nj

theorem Costs.positive (d : Costs I P R B b u v) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (price : Affordable A p I P R B b u v) : 0 < pr A p (avoid P I) := by
  have cmp := add (empty_subset I) (fun _ h i m out =>
    d.step hp hp' price (Finset.ssubset_iff_subset_ne.mp h).1 i m out)
  have a : avoid P ∅ = fun _ => True := funext fun _ => by simp [avoid]
  rw [a,pr_true] at cmp
  exact pos_of_mul_pos_right (zero_lt_one.trans_le cmp) (exp_pos _).le

/-- Asymmetric lopsided local lemma, with a separate charge for each
event and each direction of a coordinate. -/
theorem Costs.realise (d : Costs I P R B b u v) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (price : Affordable A p I P R B b u v) : ∃ D ⊆ A, avoid P I D := by
  by_contra! no
  have z : pr A p (avoid P I) = 0 := sum_eq_zero fun D h =>
    ite_eq_right (no D (mem_powerset.mp h))
  exact (d.positive hp hp' price).ne' z

theorem Costs.conditional (d : Costs I P R B b u v) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (price : Affordable A p I P R B b u v) {X Y : Finset α}
    (pol : Poles f X Y) :
    pr A p (fun D => f D ∧ avoid P I D) / pr A p (avoid P I) ≤
      pr A p f * exp (v*X.card + u*Y.card) := by
  rw [div_le_iff₀ (d.positive hp hp' price)]
  exact d.test hp hp' (Subset.refl _) (fun _ h i m out =>
    d.step hp hp' price (Finset.ssubset_iff_subset_ne.mp h).1 i m out) pol

end
end Designs.Lopsided
