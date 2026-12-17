module

public import OrdinaryDesigns.MatchingLaw
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section

variable {n r d : ℕ} {W : Family n 1}

variable {Y D J : ℕ} {F : Family n (d+1)}

variable {κ M : ℕ} {g : Face n 1 → ℕ} {X : Family n (d+1)}

/-- Partial matchings with a lower bound on the number of uncovered points
and the small-set estimate of §8. No upper size estimate is needed here. -/
def MatchingData (Y D : ℕ) (g : Face n 1 → ℕ) (F X : Family n (d+1)) : Prop :=
  ∃ ι : Type, ∃ _ : Fintype ι, ∃ U : ι → Family n 1, ∃ π : ι → ℝ,
    (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ SmallSurvival Y D U π ∧
      ∀ i, n ≤ 4*Y*(U i).card ∧ Residual.Partial g (Residual.loadOf (U i)) F X

theorem prepare (pn : 0 < n) (hd : 0 < D) (large : 4*J*factor d ≤ Y)
    (ban : density d Y * delta 1 F ≤ B n (d+1) 1) (one : ∀ e, g e ≤ 1)
    (div : Divisible (d+1) g) (data : MatchingData Y D g F X) :
    Residual.Prepared J (4*(factor d*Y^d)) (2+D*(d+1)) g F X := by
  obtain ⟨ι,inst,U,π,pos,total,surv,stage⟩ := data
  have supply (i) := matching_supply pn ((stage i).2.divisible div) (stage i).1 ban
  let S i := (supply i).choose
  have ok : ∀ i, ∀ Q ∈ S i, Perfect (U i) F Q := fun i => (supply i).choose_spec.2.1
  have law := mixture_law hd large pos total surv
    (fun i => (supply i).choose_spec.1) ok (fun i => (supply i).choose_spec.2.2)
  refine ⟨Mixture.Label S,inferInstance,Mixture.choice S,Mixture.mass S π,law,?_⟩
  intro z _
  have done := ok z.1 _ z.2.property
  exact (stage z.1).2.combine (by omega) one ⟨z.2.val,done.1,Subset.refl _,done.2.2⟩

/-- The precise conditional leftover law needed from the strength-one nibble.
The reciprocal survival constant may be chosen arbitrarily large. -/
def MatchingNibble (d κ M : ℕ) : Prop :=
  ∀ Y₀ : ℕ, ∃ Y D C : ℕ, Y₀ ≤ Y ∧ 1 ≤ D ∧ 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ U : Family n 1, C * delta 0 U ≤ n →
    ∀ g : Face n 1 → ℕ, (∀ e, g e ≤ 1) → (∀ e, e ∉ U → g e = 1) →
    ∀ F : Family n (d+1), C * delta 1 F ≤ B n (d+1) 1 →
      Residual.Reliable 1 κ M (MatchingData Y D g F)

theorem matching_preparation (h : MatchingNibble d κ M) (J : ℕ) :
    Residual.Preparation (d+1) 1 κ M J := by
  obtain ⟨Y,D,C,big,hd,hc,n₀,go⟩ := h (4*J*factor d+1)
  have hy : 0 < Y := by omega
  have pos : 1 ≤ 4*(factor d*Y^d) := by unfold factor; exact Nat.succ_le_of_lt (by positivity)
  refine ⟨C+density d Y,4*(factor d*Y^d),2+D*(d+1),by omega,pos,by omega,n₀+1,?_⟩
  intro n hn U hu g le off div F hf
  have data := go n (by omega) U ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hu)
    g le off F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
  have ban := (Nat.mul_le_mul_right _ (Nat.le_add_left (density d Y) C)).trans hf
  exact data.mono fun _ step => prepare (by omega) hd (by omega) ban le div step

theorem base_case (hm : 1 ≤ M) (h : MatchingNibble d (3*κ) (M*2)) :
    Residual.Solves (d+1) 1 1 κ M :=
  Residual.solves_of_preparation (by omega) le_rfl hm (matching_preparation h _)

end
end Designs.Transversal
