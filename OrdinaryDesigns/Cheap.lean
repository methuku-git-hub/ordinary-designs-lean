module

public import OrdinaryDesigns.Sources
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section

variable {n k t A r C : ℕ} {P V W : Family n t} {F Q : Family n k} {e : Face n t}

variable {ι : Type} [Fintype ι] {S : ι → Finset (Family n k)} {π : ι → ℝ}
  {U : ι → Family n t} {J : ℕ}

/-- The small coefficient from survival pays for every test in the final
extension step. There is no need to guess the source of a tested block. -/
theorem cheap (hc : 1 ≤ C) (hj : 1 ≤ J)
    (pos : ∀ i, 0 ≤ π i) (total : ∑ i, π i = 1) (surv : Survival (16*J*C) U π)
    (dj : ∀ i, Disjoint (U i) P) (ok : ∀ i, ∀ Q ∈ S i, Routed P (U i) F Q)
    (spread : ∀ i, Branch.Spread (fanout n k t C) (S i))
    (rich : ∀ i, (S i).Nonempty) :
    Sampling.TestLaw t J 1 2 (Mixture.choice S) (Mixture.mass S π) := by
  have lower : 4*(J*n^d k t) ≤ 16*J*C*fanout n k t C := by
    rw [← Nat.mul_assoc]
    apply (Nat.mul_le_mul_left _ (fanout_bounds k n t hc).1).trans_eq
    ring
  have nonneg (T : Family n k) :
      0 ≤ ∑ z with T ⊆ Mixture.choice S z, Mixture.mass S π z :=
    sum_nonneg fun z _ => Mixture.nonneg pos z
  refine ⟨Mixture.nonneg pos,Mixture.total rich total,?_,?_,?_⟩
  · exact fun z _ => (ok _ z.2.val z.2.property).pack
  · intro T ne
    rw [one_pow,Nat.cast_one]
    exact gain (nonneg T) (card_pos.mpr ne)
      ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hj)).trans lower)
      (joint pos surv dj ok spread T)
  intro T ne _
  exact gain (nonneg T) (card_pos.mpr ne) lower (joint pos surv dj ok spread T)

theorem prepare (hk : t < k) (hn : 2*k ≤ n) (hc : 1 ≤ C) (hj : 1 ≤ J)
    (big : 4*C ≤ n) (ha : capacity k C ≤ n)
    (pos : ∀ i, 0 ≤ π i) (total : ∑ i, π i = 1)
    (surv : Survival (16*J*C) U π)
    (dj : ∀ i, Disjoint (U i) P)
    (small : ∀ i, 2*(capacity k C)^t * delta (t-1) (U i) ≤ n)
    (rich : ∀ i, ∀ e ∈ U i, Many C P F e)
    {g : Face n t → ℕ} {X : Family n k}
    (finish : ∀ i, ∀ Q, Routed P (U i) F Q → Residual.Fill g F (X ∪ Q)) :
    Residual.Prepared J 1 2 g F X := by
  have choices (i) := extension_family hk hn hc big ha (small i) (rich i)
  let S i := (choices i).choose
  have ok : ∀ i, ∀ Q ∈ S i, Routed P (U i) F Q := fun i => (choices i).choose_spec.2.2
  exact ⟨Mixture.Label S,inferInstance,Mixture.choice S,Mixture.mass S π,
    cheap hc hj pos total surv dj ok (fun i => (choices i).choose_spec.2.1)
      (fun i => (choices i).choose_spec.1),
    fun z _ => finish _ _ (ok z.1 _ z.2.property)⟩

end
end Designs.Extension
