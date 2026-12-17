module

public import OrdinaryDesigns.Conditioning
public import OrdinaryDesigns.Completion

@[expose] public section
namespace Designs
open Finset
noncomputable section

variable {n k t h J K κ u m q : ℕ} {a : Schedule h}

/-- Raw data before the replacement step of Lemma 7. A is the event of
passing the observable checks. The first component of Y is fresh randomness.
The second holds the reserved entries, with fresh draws at exceptional rows.
A record D determines the exceptional rows and the seeds, but need not be
available in full at the current prefix. -/
def ReservedExperiment (t J K κ u : ℕ) (a : Schedule h) (F : Family n k) : Prop :=
  ∃ m : ℕ, n ≤ 2 ^ (κ*m) ∧ ∃ q : ℕ, 0 < q ∧
  ∃ S : Sample q n k → Stage a → Family n k,
  ∃ E : Sample q n k → Family n t,
  ∃ Y : Sample q n k → Batch n k t m a × Batch n k t m a,
  ∃ A ⊆ (univ : Finset (Fin q)) ×ˢ orders F,
    2*u * (((univ : Finset (Fin q)) ×ˢ orders F) \ A).card ≤
      ((univ : Finset (Fin q)) ×ˢ orders F).card ∧
    (∃ γ : Type, ∃ D : Sample q n k → γ,
      (∀ z w, D z = D w → S z = S w ∧ E z = E w) ∧ ReservedLaw A D E Y) ∧
    (∀ z ∈ A, ∃ r, Prepared t J K a F (S z) (E z) z.2 r ∧
      (∀ i j e l, e ∉ E z → ((Y z).2 j e l).val ∉ F →
        ((Y z).2 j e l).val ∈ H z.2 (r i)) ∧
      ∀ i, let w := (z.1, z.2.take (r i))
           E w = E z ∧ Y w = Y z ∧ ∀ j ≤ i, S w j = S z j)

/-- The remaining marked-draw estimate, before the conditional sampling step. -/
def ReservePositions : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ κ : ℕ, 1 ≤ κ ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀,
      ∀ K u : ℕ, 1 ≤ K → 1 ≤ u → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t → ReservedExperiment t J K κ u a F

theorem experiment_of_reserved {F : Family n k} (raw : ReservedExperiment t J K κ u a F) :
    Experiment t J K κ u a F := by
  obtain ⟨m,hm,q,hq,S,E,Y,A,sub,bnd,⟨γ,D,obs,law⟩,check⟩ := raw
  let x := fun z => (replenish (E z) (Y z)).1
  have joint : UniformGiven A S x :=
    (uniform_replenish law (fun z w he => (obs z w he).2)).forget S
      (fun z w he => (obs z w he).1)
  refine ⟨m,hm,q,hq,S,x,A,sub,bnd,fun i => next_uniform joint i,?_⟩
  intro z hz
  obtain ⟨r,prep,present,read⟩ := check z hz
  refine ⟨E z,r,prep,fun i => replenish_usable F _ (Y z) _ (present i) i,?_⟩
  intro i j hj
  obtain ⟨he,hy,hs⟩ := read i
  refine ⟨hs j hj,?_⟩
  dsimp only [x]
  rw [he,hy]

theorem draws_of_reserved (reserve : ReservePositions) : MarkedDraws := by
  intro k t h hk ht hh
  obtain ⟨κ,hκ,j,chooseJ⟩ := reserve k t h hk ht hh
  refine ⟨κ,hκ,j,?_⟩
  intro J hj K u hK hu
  obtain ⟨n₀,large⟩ := chooseJ J hj K u hK hu
  exact ⟨n₀,fun n hn a ha F hf => experiment_of_reserved (large n hn a ha F hf)⟩

/-- The current proof of the reduction to three quantitative inputs. No
additional hypotheses are introduced into the shared Prescribing statement. -/
theorem prescribing_of_three_inputs (sampling : SamplePacking) (residual : SolveResidual)
    (reserve : ReservePositions) : Prescribing :=
  prescribing_of_sampling_residual_draws sampling residual (draws_of_reserved reserve)

end
end Designs
