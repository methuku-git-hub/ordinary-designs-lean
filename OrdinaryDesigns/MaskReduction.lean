module

public import OrdinaryDesigns.MaskRich
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

open Words Residual Trials Sampling
variable [Fintype ι] {mask : ι → γ → Family n t} {σ μ : ℝ} {M d₀ : ℕ}

open Pattern Poisson

/-- Density tolerances for deleting the prescribed rows are independent
of the number of prescriptions and of the number of trials. -/
def WeightedHosts (k t : ℕ) :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ (C η : ℝ) (E : ℕ) (ε : ℝ),
    0 < C ∧ 0 < η ∧ 1 ≤ E ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Family n t,
    Dense E G → ∀ F : Family n k, E * delta t F ≤ Designs.B n k t →
    ∀ V : Family n t, Uniform V (k+t) a ε →
      ∀ Z : Family n t, (delta (t-1) Z:ℝ) ≤ η*n →
        ∃ K w, Weights ((G ∩ V) \ Z) F K w C

theorem holes_inside {d : ℕ} (I : Finset (Fin d ↪ Fin n)) (U : Finset (Fin d))
    (z : ↥I → Vertex k t U) (sub : ∀ i ∈ I, copies t i ⊆ G) :
    holes (placedMask (fun i : ↥I => i.val) k t U) z ⊆ G ∩ sample t (points univ) I := by
  intro e m
  obtain ⟨i,_,p⟩ := mem_biUnion.mp m
  have b : e ∈ copies t i.val := by
    rw [copies_eq]
    exact map_subset_map.mpr (subset_univ _) p
  exact mem_inter.mpr ⟨sub i i.property b,
    mem_filter.mpr ⟨mem_univ _,i.val,i.property,(mem_filter.mp b).2⟩⟩

theorem colouring (ht : t < k) (tp : 1 ≤ t) (wgt : WeightedHosts k t) :
    Trials.Colouring k t := by
  intro d U _ _ r σ rp rs sp _
  obtain ⟨C,η,E,ε,cp,yp,e,ep,weights⟩ := wgt (tick r)
    ((half_pos rp).trans_le (tick_large rp.le rs)) (tick_le _)
  refine ⟨η,yp,?_⟩
  intro μ mp
  obtain ⟨q,M,a,qp,m,ap,sample⟩ := rich_sample ht tp cp sp mp
  refine ⟨E,q,M,a,k+t,e,qp,m,ap,ε,ep,?_⟩
  filter_upwards [weights,sample] with n supplyN rich
  intro G g F f V v I _ inside many sparse
  apply rich _ _ _ (by simpa using many)
  · exact fun z => (holes_inside I U z inside).trans inter_subset_left
  intro z
  exact supplyN G g F f V v _ ((Nat.cast_le.mpr (Trials.delta_mono
    ((holes_inside I U z inside).trans inter_subset_right))).trans sparse)

theorem prescribing (wgt : ∀ k t, t < k → 2 ≤ t → WeightedHosts k t) :
    Prescribing :=
  Testing.prescribing fun k t ht tp => colouring ht (by omega) (wgt _ _ ht tp)

end
end Designs.Masks
