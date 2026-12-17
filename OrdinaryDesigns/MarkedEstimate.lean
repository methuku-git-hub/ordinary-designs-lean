module

public import OrdinaryDesigns.ObservableChecks

@[expose] public section
namespace Designs
open Finset
open scoped Classical
noncomputable section

/-- Pure finite probability estimate. Every letter is an independent uniform
incident row-block pair. No rules, observations or conditional laws are assumed. -/
def MarkedEstimate : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ κ : ℕ, 1 ≤ κ ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀,
      ∀ K u : ℕ, 1 ≤ K → 1 ≤ u → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ F : Family n k, J * K * delta t F ≤ B n k t →
        ∃ m C l d : ℕ, l ≤ d ∧ n ≤ 2^(κ*m) ∧
          2*u * (univ.filter (fun x : Draw.Word n k t d => ¬ Draw.typical F l h m C J K x)).card ≤
            Fintype.card (Draw.Word n k t d)

/-- Sections 3 and 4.1. In particular the seeds and the choice of reserved
positions are obtained internally from the independent marked draws. -/
theorem sparseChecks_of_marked (est : MarkedEstimate) : SparseChecks := by
  intro k t h hk ht hh
  obtain ⟨κ,hκ,J₀,res⟩ := est k t h hk ht hh
  refine ⟨κ,hκ,J₀,?_⟩
  intro J hj K u hK hu
  obtain ⟨n₀,big⟩ := res J hj K u hK hu
  refine ⟨max n₀ k,?_⟩
  intro n hn a _ F hf
  obtain ⟨m,C,l,d,ld,size,p⟩ := big n (max_le_iff.mp hn).1 F hf
  exact Draw.checks_of_typical hk.le (max_le_iff.mp hn).2 a ld size p

theorem prescribing_of_unit_and_marked (unit : Residual.UnitRows) (est : MarkedEstimate) :
    Prescribing := prescribing_of_unit_and_checks unit (sparseChecks_of_marked est)

end
end Designs
