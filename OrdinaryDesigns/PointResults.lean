module

public import OrdinaryDesigns.MatchingStep
public import OrdinaryDesigns.Sharp

public section
namespace Designs

theorem prescribing_at_of_unit {k t : ℕ} (unit : Residual.UnitRowsAt k t) :
    PrescribingAt k t :=
  prescribing_at_of_lists
    (independent_at sample_packing (solve_at unit (near_at unit) sparse_requests))
    (draws_of_reserved (reserve_of_checks sparse_checks))

theorem window_iff : Window ↔ ∀ k t, WindowAt k t := Iff.rfl
theorem sharp_iff : SharpThreshold ↔ ∀ k t, SharpThresholdAt k t := Iff.rfl

namespace Points

/-- The entire assertion of Lemma 2 at strength one. -/
theorem lemmaTwo (k : ℕ) : PrescribingAt k 1 := by
  apply prescribing_at_of_unit
  intro κ M hk _ kp mp
  cases k with
  | zero => omega
  | succ d => exact strength_one (by omega) kp mp

/-- Simultaneous hitting times and prefix rules for every fixed index bound. -/
theorem theoremOne (k : ℕ) : OrdinaryAt k 1 :=
  ordinary_at (lemmaTwo k)

/-- The uniform approximation and the complete-host critical window. -/
theorem corollaryThree (k : ℕ) : WindowAt k 1 :=
  window_at (theoremOne k) no_deficiency critical_mean

theorem sharp (k : ℕ) : SharpThresholdAt k 1 :=
  sharp_at (corollaryThree k)

end Points
end Designs
