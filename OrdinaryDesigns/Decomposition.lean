module

public import OrdinaryDesigns.BaseCase
public import OrdinaryDesigns.Higher
public import OrdinaryDesigns.SparseChecks

public section
namespace Designs

/-- The three distribution and reserve problems used by the list proof.
Each input is stated at arbitrary fixed list speed and error exponent. -/
theorem unit_of_structural_inputs
    (base : ∀ d κ M, 1 ≤ d → 1 ≤ κ → 1 ≤ M → Transversal.MatchingNibble d κ M)
    (partialLaw : ∀ k t κ M, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ M → Residual.Nibble k t κ M)
    (reserve : ∀ k t κ M, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ M → Residual.ReserveLinks k t κ M) :
    Residual.UnitRows := by
  intro k t κ M hk ht hκ hm
  by_cases one : t = 1
  · subst t
    cases k with
    | zero => omega
    | succ d => exact Transversal.base_case hm (base d _ _ (by omega) (by omega) (by omega))
  have high : 2 ≤ t := by omega
  exact Residual.higher hk ht hm (reserve k t _ _ hk high (by omega) (by omega))
    (partialLaw k t _ _ hk high (by omega) (by omega))

/-- A finer reduction of Lemma 2. In particular it does not assume existence
or a spread bound for the final matching in the strength-one argument. -/
theorem prescribing_of_structural_inputs
    (base : ∀ d κ M, 1 ≤ d → 1 ≤ κ → 1 ≤ M → Transversal.MatchingNibble d κ M)
    (partialLaw : ∀ k t κ M, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ M → Residual.Nibble k t κ M)
    (reserve : ∀ k t κ M, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ M → Residual.ReserveLinks k t κ M) :
    Prescribing :=
  prescribing_of_unit (unit_of_structural_inputs base partialLaw reserve)

end Designs
