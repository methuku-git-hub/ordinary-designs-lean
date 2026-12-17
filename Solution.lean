module

public import OrdinaryDesigns.CorollaryThree
public import OrdinaryDesigns.Near

public section
namespace Designs

/-- Reduction of Lemma 2. Both missing inputs remain explicit. -/
theorem lemmaTwoReduction : Residual.UnitRows → SparseChecks → Prescribing :=
  prescribing_of_unit_and_checks

/-- Paper I, Theorem 1 assuming Lemma 2. -/
theorem theoremOne : Prescribing → Ordinary := ordinary_of_prescribing

/-- Paper I, Corollary 3 assuming Theorem 1. -/
theorem corollaryThree : Ordinary → Window := window_of_ordinary

end Designs
