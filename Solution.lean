module

public import OrdinaryDesigns.CorollaryThree
public import OrdinaryDesigns.SparseChecks

public section
namespace Designs

/-- Reduction of Lemma 2. Only the one-copy list decomposition remains open. -/
theorem lemmaTwoReduction : Residual.UnitRows → Prescribing :=
  prescribing_of_unit

/-- Paper I, Theorem 1 assuming Lemma 2. -/
theorem theoremOne : Prescribing → Ordinary := ordinary_of_prescribing

/-- Paper I, Corollary 3 assuming Theorem 1. -/
theorem corollaryThree : Ordinary → Window := window_of_ordinary

end Designs
