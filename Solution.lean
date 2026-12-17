module

public import OrdinaryDesigns.CorollaryThree
public import OrdinaryDesigns.ComplexInduction

public section
namespace Designs

/-- Paper I, Lemma 2 reduced to the higher-strength reserve construction. -/
theorem lemmaTwoReduction : Link.Reserves → Prescribing :=
  prescribing_of_construction

/-- Paper I, Theorem 1 assuming Lemma 2. -/
theorem theoremOne : Prescribing → Ordinary := ordinary_of_prescribing

/-- Paper I, Corollary 3 assuming Theorem 1. -/
theorem corollaryThree : Ordinary → Window := window_of_ordinary

end Designs
