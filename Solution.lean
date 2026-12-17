module

public import OrdinaryDesigns.LemmaTwo
public import OrdinaryDesigns.Sharp

public section
namespace Designs

/-- Paper I, Theorem 1 assuming Lemma 2. -/
theorem theoremOne : Prescribing → Ordinary := ordinary_of_prescribing

/-- Paper I, Corollary 3 assuming only Theorem 1. -/
theorem corollaryThree : Ordinary → Window ∧ SharpThreshold :=
  fun main => ⟨window_of_ordinary main, sharp_of_ordinary main⟩

/-- The unconditional application to all admissible schedules. -/
theorem ordinary : Ordinary := theoremOne lemmaTwo

/-- Both the limiting law and the sharp threshold, unconditionally. -/
theorem window_and_threshold : Window ∧ SharpThreshold := corollaryThree ordinary

end Designs
