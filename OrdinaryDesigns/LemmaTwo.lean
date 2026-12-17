module

public import OrdinaryDesigns.MaskHosts

public section

namespace Designs

/-- Paper I, Lemma 2, page 5. Prescribing a packing at the hitting times.
The statement in Shared includes both (2.1) and (2.2). -/
theorem lemmaTwo : Prescribing := prescribing_of_construction Masks.reserves

end Designs
