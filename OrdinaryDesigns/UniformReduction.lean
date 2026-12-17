module

public import OrdinaryDesigns.PointReduction

public section
namespace Designs

/-- Two sufficient inputs to the proof of Lemma 2. The first has identical
quantifiers and conclusions for strength one and higher strength. -/
theorem prescribing_of_nibble_and_reserve
    (partialLaw : ∀ k t κ M, t < k → 1 ≤ t → 1 ≤ κ → 1 ≤ M → Residual.Nibble k t κ M)
    (reserve : ∀ k t κ M, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ M → Residual.ReserveLinks k t κ M) :
    Prescribing :=
  prescribing_of_structural_inputs
    (fun d κ M hd hκ _ => Protect.matching_of_nibble
      (partialLaw (d+1) 1 κ (M+1) (by omega) le_rfl hκ (by omega)))
    (fun k t κ M hk ht => partialLaw k t κ M hk (by omega)) reserve

end Designs
