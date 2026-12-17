module

public import OrdinaryDesigns.PointResults
public import OrdinaryDesigns.ComplexInduction
public import OrdinaryDesigns.PlaceCap
public import OrdinaryDesigns.OfferedTiles
public import OrdinaryDesigns.FourierCriterion

public section
namespace Designs

theorem prescribing_of_faces
    (reserve : ∀ k t κ M, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ M → Reserve.ThroughFaces k t κ M) :
    Prescribing :=
  prescribing_of_reserve fun k t κ M hk ht hp hm =>
    Reserve.through_rows hk (by omega) hm (reserve k t _ _ hk ht (by omega) (by omega))

end Designs
