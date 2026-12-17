module

public import OrdinaryDesigns.Threshold
public import OrdinaryDesigns.CorollaryThree

@[expose] public section
namespace Designs
open Filter Topology Real

/-- Sharp threshold on the complete host, along all admissible orders. -/
def SharpThreshold : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    Tendsto (fun n => scale k t n / elementaryScale k t n) atTop (𝓝 1) ∧
    Crossing k t h (fun n v => Admissible n k t v) (fun v => HasDesign t v)

def SharpThresholdAt (k t : ℕ) : Prop :=
  ∀ h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    Tendsto (fun n => scale k t n / elementaryScale k t n) atTop (𝓝 1) ∧
    Crossing k t h (fun n v => Admissible n k t v) (fun v => HasDesign t v)

theorem sharp_at {k t : ℕ} (win : WindowAt k t) : SharpThresholdAt k t := by
  intro h hk ht hh
  obtain ⟨_,_,_,_,lim⟩ := win h hk ht hh
  refine ⟨scale_ratio hk ht,crossing_of_limit hk ht _ _ ?_ lim⟩
  rintro n v G H inc ⟨D,sub,good⟩
  exact ⟨D,sub.trans inc,good⟩

theorem sharp_of_window (win : Window) : SharpThreshold :=
  fun k t => sharp_at (win k t)

theorem sharp_of_ordinary (main : Ordinary) : SharpThreshold :=
  sharp_of_window (window_of_ordinary main)

end Designs
