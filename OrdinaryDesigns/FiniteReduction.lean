module

public import OrdinaryDesigns.UniformReduction
public import OrdinaryDesigns.RepairExposure

public section
namespace Designs

theorem Repair.nibble_of_matching {k t κ M : ℕ} (hk : t < k)
    (tp : 1 ≤ t) (kp : 1 ≤ κ) (mp : 1 ≤ M)
    (step : Repair.MatchLaw k t) : Residual.Nibble k t κ M := by
  refine ⟨Repair.density k t κ M,Repair.density_pos _ _ _ _,?_⟩
  intro Y hy
  obtain ⟨ε,D₀,pos,law⟩ := step (Repair.bound t M) Y hy
  obtain ⟨n₀,run⟩ := Repair.expose hk tp kp mp pos D₀
  refine ⟨n₀,fun n hn G dense F ban => (run n hn G dense F ban).mono ?_⟩
  intro X success
  obtain ⟨Q,ok,inc,pack,ι,E,p,D,big,reg⟩ := success
  have result := Repair.finish hk.le ok inc pack (law n _ _ _ ι E p D big reg)
  simpa using result

/-- The remaining matching input is a deterministic assertion on a fixed
labelled family, with no reference to the sparse random sample. -/
theorem prescribing_of_matching_and_reserve
    (matching : ∀ k t, t < k → 1 ≤ t → Repair.MatchLaw k t)
    (reserve : ∀ k t κ M, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ M → Residual.ReserveLinks k t κ M) :
    Prescribing :=
  prescribing_of_nibble_and_reserve (fun k t _ _ hk ht hκ hm =>
    Repair.nibble_of_matching hk ht hκ hm (matching k t hk ht)) reserve

end Designs
