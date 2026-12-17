module

public import OrdinaryDesigns.DrawConstants

public section
namespace Designs
open Finset Filter Draw
open scoped Classical
noncomputable section

/-- The independent marked process satisfies the sparse exceptional row
estimate. The constants κ and J₀ are chosen independently of K and u. -/
theorem marked_estimate : MarkedEstimate := by
  intro k t h hk ht hh
  obtain ⟨κ,hκ,cols⟩ := column_length ht hk.le hh
  refine ⟨κ,hκ,8*b k t,?_⟩
  intro J hj K u hK _
  let C := depth k t
  let A := scale k t J K h
  apply eventually_atTop.mp
  filter_upwards [cols,bounds_eventually hk.le ht hh,log_le_blocks hk ht,
    envelope_small hk.le ht h C A u,eventually_ge_atTop k,
    eventually_ge_atTop (4*b k t*Designs.d k t + t),eventually_ge_atTop (2*A*C)]
    with n size H big small hn n₁ n₂
  intro F hf
  let : Nonempty (Flag n k t) := nonempty_flag hk.le hn
  refine ⟨columns k t h n,C,lowerCut k t n,upperCut t n,H.cuts,size,?_⟩
  have cq : 0 < quota h (columns k t h n) C :=
    Nat.lt_of_lt_of_le (Nat.mul_pos H.Cpos H.Cpos) (Nat.le_add_left _ _)
  have finite := Draw.bound hk hn ht H.cuts (tilt_pos hk.le).le H.small cq
    (H.budget big hj hK hf) (by omega) (J := J) (K := K) n₂
  exact to_counts _ (finite.trans (H.envelope_le J K)) small

/-- The full observable construction of §§3–4.1, with its error bound. -/
theorem sparse_checks : SparseChecks := sparseChecks_of_marked marked_estimate

/-- The only remaining hypothesis is the one-copy list result. -/
theorem prescribing_of_unit (unit : Residual.UnitRows) : Prescribing :=
  prescribing_of_unit_and_checks unit sparse_checks

end
end Designs
