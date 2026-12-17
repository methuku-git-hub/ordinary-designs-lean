module

public import OrdinaryDesigns.TrialScales
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

open Signed Residual
variable {E : ℕ} {I X : Finset (Fin w ↪ Fin n)} {δ : ℝ}

variable {budget σ ν r ε η μ : ℝ}

/-- Choosing the constants and joining the colouring and pruning
arguments. All input hosts here may have nondivisible row sets. -/
theorem experiment (ht : t < k) (tp : 1 ≤ t)
    (prune : Pruning k t) (masks : Colouring k t) : Experiment k t := by
  intro D dp
  obtain ⟨c,C₀,cp,cs,bp,tiles⟩ := prune D dp
  obtain ⟨r,rp,rs,host⟩ := host_parameters dp
  refine ⟨c,C₀,cp,cs,bp,?_⟩
  filter_upwards [tiles,eventually_ge_atTop k] with h choose large
  intro adm w U eq all budget
  have ku : k ≤ U.card := by rwa [eq]
  have tu := ht.le.trans ku
  have kw : k ≤ w := ku.trans (by simpa using card_le_univ U)
  obtain ⟨mp,ms⟩ := marking_rate k t U
  obtain ⟨ν,vp,mark⟩ := choose adm w U eq
  obtain ⟨σ,sp,ss,cap,pay⟩ := offer_parameters mp vp
  obtain ⟨η,ep,colours⟩ := masks w U ku all r σ rp rs sp ss
  let z := min (η/3) 1
  have zp : 0 < z := by unfold z; positivity
  have zs : z ≤ 1 := min_le_right _ _
  have price : z+2*z ≤ η := by linarith [show z ≤ η/3 from min_le_left _ _]
  obtain ⟨s₀,small,cheap⟩ := small_density budget w mp rp zp sp
  obtain ⟨s,β,J,pos,le,pp,jp,robust⟩ := mark s₀ small
  obtain ⟨aff,rare,background,degree⟩ := cheap s le
  have s1 : s ≤ 1 := by linarith [aff.1]
  obtain ⟨E,q,H,a,b,pe,pq,ph,pa,ε,ep',colour⟩ :=
    colours _ (density_pos w pos mp)
  obtain ⟨E',bigger,fits⟩ := wide_enough t w E sp
  have ep'' : 0 < min ε r := lt_min ep' rp
  have alpha : 0 < tick s := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos pos))
  refine ⟨tick s,β,J,alpha,pp,jp,E',q,H,a,pe.trans bigger,pq,ph,pa,?_⟩
  filter_upwards [robust,colour,eventually_ge_atTop (2*w),
    eventually_ge_atTop (32*(budget+1)),plenty tp tu mp pos s1,
    gain_bound tp w pos mp sp,host_high tu pos mp rp rs ep'' background (max b t),
    host_high tu pos mp zp zs zp degree t] with n pruneN colourN hn big many gain high thin
  intro G g F f
  apply bernoulli_trials tp tu hn big mp pos aff
  have ok := typical_offers ht.le kw tu hn mp pos aff.1 sp cap rare (pe.trans bigger) fits g f many
  apply offer_risk tp tu hn mp ms pos aff.1 ok high thin zp price pruneN
  have col := colourN G (Repair.weaken bigger g) F ((Nat.mul_le_mul_right _ bigger).trans f)
  intro X
  apply successful tp tu hn mp ms rfl pos s1 sp ss pay rp ep''
    (host _ (min_le_right _ _)) (le_max_right _ _) gain
  exact fun V v => col V (weaken_uniform (le_max_left _ _) (min_le_left _ _) v)

theorem reserves_of_inputs
    (prune : ∀ k t, t < k → 2 ≤ t → Pruning k t)
    (masks : ∀ k t, t < k → 2 ≤ t → Colouring k t) : Link.Reserves :=
  reserves fun k t hk ht =>
    experiment hk (by omega) (prune k t hk ht) (masks k t hk ht)

theorem prescribing_of_inputs
    (prune : ∀ k t, t < k → 2 ≤ t → Pruning k t)
    (masks : ∀ k t, t < k → 2 ≤ t → Colouring k t) : Prescribing :=
  prescribing_of_construction (reserves_of_inputs prune masks)

end
end Designs.Trials
