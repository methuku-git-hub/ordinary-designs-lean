module

public import OrdinaryDesigns.OfferRisk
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

theorem small_density (b w : ℕ) (tp : 0 < θ) (rp : 0 < r)
    {z : ℝ} (zp : 0 < z) (dp : 0 < σ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≤ s₀, Affordable b w θ s ∧
      2^w*(2^w*(s/θ)) ≤ σ ∧ 2^w*(s/θ) ≤ r/2 ∧ 2^w*(s/θ) ≤ z/2 := by
  obtain ⟨x,xp,ok⟩ := affordable_pos b w tp
  let u := min (σ/2^w) (min (r/2) (z/2))
  have up : 0 < u := by unfold u; positivity
  refine ⟨min x (u/(2^w)*θ),by positivity,?_⟩
  intro s h
  obtain ⟨a,b⟩ := le_min_iff.mp h
  have le : 2^w*(s/θ) ≤ u := (le_div_iff₀' (by positivity : (0:ℝ) < 2^w)).mp
    ((div_le_iff₀ tp).mpr b)
  obtain ⟨l,m⟩ := le_min_iff.mp le
  exact ⟨ok _ a,(le_div_iff₀' (by positivity)).mp l,le_min_iff.mp m⟩

theorem offer_parameters (tp : 0 < θ) (vp : 0 < ν) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 256*σ ≤ 1 ∧ 64*σ+128*σ ≤ ν*θ := by
  let σ := min (1/256) (ν*θ/192)
  have a : σ ≤ 1/256 := min_le_left _ _
  have b : σ ≤ ν*θ/192 := min_le_right _ _
  exact ⟨σ,by unfold σ; positivity,by linarith,by linarith,by linarith⟩

theorem host_parameters (dp : 1 ≤ D) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ε ≤ r, (D:ℝ)*(r+2*ε) ≤ 1 := by
  have p : (1:ℝ) ≤ D := by exact_mod_cast dp
  have pos : 0 < (D:ℝ) := by linarith
  let r := 1/(4*(D:ℝ))
  have eq : (D:ℝ)*r = 1/4 := by unfold r; field_simp
  refine ⟨r,by unfold r; positivity,(div_le_one (by positivity)).mpr (by linarith),?_⟩
  intro ε b
  linarith [mul_le_mul_of_nonneg_left b pos.le]

theorem wide_enough (t w E : ℕ) (dp : 0 < σ) :
    ∃ J : ℕ, E ≤ J ∧ ((t:ℝ)+1)*widthCost w ≤ σ*J := by
  obtain ⟨j,b⟩ := exists_nat_gt (((t:ℝ)+1)*widthCost w/σ)
  exact ⟨max E j,le_max_left _ _,(div_le_iff₀' dp).mp (b.le.trans (by
    exact_mod_cast le_max_right E j))⟩

end
end Designs.Trials
