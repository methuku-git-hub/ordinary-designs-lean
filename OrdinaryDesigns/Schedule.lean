module

public import OrdinaryDesigns.AdmissibleRound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

variable {B a D₀ : ℝ}

/-- A common choice of step size and tilt, independent of the current
degree scale and tolerance. -/
structure Plan (C : ℕ) (B θ δ a : ℝ) : Prop where
  width : 1 ≤ B
  slack : 0 < δ
  step : 0 < θ
  small : θ ≤ δ
  width_step : 2*B*θ ≤ 1
  cost : 8*weight B*θ ≤ 1/2
  tilt : 0 < a
  range : a*(B*C) ≤ 1
  variance : 4*B*(a*(B*C))^2 ≤ a*δ/4
  charge : 8*weight B*θ*(4*B) ≤ a*δ/4

open Filter Topology

theorem tiny_step (w : ℝ) {z : ℝ} (h : 0 < z) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, w*x ≤ z := by
  have le : Tendsto (fun x : ℝ => w*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := 𝓝 0)) (s := Set.Ioi 0)).const_mul w
  exact (le.eventually (gt_mem_nhds h)).mono fun _ hx => hx.le

theorem plan (C : ℕ) (b : 1 ≤ B) (dp : 0 < δ) :
    ∃ θ a : ℝ, Plan C B θ δ a := by
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨a,pa,one,two⟩ := (pos.and ((tiny_step (B*C) one_pos).and
    (tiny_step (4*B*(B*C)^2) (show 0 < δ/4 by positivity)))).exists
  have cost : 4*B*(a*(B*C))^2 ≤ a*δ/4 := by
    linarith only [mul_le_mul_of_nonneg_left two pa.le]
  obtain ⟨θ,pt,small,width,cheap,charge⟩ := (pos.and ((tiny_step 1 dp).and
    ((tiny_step (2*B) one_pos).and ((tiny_step (8*weight B)
      (show (0:ℝ) < 1/2 by norm_num)).and
      (tiny_step (8*weight B*(4*B)) (show 0 < a*δ/4 by positivity)))))).exists
  exact ⟨θ,a,b,dp,pt,by simpa using small,width,cheap,pa,
    by rw [mul_comm]; exact one,cost,by rwa [mul_right_comm]⟩

theorem tail_threshold {c : ℝ} (pc : 0 < c) (pt : 0 < θ) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, 0 < D → exp (-c*D) ≤ (θ/D)^2 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.atTop_mul_const pc)
  obtain ⟨D₀,big⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds
    (show (0:ℝ) < c^2*θ^2 by positivity)))
  refine ⟨D₀,fun D hd pd => ?_⟩
  have le : (D*c)^2*exp (-(D*c)) < c^2*θ^2 := big D hd
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < c^2 by positivity)).mp
  rw [neg_mul,mul_comm c D]
  linarith only [le]

end
end Designs.Round
