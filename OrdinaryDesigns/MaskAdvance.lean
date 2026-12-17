module

public import OrdinaryDesigns.MaskChange
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

variable [Fintype α] {D : Die α} {V : α → Family n t} {h : ℕ}

theorem tolerance (b h : ℕ) (ep : 0 < ε) :
    ∃ z δ : ℝ, 0 < z ∧ 0 < δ ∧ (b+4:ℝ)*δ ≤ z^2 ∧
      (h:ℝ)^2*δ+h*z+δ ≤ ε := by
  let z := ε/((h:ℝ)^2+h+1)
  have zp : 0 < z := by unfold z; positivity
  let δ := min z (z^2/(b+4:ℝ))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨z,δ,zp,dp,(le_div_iff₀' (by positivity)).mp (min_le_right _ _),?_⟩
  have dz : δ ≤ z := min_le_left _ _
  have eq : ((h:ℝ)^2+h+1)*z = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [eq,dz,mul_le_mul_of_nonneg_left dz (sq_nonneg (h:ℝ))]

variable [Fintype β] {E : Die β} {Z : β → Family n k}

theorem advance (ht : t ≤ k) (f : Weights A F K w C) (pairs : PairBound t K w δ)
    (ap : 0 ≤ a) (al : a ≤ 1) (sp : 0 ≤ s) (sl : s ≤ 1)
    (acc : Accurate D V A (h+2*k.choose t) s δ) (av : Avoids E Z w a)
    (ep : 0 < ε) (dp : 0 < δ) (small : ((k.choose t:ℝ)+4)*δ ≤ ε^2) :
    Accurate (D.prod E) (fun i => nextRows K (V i.1) (Z i.2)) A h
      (nextDensity (k.choose t) a s) ((h:ℝ)^2*δ+h*ε+δ) := by
  intro S sub size
  rw [av.survival,next_power]
  have l := f.mean_change ht acc (Nat.le_add_left _ _) sp sl dp.le pairs ep small ap al sub
  apply (abs_sub_le _ _ _).trans
  apply add_le_add
  · apply l.trans
    have sz : (S.card:ℝ) ≤ h := Nat.cast_le.mpr size
    gcongr
  rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))).trans
  exact acc _ sub (size.trans (Nat.le_add_right _ _))

def density (b : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | r+1 => nextDensity b a (density b a r)

theorem density_bounds (ap : 0 ≤ a) (b r : ℕ) : 0 ≤ density b a r ∧ density b a r ≤ 1 := by
  induction r with
  | zero => simp [density]
  | succ r ih =>
    rw [density,nextDensity]
    exact ⟨mul_nonneg ih.1 (exp_pos _).le,
      (mul_le_of_le_one_right ih.1 (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg ap (pow_nonneg ih.1 _))))).trans ih.2⟩

end
end Designs.Masks
