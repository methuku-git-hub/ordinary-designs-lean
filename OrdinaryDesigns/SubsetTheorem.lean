module

public import OrdinaryDesigns.LowerStars
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

open Signed
variable {m h : ℕ} {H Y : Finset (Fin n)} {T : Family n t}

open Filter Topology

/-- Appendix H in the indicator form used in §§12–13. The tile threshold
is uniform in both the reference density and the cost of short global
representations. The order threshold may depend on the density. -/
theorem subset_theorem (ht : t < k) (tp : 1 ≤ t) (base : Base k t M)
    {γ C₀ : ℝ} (gp : 0 < γ) (cp : 0 < C₀) :
    ∀ᶠ h : ℕ in atTop, ∀ α : ℝ, 0 < α → ∀ᶠ n : ℕ in atTop,
      ∀ (A : Family n t) (tiles : Finset (Family n t)) (Q : Family n k),
      SeparateTiles tiles → Shape h tiles → (∀ T ∈ tiles, T ⊆ A) →
      (∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) → IsPacking t Q →
      ∀ L : ℝ, 0 < L → Sparse M k tiles A α L → Closed A α L C₀ → StarBound A α →
        Detect M tiles A Q γ → Adjust tiles A Q := by
  obtain ⟨r,rp,rs,hr⟩ := contraction M
  let l := -log r * γ / 3
  have pos : 0 < l := div_pos (mul_pos (neg_pos.mpr (log_neg rp rs)) gp) (by norm_num)
  let b := l/(2*C₀)
  have bp : 0 < b := by unfold b; positivity
  have budget : 2*b*C₀ ≤ l := by
    rw [mul_comm 2 b,mul_assoc]
    exact (div_mul_cancel₀ l (by positivity : 2*C₀ ≠ 0)).le
  have tk : 0 < t := tp
  have kp : 0 < k := tk.trans ht
  let u := l/(2*(k:ℝ)*t)
  have up : 0 < u := by unfold u; positivity
  have pay : 2*(k:ℝ)*t*u ≤ l := (mul_div_cancel₀ l (by positivity : 2*(k:ℝ)*t ≠ 0)).le
  filter_upwards [large_tile k t M up pos bp] with h hh
  obtain ⟨large,low,lim,d,cap,loss⟩ := hh
  let δ := tolerance t M u h
  have dp : 0 ≤ δ := tol_pos _ _ _ _
  let c := 1+2*δ
  have c1 : 1 ≤ c := by unfold c; linarith
  have gap : c*δ ≤ c-1 := by
    have c2 : c ≤ 2 := by change 2*δ ≤ 1 at cap; unfold c; linarith
    exact (mul_le_mul_of_nonneg_right c2 dp).trans_eq (by unfold c; ring)
  intro α ap
  filter_upwards [lower_limit t bp ap] with n small
  intro A tiles Q sep sh sub cover pack L lp short close count det
  have loc := local_mass M ht large up pay low lim pack sep sh
  have gain : 3*l ≤ -log r*γ := by unfold l; linarith
  have dec := decay_bound rp rs dp loss gain pack sep sh det
  exact star_criterion base sep sub cover pack lp short close count dp d budget small
    c1 rp.le pos.le hr gap loc dec

end
end Designs.Fourier
