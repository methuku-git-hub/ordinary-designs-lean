module

public import OrdinaryDesigns.Simultaneous
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

/-- Sampling and trimming in §12. The density ρ governing the sampled
degree, deletion tolerance ξ and failure exponent q are chosen after h. -/
theorem sparse_detection (ht : t < k) (tp : 1 ≤ t) (M : ℕ) [NeZero M]
    (cp : 0 < c) (cs : c ≤ 1) :
    ∀ᶠ h : ℕ in atTop, ∀ ρ ξ : ℝ, 0 < ρ → 0 < ξ → ∀ q : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ (tiles : Finset (Family n t)) (A P : Family n t) (K : Family n k) (D p : ℝ),
      SeparateTiles tiles → Shape h tiles → (∀ T ∈ tiles, T ⊆ A) →
      (∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) → DenseTests M tiles A P K c D →
      0 ≤ p → p ≤ 1 → p*B n k t ≤ log n → ρ*log n ≤ p*D →
      pr K p (fun Q => ¬Sampled M tiles A K ξ (c/16) Q) ≤ ((n:ℝ)^q)⁻¹ := by
  filter_upwards [large_detection ht tp M cp,eventually_ge_atTop (2*b k t*t*(k-t))] with h test large
  intro ρ ξ rp xp q
  have pos : 0 < c/8 := by positivity
  obtain ⟨a,ap,step,cheap⟩ := parameters k t pos
  obtain ⟨s,l⟩ := test ρ rp (q+1)
  obtain ⟨m,_,local_bound⟩ := local_bad k t h (q+1) rp pos ap step cheap
  let L := 2*(q+1+t+t)
  let cost := 8*((s:ℝ)+1)*(L+(1+(h:ℝ)^t)*(2*m)*L)
  filter_upwards [l,local_bound,pair_sample ht (q+1),demand rp cp cost,
    demand rp pos (b k t),demand rp zero_lt_one 1,eventually_ge_atTop 4,
    lost_rows k t h (q+1) tp rp pos ap step cheap xp] with n detect ok pair pay high one hn del
  intro tiles A P K D p sep sh sub cover dense hp hp' cut mass
  have price : (delta t K:ℝ)*p ≤ p*D :=
    (mul_le_mul_of_nonneg_right dense.upper hp).trans_eq (mul_comm _ _)
  have unit : 1 ≤ p*D := by simpa using one _ mass
  have few := ok tiles K p (p*D) sep sh hp hp' price mass unit (high _ mass)
  have big := detect tiles A K D p sep sh sub cover dense.upper dense.detects hp hp' mass
  have gone := del tiles K p (p*D) sep sh hp hp' price mass
  let good (Q : Family n k) :=
    (delta (t-1) (expand tiles (bad t K p (2*(c/8*(p*D))) Q)):ℝ) ≤ ξ*n
  have size : pr K p (fun Q => ¬good Q) ≤ ((n:ℝ)^(q+1))⁻¹ := by
    simpa only [good,not_le] using gone
  exact four hp hp' hn (pair K p hp hp' cut) size few big
    (fun Q inc co size few high => sample_ok ht.le tp sep sh large sub cover dense hp cp cs
      unit inc co size few high (pay _ mass))

end
end Designs.Trimming
