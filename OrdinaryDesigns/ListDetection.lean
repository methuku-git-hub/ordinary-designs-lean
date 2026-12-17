module

public import OrdinaryDesigns.ArrivalScale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Poisson
open Finset Real Filter Topology Draw
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [DecidableEq β] {A B : Finset β} {i : β}
  {f g : Finset β → Prop} {x u p R : ℝ} {m : ℕ}

variable {n k t q κ : ℕ} {K : Family n k} {F : Family n k → Prop}

open Residual Trimming Fourier

/-- A monotone event with the stated Bernoulli failure bound is reliable
for all list lengths satisfying the logarithmic lower bound. -/
theorem transfer (ht : t < k) (tp : 1 ≤ t) (kp : 1 ≤ κ) (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ p : ℝ,
      0 ≤ p ∧ p ≤ 1 ∧ p*Designs.B n k t ≤ log n ∧ δ*log n ≤ p*Designs.B n k t ∧
      ∀ (K : Family n k) (F : Family n k → Prop),
        (∀ ⦃U V⦄, U ⊆ V → F U → F V) →
        pr K p (fun Y => ¬F Y) ≤ ((n:ℝ)^(q+1))⁻¹ → Reliable t κ q F := by
  let R := speed t q κ
  have a : 2 ≤ R := speed_lower _ _ kp
  have rp : 0 < R := by linarith
  refine ⟨1/(2*R),by positivity,?_⟩
  filter_upwards [large_B ht tp,eventually_ge_atTop 2,eventually_ge_atTop k] with n big pn kn
  let b := (Designs.B n k t:ℝ)
  have bp : 0 < b := Nat.cast_pos.mpr (block_pos kn t)
  let x := log n/(R*b)
  have xp : 0 ≤ x := div_nonneg (log_natCast_nonneg _) (by positivity)
  have xl : x ≤ 1 := (div_le_one (by positivity : 0 < R*b)).mpr
    (big.trans (mul_le_mul_of_nonneg_right a bp.le))
  have eq : R*b*x = log n := mul_div_cancel₀ _ (by positivity)
  refine ⟨tick x,tick_pos xp,tick_le _,?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right (tick_small x) bp.le).trans
    nlinarith [mul_le_mul_of_nonneg_right a (mul_nonneg bp.le xp)]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (tick_large xp xl) bp.le)
    rw [← eq]
    exact le_of_eq (by field_simp)
  intro K F mono risk m sz
  have b := count_bound (F := fun Y => ¬F Y) pn kn ht.le R (by linarith) xp (fun _ _ s z h => z (mono s h))
    (price (by omega) sz q eq) risk
  convert b using 3
  congr 1

/-- The sampled and trimmed candidates in the independent-list model. -/
theorem list_detection (ht : t < k) (tp : 1 ≤ t) (M : ℕ) [NeZero M]
    {c : ℝ} (cp : 0 < c) (cs : c ≤ 1) :
    ∀ᶠ h : ℕ in atTop, ∀ β ξ : ℝ, 0 < β → 0 < ξ → ∀ κ q : ℕ, 1 ≤ κ →
    ∀ᶠ n : ℕ in atTop, ∀ (tiles : Finset (Family n t)) (A P : Family n t) (K : Family n k)
      (D : ℝ), SeparateTiles tiles → Shape h tiles → (∀ T ∈ tiles, T ⊆ A) →
      (∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) → DenseTests M tiles A P K c D →
      β*Designs.B n k t ≤ D → Reliable t κ q (Sampled M tiles A K ξ (c/16)) := by
  filter_upwards [sparse_detection ht tp M cp cs] with h det
  intro β ξ bp xp κ q kp
  obtain ⟨δ,dp,get⟩ := transfer ht tp kp q
  filter_upwards [get,det (β*δ) ξ (by positivity) xp (q+1)] with n prob good
  intro tiles A P K D sep sh sub cover dense size
  obtain ⟨p,pp,pl,ps,big,z⟩ := prob
  apply z K _ (fun _ _ i => sampled_mono i)
  apply good tiles A P K D p sep sh sub cover dense pp pl ps
  linarith [mul_le_mul_of_nonneg_left big bp.le,mul_le_mul_of_nonneg_left size pp]

end
end Designs.Poisson
