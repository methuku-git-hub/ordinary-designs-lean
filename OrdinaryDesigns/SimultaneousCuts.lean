module

public import OrdinaryDesigns.CutUnion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A X : Finset α} {J U V : Finset ι} {f : α → ℝ}
  {p a s δ C u ε ξ : ℝ} {n t : ℕ}

abbrev Site (n : ℕ) := Finset (Fin n)

abbrev Cost (n : ℕ) (α : Type) := Site n → Finset (Site n) → Finset (Site n) → α → ℝ

def Over (F : Cost n α) (A : Finset α) (t : ℕ) (p a ξ : ℝ)
    (I : Site n) (U V : Finset (Site n)) (X : Finset α) :=
  2*(p*∑ i ∈ A, F I U V i) + ξ*(mass (reference t a) U + mass (reference t a) V) <
    ∑ i ∈ X, F I U V i

def Excess (F : Cost n α) (A : Finset α) (t : ℕ) (p a ξ : ℝ) (X : Finset α) :=
  ∃ I ∈ lower n t, ∃ U ⊆ lower n t, ∃ V ⊆ lower n t, U.Nonempty ∧ Over F A t p a ξ I U V X

theorem lower_price {n : ℕ} (ap : 0 ≤ a) (I : Site n) (m : I ∈ lower n t) :
    a*n ≤ reference t a I := by
  have l := (mem_filter.mp m).2
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_self_pow (show t-I.card ≠ 0 by omega) n) ap

theorem simultaneous (t : ℕ) (ap : 0 < a) (cp : 0 < C) (xp : 0 < ξ) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : Type} (F : Cost n α) (A : Finset α) (p : ℝ),
      0 ≤ p → p ≤ 1 → (∀ I ∈ lower n t, ∀ U ⊆ lower n t, ∀ V ⊆ lower n t,
        ∀ i ∈ A, 0 ≤ F I U V i ∧ F I U V i ≤ C) →
      pr A p (Excess F A t p a ξ) ≤ ε := by
  let u := ξ/(2*C)
  have up : 0 < u := by unfold u; positivity
  have l := (poly_exp t (mul_pos up ap)).const_mul (4*t:ℝ)
  rw [mul_zero] at l
  filter_upwards [lower_limit t up ap,l.eventually (gt_mem_nhds ep),
    eventually_ge_atTop 1] with n lim h hn
  change 4*t*((n:ℝ)^t * exp (-(u*a*n))) < ε at h
  intro α F A p hp hs bounded
  let bad := fun I X => ∃ U ⊆ lower n t, ∃ V ⊆ lower n t,
    U.Nonempty ∧ Over F A t p a ξ I U V X
  have per (I) (m : I ∈ lower n t) : pr A p (bad I) ≤ 4 * exp (-(u*(a*n))) := by
    apply weighted_union hp hs _ lim.le
    intro U q V r ne
    have b := bounded _ m _ q _ r
    exact tail_factor hp hs cp xp (by positivity) (lower_price ap.le) q r ne
      (fun i k => (b i k).1) (fun i k => (b i k).2)
  apply le_trans (pr_union_le hp hs (lower n t) bad (fun _ _ e => e))
  apply le_trans (sum_le_sum per)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lower_count hn)) (by positivity)).trans
  apply le_trans _ (le_of_lt h)
  push_cast
  rw [← mul_assoc u]
  exact le_of_eq (by ring)

end
end Designs.Cut
