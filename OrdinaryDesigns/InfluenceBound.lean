module

public import OrdinaryDesigns.LossSupply
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

open Fourier Draw Cut
variable {A : Family n t} {e e' u : Face n t} {H I Y W : Site n}
  {R : Finset (Finset ι)} {ξ : ℝ}

variable {w : Face n t → ℝ} {D : Family n t} {η r : ℝ}

def share (G : Family n t) (a : ℝ) (I : Site n) (e u : Face n t) :=
  if e.val ∩ u.val = I then influence G a e u else 0

theorem share_nn (ap : 0 < a) (I : Site n) (e u : Face n t) : 0 ≤ share G a I e u := by
  unfold share
  split
  · exact influence_nn ap _ _
  exact le_rfl

theorem share_sum (G : Family n t) (a : ℝ) (e u : Face n t) :
    ∑ I ∈ lower n t, share G a I e u = influence G a e u := by
  by_cases h : e = u
  · simp [share,influence,h]
  have l : (e.val ∩ u.val).card < t := by
    by_contra! g
    have i := eq_of_subset_of_card_le inter_subset_left (e.property.trans_le g)
    have j := eq_of_subset_of_card_le inter_subset_right (u.property.trans_le g)
    exact h (Subtype.ext (i.symm.trans j))
  have m : e.val ∩ u.val ∈ lower n t := mem_filter.mpr ⟨mem_univ _,l⟩
  simp [share,m]

theorem scale_share (l : I.card < t) (G : Family n t) (a : ℝ) (e u : Face n t) :
    share G a I e u = interaction G a I e u / reference t a I := by
  by_cases eq : e.val ∩ u.val = I
  · have ne : e ≠ u := by
      rintro rfl
      rw [inter_self] at eq
      exact l.ne ((congrArg card eq.symm).trans e.property)
    rw [share,interaction,ite_eq_left eq,ite_eq_left eq,influence,ite_eq_right ne,eq]
  simp [share,interaction,eq]

/-- Uniform estimate for all root weights and all sufficiently small
sets of missing rows. The second family need not be chosen beforehand. -/
def RowBound (G : Family n t) (b : ℕ) (a r ξ : ℝ) :=
  ∀ I : Site n, I.card < t → ∀ A : Family n t, (∀ e ∈ A, I ⊆ e.val) →
  ∀ w : Face n t → ℝ, (∀ e ∈ A, 0 ≤ w e ∧ w e ≤ 1) →
  ∀ D ⊆ G, momentBound b * D.card ≤ r^2 * reference t a I →
    ∑ e ∈ A, w e * ∑ u ∈ D, share G a I e u ≤ r*mass w A + ξ*D.card

theorem row_bound (t : ℕ) (big : 3*t ≤ b) (ap : 0 < a) (al : a ≤ 1) (dl : δ ≤ 1)
    (rp : 0 < r) (up : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Family n t, Counts G b a δ → RowBound G b a r ξ := by
  filter_upwards [eventually_gt_atTop 0,
    moment_control t big ap al dl (mul_pos (mul_pos zero_lt_two rp) up)]
    with n np h
  intro G cnt I l A inc w val D sub small
  have q := (h G cnt).rows ap rp up l sub inc val small
  have pos : 0 < reference t a I := by unfold reference; positivity
  simp only [scale_share l,div_eq_mul_inv,← sum_mul,← mul_assoc]
  rw [← div_eq_mul_inv,div_le_iff₀' pos]
  exact q

end
end Designs.Pattern
