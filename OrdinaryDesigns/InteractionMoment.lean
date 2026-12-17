module

public import OrdinaryDesigns.RareOverlap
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

theorem overlap_small (t : ℕ) (ap : 0 < a) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ I : Site n, I.card < t →
    t*(n:ℝ)^(t-I.card-1) * ((n:ℝ)^(t-I.card) * (maxPenalty t a)^2) ≤
      η*(reference t a I)^2 := by
  obtain ⟨N,h⟩ := exists_nat_gt ((t:ℝ)*(maxPenalty t a)^2/(η*a^2))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro I i
  have lim := (div_le_iff₀ (by positivity : 0 < η*a^2)).mp (h.le.trans (Nat.cast_le.mpr hn))
  have x := mul_le_mul_of_nonneg_right lim (by positivity :
    0 ≤ (n:ℝ)^(t-I.card-1)*n^(t-I.card))
  have q : (n:ℝ) * n^(t-I.card-1) = (n:ℝ)^(t-I.card) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  unfold reference
  calc
    _ = (t:ℝ)*(maxPenalty t a)^2 * (n^(t-I.card-1)*n^(t-I.card)) := by ring
    _ ≤ _ := x.trans_eq (by
      rw [show (n:ℝ)*(η*a^2)*(n^(t-I.card-1)*n^(t-I.card)) =
        η*a^2*(n*n^(t-I.card-1))*n^(t-I.card) by ring,q]
      ring)

def CostBound (G : Family n t) (b : ℕ) (a η : ℝ) :=
  ∀ I : Site n, I.card < t → ∀ A : Family n t, (∀ e ∈ A, I ⊆ e.val) →
  ∀ w : Face n t → ℝ, (∀ e ∈ A, 0 ≤ w e ∧ w e ≤ 1) → ∀ e ∈ A,
    ∑ j ∈ A, w j * codegree G a I e j ≤
      momentBound b * reference t a I * mass w A + η * (reference t a I)^2

theorem moment_control (t : ℕ) (big : 3*t ≤ b) (ap : 0 < a) (al : a ≤ 1)
    (dl : δ ≤ 1) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Family n t, Counts G b a δ → CostBound G b a η := by
  filter_upwards [eventually_ge_atTop b,overlap_small t ap ep] with n hn small
  intro G cnt I l A inc w val e m
  let y : ℝ := (n:ℝ)^(t-I.card)*(maxPenalty t a)^2
  let z := momentBound b * reference t a I
  have yp : 0 ≤ y := by unfold y; positivity
  have zp : 0 ≤ z := by unfold z momentBound reference; positivity
  have per (j) (h : j ∈ A) : w j * codegree G a I e j ≤ z*w j +
      (if e.val ∩ j.val ≠ I then y else 0) := by
    by_cases s : e.val ∩ j.val = I
    · rw [ite_eq_right (not_not.mpr s),add_zero,mul_comm z]
      exact mul_le_mul_of_nonneg_left (cnt.codegree ap al dl big hn l s) (val j h).1
    rw [ite_eq_left s]
    exact ((mul_le_mul_of_nonneg_left (codegree_crude ap al l e j)
      (val j h).1).trans (mul_le_of_le_one_left yp (val j h).2)).trans
        (le_add_of_nonneg_left (mul_nonneg zp (val j h).1))
  apply (sum_le_sum per).trans
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast overlaps l A inc m :
    ((A.filter fun j => e.val ∩ j.val ≠ I).card : ℝ) ≤ t*(n:ℝ)^(t-I.card-1)) yp).trans
      (small I l)

end
end Designs.Pattern
