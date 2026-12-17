module

public import OrdinaryDesigns.SparseMarks
public import OrdinaryDesigns.ShortLists
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {κ M s : ℕ} {a : ℝ}

open Residual

variable {L C J r : ℕ}

/-- The successful outcome retained after exposing the first portion of
the lists. The artificial acceptance bits need only exist. -/
def Seed (G : Family n t) (F : Family n k) (κ r L C J : ℕ) (a : ℝ) (X : Family n k) :=
  ∃ m ≥ r, n ≤ 2^(κ*m) ∧ ∃ (x : Lists n k t m) (z : Bits n t m),
    sample x z ⊆ X ∧ sample x z ⊆ legal G F ∧ Control G L C J a x z

theorem Seed.mono {X Y : Family n k} (sub : X ⊆ Y) (h : Seed G F κ r L C J a X) :
    Seed G F κ r L C J a Y := by
  obtain ⟨m,hm,sz,x,z,inc,ok,test⟩ := h
  exact ⟨m,hm,sz,x,z,inc.trans sub,ok,test⟩

theorem first_sample (hk : t < k) (tp : 1 ≤ t) (speed : 1 ≤ κ) (M : ℕ)
    (lp : 0 < L) (nz : a ≠ 0) :
    ∃ J : ℕ, ∀ r : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : Family n t, Dense (tolerance k t) G →
    ∀ F : Family n k, tolerance k t * delta t F ≤ B n k t →
    Reliable t κ M (Seed G F κ r L (cap t (M+2)) J a) := by
  obtain ⟨J,m₀,n₀,h⟩ := inexpensive k t κ M lp nz
  refine ⟨J,fun r => ⟨n₀+2*(k+t)+36+2^(κ*(m₀+r)),?_⟩⟩
  intro n hn G dense F ban
  have trivial_bound := Nat.zero_le (2^(κ*(m₀+r)))
  obtain ⟨w,law⟩ := fractional hk (by omega) dense ban
  refine short_lists (by omega) speed (fun sub => Seed.mono sub) ?_
  intro m sz short
  have big : m₀+r < m := by
    by_contra! le
    have cmp := sz.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left κ le))
    omega
  have test := h m (by omega) n (by omega) hk tp sz short law
  refine forget hk.le (by omega) law _ _
    (fun x z => ¬Control G L (cap t (M+2)) J a x z) ?_ ?_
  · intro x z pos good
    exact ⟨m,by omega,sz,x,z,subset_seen x z,legal_sample law pos,not_not.mp good⟩
  exact (mul_le_mul_of_nonneg_left test (Nat.cast_nonneg _)).trans_eq
    (error_pay (by omega) _)

end
end Designs.Thin
