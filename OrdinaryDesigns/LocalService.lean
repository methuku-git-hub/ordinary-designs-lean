module

public import OrdinaryDesigns.FirstSample
public import OrdinaryDesigns.Requests
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {A L R κ M r : ℕ} {V W : Family n t} {Q : Family n k} {v : Face n t}

def ban (G : Family n t) (F : Family n k) := univ \ legal G F

def strength (k t R : ℕ) := 2*R*defect k t + 2
def need (k t R : ℕ) := (strength k t R)^(k-t+1) + tolerance k t

theorem weaken {D D' : ℕ} (le : D' ≤ D) (host : Dense D G) : Dense D' G := by
  obtain ⟨X,zero,down,rows,ext⟩ := host
  exact ⟨X,zero,down,rows,fun U hu h => (Nat.mul_le_mul_right _ le).trans (ext U hu h)⟩

theorem local_count (hk : t < k) (hn : 2*(k+t) ≤ n)
    (dense : Dense (need k t R) G) (sparse : need k t R * delta t F ≤ B n k t)
    (e : Face n t) (he : e ∈ G) : 2*R*degree (ban G F) e.val ≤ B n k t := by
  let D := strength k t R
  have pd : 2 ≤ D := by unfold D strength; omega
  have lo : D^(k-t+1) ≤ need k t R := Nat.le_add_right _ _
  obtain ⟨X,_,down,rows,ext⟩ := weaken lo dense
  have host : Host D t X F := by
    refine ⟨hk,pd,hn,fun _ h => (down _ h).2,?_,(Nat.mul_le_mul_right _ lo).trans sparse⟩
    intro U hu u
    exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.succ_ne_zero (k-t)) D)).trans (ext U hu u)
  have sub : goodSets D t k X F ⊆ legal G F :=
    fun T h => host.valid rows (mem_filter.mp h).2 T (Subset.refl _)
  have cnt := host.count e ((rows e).mp he) hk.le (by omega)
  have upper := Nat.mul_le_mul (Nat.mul_le_mul_left (2*lossCost k t) (Nat.sub_le k t))
    (le_refl ((n-t).choose (k-t)))
  have add := cnt.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (degree_mono sub e.val)) upper)
  have eq : degree (ban G F) e.val + degree (legal G F) e.val = B n k t := by
    rw [← degree_union (show Disjoint (ban G F) (legal G F) from sdiff_disjoint),
      ban,sdiff_union_of_subset (subset_univ _),full_degree _ hk.le]; rfl
  change D * B n k t ≤ D * degree (legal G F) e.val + defect k t * B n k t at add
  have b : D * degree (ban G F) e.val ≤ defect k t * B n k t := by
    rw [← eq,Nat.mul_add] at add
    rw [← eq]
    omega
  by_cases p : defect k t = 0
  · rw [p,Nat.zero_mul] at b
    have z := (Nat.le_mul_of_pos_left _ (by omega : 0 < D)).trans b
    rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero p)
  rw [← Nat.mul_assoc,Nat.mul_comm (defect k t)]
  exact (Nat.mul_le_mul_right _ (show 2*R*defect k t ≤ D from Nat.le_add_right _ _)).trans b

end
end Designs.Repair
