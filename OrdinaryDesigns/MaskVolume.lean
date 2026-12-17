module

public import OrdinaryDesigns.MaskRate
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

/-- Control of joint survival, only for tests of bounded size. -/
def Accurate (D : Die α) (V : α → Family n t) (A : Family n t) (h : ℕ) (s δ : ℝ) :=
  ∀ S ⊆ A, S.card ≤ h → |D.prob (fun i => S ⊆ V i) - s^S.card| ≤ δ

theorem Accurate.one (acc : Accurate D V A h s δ) (l : 1 ≤ h) (m : e ∈ A) :
    D.prob (fun i => e ∈ V i) ≤ s+δ := by
  have a := (abs_le.mp (acc {e} (singleton_subset_iff.mpr m) (by simpa using l))).2
  simp only [singleton_subset_iff,card_singleton,pow_one] at a
  linarith

theorem Weights.first (f : Weights A F K w C) (m : e ∈ A)
    (acc : Accurate D V A h s δ) (l : k.choose t ≤ h) :
    s^(k.choose t) - δ ≤ D.avg (fun i => volume K w e (V i)) := by
  have low (T) (mt : T ∈ through K e) :
      w T * (s^(k.choose t)-δ) ≤ D.avg (fun i => liveWeight w (V i) T) := by
    have a := (abs_le.mp (acc _ (f.inside (through_iff.mp mt).1)
      ((trace_size t T).trans_le l))).1
    rw [trace_size] at a
    unfold liveWeight
    rw [D.mul]
    apply mul_le_mul_of_nonneg_left _ (f.pos _)
    unfold Die.prob at a
    linarith
  unfold volume
  rw [D.sum _ (fun T i => liveWeight w (V i) T)]
  refine le_trans ?_ (sum_le_sum low)
  rw [← sum_mul,f.rows e m,one_mul]

theorem joined_size (a : e ∈ trace t B) (b : e ∈ trace t T)
    (sep : Disjoint ((trace t B).erase e) (trace t T)) :
    (trace t B ∪ trace t T).card = k.choose t + (k.choose t - 1) := by
  have eq : trace t B ∪ trace t T = (trace t B).erase e ∪ trace t T := by
    ext x
    by_cases p : x = e
    · simp [p,b]
    simp [p]
  rw [eq,card_union_of_disjoint sep,card_erase_of_mem a,trace_size,trace_size,add_comm]

theorem Accurate.joint (acc : Accurate D V A h s δ) (f : Weights A F K w C)
    (l : 2*k.choose t ≤ h) (sp : 0 ≤ s) (dp : 0 ≤ δ)
    (a : B ∈ through K e) (b : T ∈ through K e) :
    D.prob (fun i => trace t B ∪ trace t T ⊆ V i) ≤
      s^(k.choose t+(k.choose t-1)) + δ +
        bit (¬Disjoint ((trace t B).erase e) (trace t T)) := by
  by_cases sep : Disjoint ((trace t B).erase e) (trace t T)
  · have eq := joined_size (through_iff.mp a).2 (through_iff.mp b).2 sep
    have q := (abs_le.mp (acc _
      (union_subset (f.inside (through_iff.mp a).1) (f.inside (through_iff.mp b).1))
      (eq.trans_le (by omega)))).2
    rw [eq] at q
    rw [bit_no (not_not_intro sep)]
    linarith
  rw [bit_yes sep]
  exact (D.upper _).trans (le_add_of_nonneg_left (by positivity))

end
end Designs.Masks
