module

public import OrdinaryDesigns.MaskVolume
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

theorem pair_avg (D : Die α) (V : α → Family n t) (w : Face n k → ℝ) (B T : Face n k) :
    D.avg (fun i => liveWeight w (V i) B * liveWeight w (V i) T) =
      w B * (w T * D.prob (fun i => trace t B ∪ trace t T ⊆ V i)) := by
  unfold Die.prob
  rw [← D.mul,← D.mul]
  apply D.congr
  intro i
  by_cases b : trace t B ⊆ V i <;> by_cases q : trace t T ⊆ V i <;>
    simp [liveWeight,Draw.bit,union_subset_iff,b,q]

theorem Weights.cross (f : Weights A F K w C) (m : e ∈ A)
    (acc : Accurate D V A h s δ) (l : 2*k.choose t ≤ h)
    (sp : 0 ≤ s) (dp : 0 ≤ δ) (pairs : PairBound t K w δ)
    (a : B ∈ through K e) :
    D.avg (fun i => liveWeight w (V i) B * volume K w e (V i)) ≤
      w B * (s^(k.choose t+(k.choose t-1)) + δ + (k.choose t:ℝ)*δ) := by
  unfold volume
  simp_rw [mul_sum]
  rw [D.sum _ (fun T i => liveWeight w (V i) B * liveWeight w (V i) T)]
  simp_rw [pair_avg]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (f.pos B)
  apply (sum_le_sum (fun T p => mul_le_mul_of_nonneg_left
    (acc.joint f l sp dp a p) (f.pos T))).trans
  simp only [mul_add,sum_add_distrib,← sum_mul,f.rows _ m,one_mul]
  apply add_le_add le_rfl
  have r := pairs.many f.pos (notMem_erase e (trace t B))
  have size : ((trace t B).erase e).card ≤ k.choose t :=
    (card_le_card (erase_subset _ _)).trans_eq (trace_size t B)
  simp only [Draw.bit,mul_ite,mul_one,mul_zero,← sum_filter]
  exact r.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) dp)

theorem Weights.second (f : Weights A F K w C) (m : e ∈ A)
    (acc : Accurate D V A h s δ) (l : 2*k.choose t ≤ h)
    (sp : 0 ≤ s) (dp : 0 ≤ δ) (pairs : PairBound t K w δ) :
    D.avg (fun i => volume K w e (V i)^2) ≤
      s^(k.choose t+(k.choose t-1)) + δ + (k.choose t:ℝ)*δ := by
  have eq : ∀ i, volume K w e (V i)^2 =
      ∑ B ∈ through K e, liveWeight w (V i) B * volume K w e (V i) :=
    fun i => by rw [← sum_mul,sq]; rfl
  rw [D.congr eq,D.sum _ (fun B i => liveWeight w (V i) B * volume K w e (V i))]
  apply (sum_le_sum (fun B mB => f.cross m acc l sp dp pairs mB)).trans
  rw [← sum_mul,f.rows _ m,one_mul]

end
end Designs.Masks
