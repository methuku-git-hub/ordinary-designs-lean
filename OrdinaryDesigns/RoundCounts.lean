module

public import OrdinaryDesigns.RoundIncidence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

theorem shared (reg : Regular C ε D G F X E u) (nv : v ∉ W) :
    (star E u v ∩ zone E u W).card ≤ W.card*C := by
  have sub : star E u v ∩ zone E u W ⊆ W.biUnion fun f => joint E u v f := by
    intro i hi
    obtain ⟨hv,hw⟩ := mem_inter.mp hi
    obtain ⟨_,f,hf,h⟩ := mem_zone.mp hw
    exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨hv,mem_rows.mp h⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply (sum_le_sum fun f hf => reg.pairs v f (fun h => nv (h.symm ▸ hf))).trans_eq
  rw [sum_const,Nat.nsmul_eq_mul]

theorem overcount (reg : Regular C ε D G F X E u) (W : Family n t) :
    ∑ v ∈ W, (star E u v).card ≤ (zone E u W).card + W.card^2*C := by
  induction W using Finset.induction_on with
  | empty => simp [zone]
  | @insert v W nv ih =>
    have le := shared reg nv
    have eq := card_union_add_card_inter (star E u v) (zone E u W)
    have add : zone E u (insert v W) = star E u v ∪ zone E u W := biUnion_insert
    rw [sum_insert nv,add,card_insert_of_notMem nv]
    have cmp : W.card^2*C + W.card*C ≤ (W.card+1)^2*C := by
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      nlinarith
    omega

theorem zone_upper (reg : Regular C ε D G F X E u) (sub : W ⊆ G) :
    ((zone E u W).card:ℝ) ≤ W.card*((1+ε)*D) := by
  have high := sum_le_sum fun v (h : v ∈ W) => reg.high v (sub h)
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at high
  exact (Nat.cast_le.mpr card_biUnion_le).trans high

theorem zone_lower (reg : Regular C ε D G F X E u) (sub : W ⊆ G) :
    (W.card:ℝ)*((1-ε)*D) ≤ (zone E u W).card * (b k t:ℝ) := by
  have low := sum_le_sum fun v (h : v ∈ W) => reg.low v (sub h)
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at low
  apply low.trans
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (zone_incidence _ _ _)

theorem zone_fine (reg : Regular C ε D G F X E u) (sub : W ⊆ G) :
    (W.card:ℝ)*((1-ε)*D) ≤ (zone E u W).card + (W.card:ℝ)^2*C := by
  have low := sum_le_sum fun v (h : v ∈ W) => reg.low v (sub h)
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at low
  apply low.trans
  exact_mod_cast overcount reg W

theorem neighbor_size (reg : Regular C ε D G F X E u)
    (pos : 0 ≤ D) (small : ε ≤ 1) (hi : i ∈ E) :
    ((neighbors t E u i).card:ℝ) ≤ 2*b k t*D := by
  apply (zone_upper reg (legal_rows reg hi)).trans
  rw [num_rows]
  have le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show 1+ε ≤ 2 by linarith) pos) (Nat.cast_nonneg (α := ℝ) (b k t))
  linarith only [le]

end
end Designs.Round
