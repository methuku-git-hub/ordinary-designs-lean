module

public import OrdinaryDesigns.RoundCounts
public import OrdinaryDesigns.CoinTail
public import OrdinaryDesigns.LocalLemma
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

def other (E : Finset ι) (u : ι → Face n k) (v : Face n t) (i : ι) :=
  zone E u ((rows t u i).erase v)

def support (E : Finset ι) (u : ι → Face n k) (v : Face n t) :=
  (star E u v).biUnion (neighbors t E u)

def retained (E : Finset ι) (u : ι → Face n k) (v : Face n t) (A : Finset ι) :=
  (star E u v).filter fun i => Disjoint (other E u v i) A

def score (E : Finset ι) (u : ι → Face n k) (v : Face n t) (A : Finset ι) : ℝ :=
  (retained E u v A).card

theorem support_sub (E : Finset ι) (u : ι → Face n k) (v : Face n t) :
    support E u v ⊆ E := by
  intro a h
  obtain ⟨i,_,ha⟩ := mem_biUnion.mp h
  exact zone_sub _ _ _ ha

theorem support_size (reg : Regular C ε D G F X E u)
    (pos : 0 ≤ D) (small : ε ≤ 1) (hv : v ∈ G) :
    ((support E u v).card:ℝ) ≤ 4*b k t*D^2 := by
  have bnd := sum_le_sum fun i (hi : i ∈ star E u v) =>
    neighbor_size reg pos small (mem_star.mp hi).1
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at bnd
  apply ((Nat.cast_le.mpr card_biUnion_le).trans bnd).trans
  have hi := (reg.high v hv).trans (mul_le_mul_of_nonneg_right
    (show 1+ε ≤ 2 by linarith) pos)
  exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by ring)

theorem influences {a : ι} (h : a ∈ support E u v) :
    v ∈ (neighbors t E u a).biUnion (rows t u) := by
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp h
  obtain ⟨ie,hv⟩ := mem_star.mp hi
  exact mem_biUnion.mpr ⟨i,symmetry ie ha,hv⟩

theorem inverse_size (reg : Regular C ε D G F X E u)
    (pos : 0 ≤ D) (small : ε ≤ 1) (a : ι) :
    ((G.filter fun v => a ∈ support E u v).card:ℝ) ≤ 2*(b k t:ℝ)^2*D := by
  by_cases ha : a ∈ E
  · have sub : (G.filter fun v => a ∈ support E u v) ⊆
        (neighbors t E u a).biUnion (rows t u) :=
      fun _ h => influences (mem_filter.mp h).2
    have le := (card_le_card sub).trans card_biUnion_le
    simp only [num_rows,sum_const,Nat.nsmul_eq_mul] at le
    apply (Nat.cast_le.mpr le).trans
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_right (neighbor_size reg pos small ha) (Nat.cast_nonneg _)).trans_eq
    ring
  have empty : (G.filter fun v => a ∈ support E u v) = ∅ :=
    eq_empty_of_forall_notMem fun v h => ha (support_sub _ _ _ (mem_filter.mp h).2)
  rw [empty,card_empty,Nat.cast_zero]
  positivity

theorem independent (out : i ∉ support E u v) (A : Finset ι) :
    retained E u v (insert i A) = retained E u v A := by
  apply filter_congr
  intro j hj
  have no : i ∉ other E u v j := fun h =>
    out (mem_biUnion.mpr ⟨j,hj,zone_mono (erase_subset _ _) h⟩)
  rw [disjoint_insert_right,and_iff_right no]

end
end Designs.Round
