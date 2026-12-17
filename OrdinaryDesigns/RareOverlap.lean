module

public import OrdinaryDesigns.RowCodegrees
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

def maxPenalty (t : ℕ) (a : ℝ) := (a⁻¹)^(2^(t+t):ℕ)

theorem penalty_le (ap : 0 < a) (al : a ≤ 1) (e u : Face n t) :
    penalty G a e.val u.val ≤ maxPenalty t a := by
  apply pow_le_pow_right₀ ((one_le_inv₀ ap).mpr al)
  have inc : mixed G e.val u.val ⊆ Signed.tile t (e.val ∪ u.val) :=
    fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  apply (card_le_card inc).trans
  rw [Signed.tile_size]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide)
    ((card_union_le _ _).trans_eq (by rw [e.property,u.property])))

theorem interaction_bound (ap : 0 < a) (al : a ≤ 1) (e u : Face n t) :
    interaction G a I e u ≤ maxPenalty t a := by
  unfold interaction
  split
  · exact penalty_le ap al _ _
  unfold maxPenalty; positivity

theorem codegree_crude (ap : 0 < a) (al : a ≤ 1) (l : I.card < t) (e e' : Face n t) :
    codegree G a I e e' ≤ n^(t-I.card)*(maxPenalty t a)^2 := by
  have np : 0 ≤ maxPenalty t a := by unfold maxPenalty; positivity
  have c := full_degree_le (⟨I,rfl⟩ : Face n I.card) l.le
  calc
    _ ≤ ∑ _ ∈ G.filter (fun u => I ⊆ u.val), (maxPenalty t a)^2 := by
      rw [codegree,sum_filter]
      apply sum_le_sum
      intro u _
      by_cases q : I ⊆ u.val
      · rw [ite_eq_left q,sq]
        exact mul_le_mul (interaction_bound ap al _ _) (interaction_bound ap al _ _)
          (interaction_nn ap _ _) np
      have j : e.val ∩ u.val ≠ I := fun a => q (a ▸ inter_subset_right)
      simp [interaction,j,q]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (degree_mono (subset_univ G) I).trans c) (sq_nonneg _)

theorem overlaps (l : I.card < t) (A : Family n t) (common : ∀ e ∈ A, I ⊆ e.val)
    (m : e ∈ A) :
    (A.filter fun e' => e.val ∩ e'.val ≠ I).card ≤ t * n^(t-I.card-1) := by
  let F (x : Fin n) := (univ : Family n t).filter fun e' => insert x I ⊆ e'.val
  have inc : (A.filter fun e' => e.val ∩ e'.val ≠ I) ⊆ (e.val \ I).biUnion F := by
    intro u h
    obtain ⟨i,o⟩ := mem_filter.mp h
    obtain ⟨x,a,b⟩ := not_subset.mp (show ¬ e.val ∩ u.val ⊆ I from
      fun q => o (Subset.antisymm q (subset_inter (common _ m) (common _ i))))
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨(mem_inter.mp a).1,b⟩,
      mem_filter.mpr ⟨mem_univ _,insert_subset (mem_inter.mp a).2 (common _ i)⟩⟩
  have each (x) (h : x ∈ e.val \ I) : (F x).card ≤ n^(t-I.card-1) := by
    rw [Nat.sub_sub]
    exact full_degree_le (⟨insert x I,card_insert_of_notMem (mem_sdiff.mp h).2⟩ :
      Face n (I.card+1)) l
  apply ((card_le_card inc).trans card_biUnion_le).trans
  apply (sum_le_sum each).trans
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans_eq e.property)

end
end Designs.Pattern
