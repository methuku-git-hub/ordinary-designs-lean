module

public import OrdinaryDesigns.TemplateGrowth
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Balance
open Finset
open scoped Classical
noncomputable section

variable {n k t j D A : ℕ} {G : Family n t} {F : Family n k}

variable {X : Finset (Finset (Fin n))} {V S : Finset (Fin n)}


theorem Host.growth (host : Host A t X F) (lo : t ≤ j) (hi : j < k+t)
    (e : Face n t) :
    A * degree (goodSets A t j X F) e.val * (n-j) ≤
      A * degree (goodSets A t (j+1) X F) e.val * (j+1-t) +
        2*lossCost k t*degree (goodSets A t j X F) e.val * (n-j) := by
  let S := (goodSets A t j X F).filter fun V => e.val ⊆ V.val
  let f (V : Face n j) := degree (goodSets A t (j+1) X F) V.val
  have le : (∑ V ∈ S, f V) ≤ degree (goodSets A t (j+1) X F) e.val * (j+1-t) := by
    have count := flag_count (t := j) (goodSets A t (j+1) X F) e lo
    rw [L,show j+1-t = j-t+1 by omega,Nat.choose_succ_self_right,
      show j-t+1 = j+1-t by omega] at count
    apply le_trans _ count.le
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    exact fun V h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have each (V) (h : V ∈ S) := host.successors hi V (mem_filter.mp (mem_filter.mp h).1).2
  have sum := sum_le_sum each
  rw [sum_const,sum_add_distrib,← mul_sum,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at sum
  have s : S.card = degree (goodSets A t j X F) e.val := rfl
  rw [s] at sum
  have fin := sum.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A le) _)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using fin

theorem Host.count (host : Host A t X F) (e : Face n t) (he : e.val ∈ X)
    (lo : t ≤ j) (hi : j ≤ k+t) :
    A * (n-t).choose (j-t) ≤ A * degree (goodSets A t j X F) e.val +
      2*lossCost k t*(j-t)*(n-t).choose (j-t) := by
  induction j,lo using Nat.le_induction with
  | base =>
    have one : 1 ≤ degree (goodSets A t t X F) e.val :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,host.start e he⟩,Subset.refl _⟩⟩
    rw [Nat.sub_self,Nat.choose_zero_right,mul_zero,zero_mul,add_zero]
    exact Nat.mul_le_mul_left _ one
  | succ j hj ih =>
    have le := ih (by omega)
    have p := host.growth hj hi e
    have all : degree (goodSets A t j X F) e.val ≤ (n-t).choose (j-t) :=
      (degree_mono (subset_univ _) _).trans_eq (full_degree e hj)
    have aux : (n-t).choose (j+1-t) * (j+1-t) = (n-t).choose (j-t) * (n-j) := by
      rw [show j+1-t = j-t+1 by omega,Nat.choose_succ_right_eq,show n-t-(j-t)=n-j by omega]
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j+1-t)
    rw [Nat.add_mul,Nat.mul_assoc A,aux,← Nat.mul_assoc,Nat.mul_assoc (2*lossCost k t*(j+1-t)),aux]
    apply (Nat.mul_le_mul_right _ le).trans
    rw [Nat.add_mul]
    apply (Nat.add_le_add_right p _).trans
    have h := Nat.mul_le_mul_right (n-j) (Nat.mul_le_mul_left (2*lossCost k t) all)
    apply (Nat.add_le_add_right (Nat.add_le_add_left h _) _).trans_eq
    rw [show j+1-t = j-t+1 by omega]
    ring

end
end Designs.Balance
