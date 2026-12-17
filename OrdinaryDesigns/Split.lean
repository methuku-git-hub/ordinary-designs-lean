module

public import OrdinaryDesigns.Prohibitions
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs
open Finset
noncomputable section
open scoped Classical

variable {n k t m r s : ℕ}

/-- Two disjoint pieces of a uniform list are independent, with replacement. -/
def appendLists (n k t r s : ℕ) :
    Lists n k t r × Lists n k t s ≃ Lists n k t (r+s) where
  toFun z e := Fin.append (z.1 e) (z.2 e)
  invFun x := (fun e j => x e (Fin.castAdd s j), fun e j => x e (Fin.natAdd r j))
  left_inv _ := Prod.ext (funext fun _ => funext fun _ => Fin.append_left _ _ _)
    (funext fun _ => funext fun _ => Fin.append_right _ _ _)
  right_inv _ := funext fun _ => Fin.append_castAdd_natAdd

theorem seen_append (x : Lists n k t r) (y : Lists n k t s) :
    seen x ∪ seen y ⊆ seen (appendLists n k t r s (x,y)) := by
  intro T ht
  rcases mem_union.mp ht with h | h
  · obtain ⟨e, he, h⟩ := mem_biUnion.mp h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨e,he,mem_image.mpr
      ⟨Fin.castAdd s i, mem_univ _, congrArg Subtype.val (Fin.append_left _ _ _)⟩⟩
  · obtain ⟨e, he, h⟩ := mem_biUnion.mp h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨e,he,mem_image.mpr
      ⟨Fin.natAdd r i, mem_univ _, congrArg Subtype.val (Fin.append_right _ _ _)⟩⟩

theorem two_trials {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] (e : α × β ≃ γ)
    (hn : 2 ≤ n) (bad : Finset γ) (first : Finset α)
    (err : n^2 * first.card ≤ Fintype.card α)
    (next : ∀ x ∉ first, n^2 * (univ.filter fun y => e (x,y) ∈ bad).card ≤ Fintype.card β) :
    n * bad.card ≤ Fintype.card γ := by
  let c := fun x => (univ.filter fun y => e (x,y) ∈ bad).card
  have count : bad.card = ∑ x, c x := by
    have eq : (univ.filter fun z => e z ∈ bad).card = bad.card :=
      card_equiv e fun z => by simp
    rw [← eq, card_filter, ← univ_product_univ, sum_product]
    simp only [c, card_filter]
  have bound (x : α) (_ : x ∈ (univ : Finset α)) :
      n^2 * c x ≤ (if x ∈ first then n^2 * Fintype.card β else 0) + Fintype.card β := by
    by_cases h : x ∈ first
    · rw [ite_eq_left h]
      apply le_trans _ (Nat.le_add_right _ _)
      exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans_eq card_univ)
    · rw [ite_eq_right h, zero_add]
      exact next x h
  have le := sum_le_sum bound
  rw [← mul_sum, ← count, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul,
    ← Nat.mul_assoc, Nat.mul_comm first.card] at le
  have h2 := le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (Fintype.card β) err) _)
  rw [← Fintype.card_congr e, Fintype.card_prod]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  rw [← Nat.mul_assoc, ← sq]
  apply h2.trans
  rw [← two_mul]
  exact Nat.mul_le_mul_right _ hn

theorem split_size {κ : ℕ} (hn : 2^κ < n) (sz : n ≤ 2^(κ*m)) :
    ∃ r s : ℕ, m = r+s ∧ n ≤ 2^(3*κ*r) ∧ n ≤ 2^(3*κ*s) := by
  have hm : 2 ≤ m := by
    by_contra! lt
    have le : κ*m ≤ κ := (Nat.mul_le_mul_left κ (show m ≤ 1 by omega)).trans_eq (Nat.mul_one _)
    exact hn.not_ge (sz.trans (Nat.pow_le_pow_right (by decide) le))
  refine ⟨m/2, m-m/2, by omega, ?_, ?_⟩ <;>
    apply sz.trans <;> apply Nat.pow_le_pow_right (by decide) <;>
      rw [Nat.mul_comm 3, Nat.mul_assoc] <;> exact Nat.mul_le_mul_left _ (by omega)

end
end Designs
