module

public import OrdinaryDesigns.OneDraw
public import OrdinaryDesigns.Split
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t m D r l : ℕ}

/-- At rank r allow at most l/(2(r+1)) original positions to have been
discarded. This keeps a positive number of labels even at rank zero. -/
theorem loss_budget {b c : ℕ} (hr : 0 < r) (hd : 2 ≤ D)
    (prev : 2*(r+1)*b ≤ l) (fresh : 8*r*c ≤ l) :
    2*(r/D+1)*(b+c) ≤ l := by
  have half : 2*(r/D) ≤ r :=
    (Nat.mul_le_mul_right _ hd).trans (Nat.mul_div_le _ _)
  have h1 : 3*(2*(r/D+1)*b) ≤ 2*l := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 3*(2*(r/D+1)) ≤ 2*(2*(r+1)) by omega)).trans
      (by rw [Nat.mul_assoc 2]; exact Nat.mul_le_mul_left 2 prev)
  have h2 : 3*(2*(r/D+1)*c) ≤ l := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 3*(2*(r/D+1)) ≤ 8*r by omega)).trans fresh
  rw [Nat.mul_add]
  omega

/-- An unsuccessful trial can be ignored. On a successful trial the
rank is divided by D. The sum of the new ranks contracts by D/2. -/
theorem expected_rank {α : Type} [Fintype α] {a : ℕ}
    (hd : D = 2*a) (hl : 0 < l) (c : α → ℕ)
    (mean : 8*r*D * (∑ x, c x) ≤ Fintype.card α * l) :
    a * (∑ x, if 8*r*c x ≤ l then r/D else r) ≤ r * Fintype.card α := by
  have point (x : α) (_ : x ∈ (univ : Finset α)) :
      l * D * (if 8*r*c x ≤ l then r/D else r) ≤ l*r + r*(8*r*D*c x) := by
    split
    · rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.mul_div_le r D)).trans (Nat.le_add_right _ _)
    · rename_i hx
      calc
        _ ≤ 8*r*c x * D * r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_of_not_ge hx))
        _ = r*(8*r*D*c x) := by ring
        _ ≤ _ := Nat.le_add_left _ _
  have sum := sum_le_sum point
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, ← mul_sum,
    ← mul_sum] at sum
  have total := sum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left r mean) _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) hl)
  rw [← Nat.mul_assoc, show 2*l*a = l*D by rw [hd]; ring]
  exact total.trans_eq (by ring)

def misses (p : Fin l → Family n k) (G : Family n k) (t m : ℕ) :=
  univ.filter fun x : Lists n k t m => ¬∃ i, p i ⊆ G ∪ seen x

theorem first_column (p : Fin l → Family n k) (G : Family n k) :
    (misses p G t (m+1)).card ≤
      ∑ x : Column n k t, (misses p (G ∪ seen x) t m).card := by
  let E : Column n k t × Lists n k t m ≃ Lists n k t (m+1) :=
    (Equiv.prodComm _ _).trans (appendLists n k t m 1)
  have inc (x : Column n k t) (y : Lists n k t m) :
      seen x ∪ seen y ⊆ seen (E (x,y)) := by
    rw [union_comm]
    exact seen_append y x
  let U := univ.filter fun z : Column n k t × Lists n k t m => E z ∈ misses p G t (m+1)
  have eq : U.card = (misses p G t (m+1)).card := card_equiv E fun _ => by simp [U]
  rw [← eq]
  have sub : U ⊆ univ.filter fun z : Column n k t × Lists n k t m =>
      z.2 ∈ misses p (G ∪ seen z.1) t m := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rintro ⟨i,hi⟩
    rw [union_assoc] at hi
    exact (mem_filter.mp (mem_filter.mp hz).2).2 ⟨i, hi.trans
      (union_subset_union (Subset.refl G) (inc z.1 z.2))⟩
  refine (card_le_card sub).trans_eq ?_
  rw [card_filter,← univ_product_univ,sum_product]
  apply sum_congr rfl
  intro x _
  rw [← card_filter]
  congr 1
  ext y
  simp

end
end Designs.Sampling
