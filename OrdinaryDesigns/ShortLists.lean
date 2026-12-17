module

public import OrdinaryDesigns.Resources
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Residual
open Finset
open scoped Classical
noncomputable section

variable {n k t d r K Y D κ M : ℕ} {G R : Family n t}

theorem prefix_count {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β ≃ γ) (bad : Finset γ) (first : Finset α)
    (err : K * first.card ≤ Fintype.card α)
    (sub : ∀ x y, e (x,y) ∈ bad → x ∈ first) :
    K * bad.card ≤ Fintype.card γ := by
  have cmp : bad.card ≤ (first ×ˢ (univ : Finset β)).card := by
    apply card_le_card_of_injOn e.symm
    · intro z h
      exact mem_product.mpr ⟨sub _ (e.symm z).2 (by simpa using h),mem_univ _⟩
    exact e.symm.injective.injOn
  apply (Nat.mul_le_mul_left K cmp).trans
  rw [card_product,card_univ,← Fintype.card_congr e,Fintype.card_prod,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ err

theorem root_power {l : ℕ} (h : 6 ≤ l) : (l+1)^2 ≤ 2^l := by
  induction l, h using Nat.le_induction with
  | base => decide
  | succ l h ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    nlinarith

theorem root_size (hn : 36 ≤ n) (hk : 1 ≤ κ) : n ≤ 2^(κ*n.sqrt) := by
  have six : 6 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have l : n < (n.sqrt+1)^2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt _
  apply (l.le.trans (root_power six)).trans
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hk)

/-- Work with at most sqrt(n) columns and project back to arbitrary lengths. -/
theorem short_lists (hn : 36 ≤ n) (hk : 1 ≤ κ) {P : Family n k → Prop}
    (mono : ∀ {X Y}, X ⊆ Y → P X → P Y)
    (trial : ∀ m, n ≤ 2^(κ*m) → m^2 ≤ n →
      n^M * (univ.filter fun x : Lists n k t m => ¬P (seen x)).card ≤
        Fintype.card (Lists n k t m)) :
    Reliable t κ M P := by
  intro m sz
  by_cases short : m ≤ n.sqrt
  · exact trial m sz ((Nat.pow_le_pow_left short _).trans (Nat.sqrt_le' _))
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge short)
  refine prefix_count (appendLists n k t n.sqrt s) _ _
    (trial _ (root_size hn hk) (Nat.sqrt_le' _)) ?_
  intro x y h
  exact mem_filter.mpr ⟨mem_univ _,fun hx => (mem_filter.mp h).2
    (mono (subset_union_left.trans (seen_append x y)) hx)⟩

end
end Designs.Residual
