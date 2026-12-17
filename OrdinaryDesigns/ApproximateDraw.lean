module

public import OrdinaryDesigns.MultipleSlots
public import OrdinaryDesigns.Resources
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t q H M r D w l κ m : ℕ} {p : Fin l → Family n k}

/-- Use a fixed number of columns of the independent lists. -/
theorem prefix_estimate (P : Family n k → Prop) (mono : ∀ {X Y}, X ⊆ Y → P X → P Y)
    (bound : n^M * (univ.filter fun x : Lists n k t w => ¬ P (seen x)).card ≤
      Fintype.card (Lists n k t w)) (big : 2^(κ*w) < n) :
    Residual.Reliable t κ M P := by
  intro m size
  have wm : w ≤ m := le_of_not_gt fun a => big.not_ge
    (size.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ a.le)))
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le wm
  let e := appendLists n k t w s
  have le : (univ.filter fun x : Lists n k t (w+s) => ¬ P (seen x)).card ≤
      ((univ.filter fun x : Lists n k t w => ¬ P (seen x)) ×ˢ
        (univ : Finset (Lists n k t s))).card := by
    apply card_le_card_of_injOn e.symm _ e.symm.injective.injOn
    intro x hx
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun hp => (mem_filter.mp hx).2 ?_⟩,
      mem_univ _⟩
    apply mono _ hp
    have h := seen_append (e.symm x).1 (e.symm x).2
    rw [Prod.mk.eta,show appendLists n k t w s = e from rfl,e.apply_symm_apply] at h
    exact subset_union_left.trans h
  rw [card_product,card_univ] at le
  apply (Nat.mul_le_mul_left _ le).trans
  rw [← Nat.mul_assoc,← Fintype.card_congr e,Fintype.card_prod]
  exact Nat.mul_le_mul_right _ bound

theorem approximate_draw (ht : t ≤ k) (tp : 1 ≤ t) (hq : 1 ≤ q)
    (hd : 1 ≤ D) (hp : WideTests t H p) (hH : 1 ≤ H) (hl : 1 ≤ l)
    (loads : ∀ i, delta t (p i) ≤ q)
    (big : 2^(κ*(q*width H M (q*D))) < n) :
    Residual.Reliable t κ M (fun G => ∃ i, (p i \ G).card ≤ n^t/D) := by
  let w := width H M (q*D)
  have pos : 0 < n := Nat.zero_lt_of_lt big
  have b := multiple_loss ht pos tp hq (Nat.mul_pos hq hd) (rfl : w = width H M (q*D))
    hp hH loads
  rw [Nat.mul_div_mul_left _ _ hq] at b
  let P := fun G : Family n k => ∃ i, (p i \ G).card ≤ n^t/D
  let bad := @Finset.filter (Lists n k t (q*w)) (fun x => ¬ P (seen x))
    (fun _ => @instDecidableNot _ (Classical.propDecidable _)) univ
  let c (x : Lists n k t (q*w)) := (univ.filter fun i => failsWide p (n^t/D) i x).card
  have all (x) (hx : x ∈ bad) : l ≤ c x := by
    have h : ∀ i, failsWide p (n^t/D) i x := by
      rintro i ⟨U,_,size,j,sub⟩
      have fail : ¬ P (seen x) := by simpa only [bad,mem_filter,mem_univ,true_and] using hx
      exact fail ⟨j,(card_le_card (show p j \ seen x ⊆ U from
        fun _ hm => (mem_union.mp (sub (mem_sdiff.mp hm).1)).resolve_left
          (mem_sdiff.mp hm).2)).trans size⟩
    simp [c,h]
  have le := (sum_le_sum all).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  rw [sum_const,Nat.nsmul_eq_mul] at le
  have pp : n^M ≤ penalty n M (q*n^t) (q*D) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.mul_pos hq (Nat.pow_pos pos))) (Nat.mul_pos hq hd))
  apply prefix_estimate P _ _ big
  · intro X Y sub
    rintro ⟨i,h⟩
    exact ⟨i,(card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)).trans h⟩
  apply Nat.le_of_mul_le_mul_right _ hl
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul pp le).trans b

end
end Designs.Sampling
