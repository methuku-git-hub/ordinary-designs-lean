module

public import OrdinaryDesigns.Alignment
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t H M r D w l : ℕ} {p : Fin l → Family n k}

/-- Fail to reduce the i-th label to at most s blocks when the wide
part of the lists has been exposed. The reduced label need only complete
some original target. -/
def failsWide (p : Fin l → Family n k) (s : ℕ) (i : Fin l) (x : Lists n k t w) : Prop :=
  ¬∃ U ⊆ p i, U.card ≤ s ∧ ∃ j, p j ⊆ seen x ∪ U

theorem sum_wide (pos : 0 < n) (hr : 0 < r) (hn : n ≤ r) (hd : 0 < D)
    (hw : w = width H M D) (hp : WideTests t H p)
    (S : Family n k) (a : Color n k w) (size : S.card ≤ r)
    (c : Labels n k l w → ℕ) (L : ℕ)
    (cnt : ∀ j, c j ≤ L * B n k t ^ (aligned S (p j.1) a j.2).card)
    (zero : ∀ j, (aligned S (p j.1) a j.2).card ≤ r / D → c j = 0) :
    penalty n M r D ^ 2 * (∑ j, c j) ≤ L * Fintype.card (Labels n k l w) := by
  let g := fun j : Labels n k l w => aligned S (p j.1) a j.2
  have step (U : Family n k) (_ : U ∈ S.powerset) :
      (2^r * penalty n M r D ^ 2) * (∑ j with g j = U, c j) ≤
        L * Fintype.card (Labels n k l w) := by
    let F := univ.filter fun j => g j = U
    by_cases h : U.card ≤ r / D
    · have empty : ∑ j ∈ F, c j = 0 := sum_eq_zero fun j hj =>
        zero j (by change (g j).card ≤ _; rwa [(mem_filter.mp hj).2])
      rw [show (univ.filter fun j => g j = U) = F from rfl,empty,mul_zero]
      exact Nat.zero_le _
    have b : ∑ j ∈ F, c j ≤ F.card * (L * B n k t ^ U.card) := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro j hj
      rw [← (mem_filter.mp hj).2]
      exact cnt j
    apply (Nat.mul_le_mul_left _ b).trans
    apply le_trans _ (Nat.mul_le_mul_left L (aligned_spread pos hr hn hd hw hp S U a
      (lt_of_not_ge h)))
    change _ ≤ L * (_ * F.card)
    exact le_of_eq (by ring)
  have all := sum_le_sum step
  rw [← mul_sum,sum_fiberwise_of_maps_to (g := g) (fun j _ => mem_powerset.mpr
    ((filter_subset _ _).trans inter_subset_left)),sum_const,card_powerset,Nat.nsmul_eq_mul,
    Nat.mul_assoc (2^r)] at all
  exact Nat.le_of_mul_le_mul_left (all.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) size))) (Nat.two_pow_pos _)

theorem wide_loss (ht : t ≤ k) (pos : 0 < n) (hr : 0 < r) (hn : n ≤ r) (hd : 0 < D)
    (hw : w = width H M D) (hp : WideTests t H p) (hH : 1 ≤ H)
    (pack : ∀ i, IsPacking t (p i)) (size : ∀ i, (p i).card ≤ r) :
    penalty n M r D * (∑ x : Lists n k t w, (univ.filter fun i => failsWide p (r/D) i x).card)
      ≤ Fintype.card (Lists n k t w) * l := by
  let L := Fintype.card (Lists n k t w)
  let bad := fun (i : Labels n k l w) (x : Lists n k t w) => failsWide p (r/D) i.1 x
  let f := fun i : Labels n k l w => paint ht (p i.1) i.2
  let c := fun i j => (univ.filter fun z : Lists n k t w × Lists n k t w =>
    bad i z.1 ∧ bad j z.2 ∧ f i z.1 = f j z.2).card
  have single (i : Labels n k l w) (_ : i ∈ univ) :
      penalty n M r D ^ 2 * (∑ j, c i j) ≤ L*Fintype.card (Labels n k l w) := by
    apply sum_wide pos hr hn hd hw hp _ i.2 (size i.1)
    · intro j
      apply le_trans _ (paint_collisions ht (p i.1) (p j.1) i.2 j.2)
      exact card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2.2⟩
    intro j h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨_,bad,_,eq⟩ := mem_filter.mp hz
    exact bad ⟨_,(filter_subset _ _).trans inter_subset_left,h,j.1,
      paint_overlap ht (pack j.1) eq⟩
  have all := sum_le_sum single
  rw [← mul_sum, sum_const,card_univ,Nat.nsmul_eq_mul] at all
  have cm := second_moment univ bad f
  have support (x : Lists n k t w) : (univ.filter fun i => bad i x).card =
      (univ.filter fun i => failsWide p (r/D) i x).card * Fintype.card (Color n k w) := by
    rw [← card_univ,← card_product]
    apply congrArg Finset.card
    ext i; simp [bad]
  have inequality : penalty n M r D * ∑ x, (univ.filter fun i => bad i x).card ≤
      L * Fintype.card (Labels n k l w) := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ cm).trans
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left L all).trans_eq (by ring)
  simp only [support,← sum_mul,Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc] at inequality
  have wh : 0 < w := hw.symm ▸ width_pos hH hd M
  have cp : 0 < Fintype.card (Color n k w) := by
    rw [Fintype.card_fun,Fintype.card_fin]; exact Nat.pow_pos wh
  exact Nat.le_of_mul_le_mul_right inequality cp

end
end Designs.Sampling
