module

public import OrdinaryDesigns.SecondMoment
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t r D J l : ℕ} {p : Fin l → Family n k} {A : Finset (Fin l)}
  {R : Fin l → Family n k}

/-- The small-test bound suffices once all surviving fragments have rank at most r. -/
def SmallTests (t J r : ℕ) (p : Fin l → Family n k) : Prop :=
  ∀ T : Family n k, T.card ≤ r →
    (J * n ^ d k t) ^ T.card * (univ.filter fun i => T ⊆ p i).card ≤ l

/-- Sum the collision counts for a fixed source, grouping the targets by
their exact intersection with the source. Use (2.1) on the original labels. -/
theorem sum_targets (hr : 0 < r) (hd : 0 < D) (large : (2 * (16 * D)^2)^D ≤ J)
    (spread : SmallTests t J r p) (sub : ∀ i ∈ A, R i ⊆ p i)
    (S : Family n k) (small : S.card ≤ r) (c : Fin l → ℕ) (M : ℕ)
    (cnt : ∀ j ∈ A, c j ≤ M * B n k t ^ (S ∩ R j).card)
    (zero : ∀ j ∈ A, (S ∩ R j).card ≤ r / D → c j = 0) :
    (8*r*D)^2 * (∑ j ∈ A, c j) ≤ M*l := by
  let g := fun j => S ∩ R j
  have step (U : Family n k) (hu : U ∈ S.powerset) :
      (2^r * (8*r*D)^2) * (∑ j ∈ A with g j = U, c j) ≤ M*l := by
    let F := A.filter fun j => g j = U
    by_cases h : U.card ≤ r / D
    · have empty : ∑ j ∈ F, c j = 0 := sum_eq_zero fun j hj =>
        zero j (mem_filter.mp hj).1 (by change (g j).card ≤ _; rwa [(mem_filter.mp hj).2])
      rw [show (A.filter fun j => g j = U) = F from rfl,empty,mul_zero]
      exact Nat.zero_le _
    have b : ∑ j ∈ F, c j ≤ F.card * (M * B n k t ^ U.card) := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro j hj
      obtain ⟨hj,eq⟩ := mem_filter.mp hj
      rw [← eq]
      exact cnt j hj
    have s : F ⊆ univ.filter fun j => U ⊆ p j := by
      intro j hj
      obtain ⟨hj,eq⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,eq ▸ (inter_subset_right.trans (sub j hj) : g j ⊆ p j)⟩
    apply (Nat.mul_le_mul_left _ b).trans
    calc
      _ = M * ((2^r * (8*r*D)^2 * B n k t ^ U.card) * F.card) := by ring
      _ ≤ M * ((J*n^d k t)^U.card * (univ.filter fun j => U ⊆ p j).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (spread_factor hr hd large (lt_of_not_ge h))
          (card_le_card s))
      _ ≤ _ := Nat.mul_le_mul_left _ (spread U ((card_le_card (mem_powerset.mp hu)).trans small))
  have all := sum_le_sum step
  rw [← mul_sum, sum_fiberwise_of_maps_to (g := g)
    (fun _ _ => mem_powerset.mpr inter_subset_left), sum_const,card_powerset,
    Nat.nsmul_eq_mul,Nat.mul_assoc (2^r)] at all
  exact Nat.le_of_mul_le_mul_left (all.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) small))) (Nat.two_pow_pos _)

/-- A label is discarded only if every target leaves a large fragment. -/
def lost (A : Finset (Fin l)) (R : Fin l → Family n k) (r D : ℕ)
    (i : Fin l) (x : Column n k t) : Prop :=
  ¬∃ j ∈ A, (R i ∩ R j).card ≤ r / D ∧ R j ⊆ seen x ∪ (R i ∩ R j)

theorem mean_loss (ht : t ≤ k) (hr : 0 < r) (hd : 0 < D)
    (large : (2 * (16 * D)^2)^D ≤ J)
    (spread : SmallTests t J r p) (pack : ∀ i, IsPacking t (p i))
    (sub : ∀ i ∈ A, R i ⊆ p i) (small : ∀ i ∈ A, (R i).card ≤ r) :
    8*r*D * (∑ x : Column n k t, (A.filter fun i => lost A R r D i x).card) ≤
      Fintype.card (Column n k t) * l := by
  let M := Fintype.card (Column n k t)
  let f := fun i => overlay ht (R i)
  let c := fun i j => (univ.filter fun z : Column n k t × Column n k t =>
    lost A R r D i z.1 ∧ lost A R r D j z.2 ∧ f i z.1 = f j z.2).card
  have single (i : Fin l) (hi : i ∈ A) :
      (8*r*D)^2 * (∑ j ∈ A, c i j) ≤ M*l := by
    refine sum_targets hr hd large spread sub (R i) (small i hi) _ _ ?_ ?_
    · intro j _
      refine le_trans ?_ (collisions ht (R i) (R j))
      unfold c
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2.2⟩
    intro j hj h
    have jp : IsPacking t (R j) :=
      Finset.sup_le fun e _ => (degree_mono (sub j hj) _).trans
        ((degree_le_delta (p j) e).trans (pack j))
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨_,bad,_,eq⟩ := mem_filter.mp hz
    exact bad ⟨j,hj,h,overlap (S := R i) (x := z.1) (y := z.2) ht jp eq⟩
  have all := sum_le_sum single
  rw [← mul_sum, sum_const, Nat.nsmul_eq_mul] at all
  have al : A.card ≤ l := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have cm := second_moment A (lost A R r D) f
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  rw [mul_pow (8*r*D)]
  apply (Nat.mul_le_mul_left _ cm).trans
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left M (all.trans (Nat.mul_le_mul_right _ al))).trans_eq
    (by change M * (l * (M*l)) = (M*l)^2; ring)

end
end Designs.Sampling
