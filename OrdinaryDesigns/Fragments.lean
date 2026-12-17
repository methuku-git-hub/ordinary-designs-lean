module

public import OrdinaryDesigns.Retry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t m D r l a J : ℕ} {p : Fin l → Family n k} {G : Family n k}

/-- Every active position retains a subset of its own packing. Adding that
subset to G would complete some original packing, possibly at a different
position. This lets us keep using (2.1) without changing its coefficient. -/
def Fragments (p : Fin l → Family n k) (G : Family n k) (r : ℕ) : Prop :=
  ∃ A : Finset (Fin l), ∃ R : Fin l → Family n k,
    2*(r+1)*(l-A.card) ≤ l ∧ (∀ i ∈ A, R i ⊆ p i) ∧ (∀ i ∈ A, (R i).card ≤ r) ∧
    ∀ i ∈ A, ∃ j, p j ⊆ G ∪ R i

theorem Fragments.mono (frag : Fragments p G r) (H : Family n k) :
    Fragments p (G ∪ H) r := by
  obtain ⟨A,R,b,u,s,done⟩ := frag
  refine ⟨A,R,b,u,s,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := done i hi
  exact ⟨j,hj.trans (union_subset_union subset_union_left (Subset.refl _))⟩

theorem Fragments.zero (hl : 0 < l) (frag : Fragments p G 0) :
    (misses p G t m).card = 0 := by
  obtain ⟨A,R,b,_,s,done⟩ := frag
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j,hj⟩ := done i hi
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (s i hi)),union_empty] at hj
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun _ hy =>
    (mem_filter.mp hy).2 ⟨j,hj.trans subset_union_left⟩

theorem advance {A : Finset (Fin l)} {R : Fin l → Family n k} (x : Column n k t)
    (hr : 0 < r) (hd : 2 ≤ D)
    (b : 2*(r+1)*(l-A.card) ≤ l) (sub : ∀ i ∈ A, R i ⊆ p i)
    (done : ∀ i ∈ A, ∃ j, p j ⊆ G ∪ R i)
    (ok : 8*r*(A.filter fun i => lost A R r D i x).card ≤ l) :
    Fragments p (G ∪ seen x) (r/D) := by
  let C := A.filter fun i => lost A R r D i x
  let Q := A \ C
  have target (i : Fin l) (hi : i ∈ Q) :
      ∃ j ∈ A, (R i ∩ R j).card ≤ r / D ∧ R j ⊆ seen x ∪ (R i ∩ R j) :=
    Classical.byContradiction fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  let W (i : Fin l) := if h : i ∈ Q then R i ∩ R (target i h).choose else ∅
  have num : l-Q.card = (l-A.card) + C.card := by
    have al := (card_le_univ A).trans_eq (Fintype.card_fin _)
    have subc : C ⊆ A := filter_subset _ _
    have cl := card_le_card subc
    rw [show Q = A \ C from rfl, card_sdiff_of_subset subc]
    omega
  refine ⟨Q,W,num.symm ▸ loss_budget hr hd b ok,?_,?_,?_⟩
  · intro i hi
    unfold W
    rw [dite_eq_left hi]
    exact inter_subset_left.trans (sub i (mem_sdiff.mp hi).1)
  · intro i hi
    unfold W
    rw [dite_eq_left hi]
    exact (target i hi).choose_spec.2.1
  intro i hi
  obtain ⟨j,hj⟩ := done _ (target i hi).choose_spec.1
  unfold W
  rw [dite_eq_left hi,union_assoc]
  exact ⟨j,hj.trans (union_subset_union (Subset.refl _) (target i hi).choose_spec.2.2)⟩

theorem decay (ht : t ≤ k) (hl : 0 < l) (hd : D = 2*a) (ha : 1 ≤ a)
    (large : (2 * (16 * D)^2)^D ≤ J)
    (spread : SmallTests t J r p) (pack : ∀ i, IsPacking t (p i)) (frag : Fragments p G r) :
    a^m * (misses p G t m).card ≤ r * Fintype.card (Lists n k t m) := by
  induction m generalizing G r with
  | zero =>
    by_cases hr : r = 0
    · subst r
      rw [frag.zero hl,mul_zero,zero_mul]
    rw [pow_zero,one_mul]
    exact (card_le_univ _).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr))
  | succ m ih =>
    by_cases hr : r = 0
    · subst r
      rw [frag.zero hl,mul_zero,zero_mul]
    have pos := Nat.pos_of_ne_zero hr
    obtain ⟨A,R,b,u,s,done⟩ := frag
    let c := fun x : Column n k t => (A.filter fun i => lost A R r D i x).card
    let next := fun x => if 8*r*c x ≤ l then r/D else r
    have bound (x : Column n k t) (_ : x ∈ (univ : Finset (Column n k t))) :
        a^m * (misses p (G ∪ seen x) t m).card ≤ next x * Fintype.card (Lists n k t m) := by
      have lower : next x ≤ r := by
        unfold next
        split
        · exact Nat.div_le_self _ _
        exact le_rfl
      apply ih (fun T hT => spread T (hT.trans lower))
      unfold next
      split
      · rename_i ok
        exact advance x pos (by omega) b u done ok
      exact Fragments.mono ⟨A,R,b,u,s,done⟩ _
    have sum := sum_le_sum bound
    rw [← mul_sum, ← sum_mul] at sum
    have exp : a * (∑ x, next x) ≤ r * Fintype.card (Column n k t) :=
      expected_rank hd hl c (mean_loss ht pos (by omega) large spread pack u s)
    rw [pow_succ', Nat.mul_assoc]
    apply (Nat.mul_le_mul_left a ((Nat.mul_le_mul_left _ (first_column p G)).trans sum)).trans
    rw [← Nat.mul_assoc,← Fintype.card_congr (appendLists n k t m 1), Fintype.card_prod,
      Nat.mul_comm (Fintype.card (Lists n k t m)),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ exp

end
end Designs.Sampling
