module

public import OrdinaryDesigns.Process
public import Mathlib.Data.Finset.Prod

public section
namespace Designs
open Finset

variable {n k : ℕ}

/-- Order just the members of A. -/
noncomputable def permutations (A : Family n k) : Finset (History n k) :=
  A.toList.permutations.toFinset

theorem mem_permutations {A : Family n k} {w : History n k} :
    w ∈ permutations A ↔ w.Nodup ∧ w.toFinset = A := by
  have ha : allowed (univ \ A) = A := by
    ext T
    simp [allowed]
  simpa only [orders, ha, permutations] using
    (mem_orders (w := w) (F := univ \ A))

theorem permutations_card (A : Family n k) : (permutations A).card = A.card.factorial := by
  unfold permutations
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
    List.length_permutations, length_toList]

theorem order_length {F : Family n k} {w : History n k} (hw : w ∈ orders F) :
    w.length = (allowed F).card := by
  obtain ⟨nd, eq⟩ := mem_orders.mp hw
  rw [← eq, List.toFinset_card_of_nodup nd]

theorem rank_card {F : Family n k} {w : History n k} (hw : w ∈ orders F) {i : ℕ}
    (hi : i ≤ (allowed F).card) : (H w i).card = i := by
  have nd := (mem_orders.mp hw).1
  have nd' : (w.take i).Nodup := nd.sublist (List.take_sublist _ _)
  rw [H, List.toFinset_card_of_nodup nd', List.length_take_of_le (hi.trans_eq (order_length hw).symm)]

theorem rank_subset {F : Family n k} {w : History n k} (hw : w ∈ orders F) (i : ℕ) :
    H w i ⊆ allowed F := by
  rw [← (mem_orders.mp hw).2]
  intro T ht
  exact List.mem_toFinset.mpr ((List.take_sublist i w).subset (List.mem_toFinset.mp ht))

/-- Exactly |D|! (|A|-|D|)! orderings start with the given set D. -/
theorem prefix_count {F D : Family n k} (sub : D ⊆ allowed F) :
    ((orders F).filter fun w => H w D.card = D).card =
      D.card.factorial * ((allowed F).card - D.card).factorial := by
  let A := allowed F
  have eq : ((orders F).filter fun w => H w D.card = D).card =
      (permutations D ×ˢ permutations (A \ D)).card := by
    symm
    have get {x y : History n k}
        (p : (x,y) ∈ permutations D ×ˢ permutations (A \ D)) : x.length = D.card := by
      obtain ⟨nd, hx⟩ := mem_permutations.mp (mem_product.mp p).1
      rw [← hx, List.toFinset_card_of_nodup nd]
    apply card_bij (fun z _ => z.1 ++ z.2)
    · rintro ⟨x,y⟩ p
      have len := get p
      obtain ⟨hx,hy⟩ := mem_product.mp p
      obtain ⟨nx,ex⟩ := mem_permutations.mp hx
      obtain ⟨ny,ey⟩ := mem_permutations.mp hy
      refine mem_filter.mpr ⟨mem_orders.mpr ⟨List.nodup_append'.mpr ⟨nx,ny,?_⟩, ?_⟩, ?_⟩
      · apply List.disjoint_left.mpr
        intro T ht ht'
        have h1 : T ∈ D := ex ▸ List.mem_toFinset.mpr ht
        have h2 : T ∈ A \ D := ey ▸ List.mem_toFinset.mpr ht'
        exact (mem_sdiff.mp h2).2 h1
      · rw [List.toFinset_append, ex, ey, union_sdiff_of_subset sub]
      · rw [H, ← len, List.take_left]
        exact ex
    · rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' eq
      have l := get hxy
      have l' := get hxy'
      have h1 := congrArg (List.take D.card) eq
      have h2 := congrArg (List.drop D.card) eq
      change x ++ y = x' ++ y' at eq
      change List.take D.card (x ++ y) = List.take D.card (x' ++ y') at h1
      change List.drop D.card (x ++ y) = List.drop D.card (x' ++ y') at h2
      rw [← l, List.take_left, l, ← l', List.take_left] at h1
      rw [← l, List.drop_left, l, ← l', List.drop_left] at h2
      exact Prod.ext h1 h2
    · intro w hw
      obtain ⟨ho, ht⟩ := mem_filter.mp hw
      obtain ⟨nd, he⟩ := mem_orders.mp ho
      have split := List.take_append_drop D.card w
      have hd := List.nodup_append'.mp (show (w.take D.card ++ w.drop D.card).Nodup by
        rw [split]; exact nd)
      refine ⟨(w.take D.card, w.drop D.card), mem_product.mpr
        ⟨mem_permutations.mpr ⟨hd.1,ht⟩, mem_permutations.mpr ⟨hd.2.1,?_⟩⟩, split⟩
      have dj : Disjoint (w.take D.card).toFinset (w.drop D.card).toFinset :=
        disjoint_left.mpr fun _ h h' => List.disjoint_left.mp hd.2.2
          (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
      have rest := union_sdiff_cancel_left dj
      rw [← List.toFinset_append, split, he, show (w.take D.card).toFinset = D from ht] at rest
      exact rest.symm
  rw [eq, card_product, permutations_card, permutations_card, card_sdiff_of_subset sub]

theorem prefix_weight {F D : Family n k} (sub : D ⊆ allowed F) :
    (allowed F).card.choose D.card * ((orders F).filter fun w => H w D.card = D).card =
      (orders F).card := by
  rw [prefix_count sub, orders_card, ← Nat.mul_assoc,
    Nat.choose_mul_factorial_mul_factorial (card_le_card sub)]

end Designs
