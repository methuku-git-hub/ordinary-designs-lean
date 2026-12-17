module

public import OrdinaryDesigns.WideDraw
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t H M r D w l J m κ : ℕ} {p : Fin l → Family n k}


theorem packing_rank (ht : t ≤ k) {P : Family n k} (hp : IsPacking t P) :
    P.card ≤ n^t := by
  refine le_trans (b := (univ : Family n t).card) ?_
    ((card_univ.trans (face_count n t)).le.trans (Nat.choose_le_pow _ _))
  apply card_le_card_of_injOn (root ht) (fun _ _ => mem_univ _)
  intro X hx Y hy eq
  exact card_le_one.mp ((degree_le_delta P (root ht X)).trans hp)
    _ (mem_filter.mpr ⟨hx,incident ht X⟩)
    _ (mem_filter.mpr ⟨hy,by rw [eq]; exact incident ht Y⟩)

theorem wide_fragments (x : Lists n k t w) (hr : 0 < r) (hd : 2 ≤ D)
    (ok : 8*r*(univ.filter (fun i => failsWide p (r/D) i x)).card ≤ l) :
    Fragments p (seen x) (r/D) := by
  let C := univ.filter fun i => failsWide p (r/D) i x
  let A := univ \ C
  have good (i : Fin l) (h : i ∈ A) :
      ∃ U ⊆ p i, U.card ≤ r/D ∧ ∃ j, p j ⊆ seen x ∪ U :=
    Classical.byContradiction fun bad => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)
  let R (i : Fin l) := if h : i ∈ A then (good i h).choose else ∅
  have size : l - A.card = 0 + C.card := by
    have le := (card_le_univ C).trans_eq (Fintype.card_fin _)
    rw [show A = univ \ C from rfl,card_sdiff_of_subset (subset_univ C),card_univ,
      Fintype.card_fin]
    omega
  refine ⟨A,R,by rw [size]; exact loss_budget hr hd (by simp) ok,?_,?_,?_⟩
  · intro i hi; simp only [R,dite_eq_left hi]; exact (good i hi).choose_spec.1
  · intro i hi; simp only [R,dite_eq_left hi]; exact (good i hi).choose_spec.2.1
  intro i hi; simp only [R,dite_eq_left hi]; exact (good i hi).choose_spec.2.2

theorem first_reduction (ht : t ≤ k) (pos : 0 < n) (tp : 1 ≤ t) (hd : 2 ≤ D)
    (hw : w = width H M D) (hp : WideTests t H p) (hH : 1 ≤ H)
    (hl : 0 < l) (pack : ∀ i, IsPacking t (p i)) :
    n^M * (univ.filter fun x : Lists n k t w => ¬ Fragments p (seen x) (n^t/D)).card ≤
      Fintype.card (Lists n k t w) := by
  let r := n^t
  have hr : 0 < r := Nat.pow_pos pos
  let B := univ.filter fun x : Lists n k t w => ¬ Fragments p (seen x) (r/D)
  let c (x : Lists n k t w) := (univ.filter fun i => failsWide p (r/D) i x).card
  have point (x : Lists n k t w) (hx : x ∈ B) : l ≤ 8*r*D*c x := by
    have ne : ¬8*r*c x ≤ l := fun le => (mem_filter.mp hx).2 (wide_fragments x hr hd le)
    exact (le_of_not_ge ne).trans (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (by omega : 0 < D)))
  have count := sum_le_sum point
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at count
  have all := count.trans (Nat.mul_le_mul_left _ (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
  have est := wide_loss ht pos hr (Nat.le_self_pow (by omega) _) (by omega : 0 < D)
    hw hp hH pack (fun i => packing_rank ht (pack i))
  apply Nat.le_of_mul_le_mul_right _ hl
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul_left _ all).trans
  rw [← Nat.mul_assoc,Nat.mul_comm (n^M)]
  exact est

end
end Designs.Sampling
