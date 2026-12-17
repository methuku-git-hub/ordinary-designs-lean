module

public import OrdinaryDesigns.FaceBudget
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k A m : ℕ} {M : Finset (Finset (Fin n))} {U : Finset (Fin n)}

/-- Adding x completes some exceptional face not contained in U. -/
def closing (M : Finset (Finset (Fin n))) (U : Finset (Fin n)) :=
  univ.filter fun x => x ∉ U ∧ ∃ S ∈ M, S ⊆ insert x U ∧ ¬ S ⊆ U

def Few (t m : ℕ) (M : Finset (Finset (Fin n))) :=
  ∀ U : Finset (Fin n), U.card < t → (closing M U).card ≤ m

theorem owing_bound (few : Few t m M) (G : Family n t) (r : ℕ)
    (size : U.card + r = t) :
    n * degree (owing M G U) U ≤ r*m*n^r := by
  induction r generalizing U with
  | zero =>
    have z : ((owing M G U).filter fun e => U ⊆ e.val) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨h,s⟩ := mem_filter.mp he
      obtain ⟨_,S,_,a,b⟩ := mem_filter.mp h
      exact b (a.trans (eq_of_subset_of_card_le s (by rw [e.property]; omega)).ge)
    simp [degree,z]
  | succ r ih =>
    let V := univ \ U
    let E (x : Fin n) := (owing M G (insert x U)).filter fun e => insert x U ⊆ e.val
    let D (x : Fin n) := G.filter fun e => insert x U ⊆ e.val
    have sub : ((owing M G U).filter fun e => U ⊆ e.val) ⊆
        (V.biUnion E) ∪ ((closing M U).biUnion D) := by
      intro e he
      obtain ⟨h,s⟩ := mem_filter.mp he
      obtain ⟨g,S,hs,a,b⟩ := mem_filter.mp h
      obtain ⟨x,hx,no⟩ := not_subset.mp b
      have ex := insert_subset (a hx) s
      by_cases c : S ⊆ insert x U
      · exact mem_union_right _ (mem_biUnion.mpr ⟨x,
          mem_filter.mpr ⟨mem_univ _,no,S,hs,c,b⟩,mem_filter.mpr ⟨g,ex⟩⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,no⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨g,S,hs,a,c⟩,ex⟩⟩)
    have left : n * (V.biUnion E).card ≤ n * (r*m*n^r) := by
      apply (Nat.mul_le_mul_left n card_biUnion_le).trans
      rw [mul_sum]
      apply (sum_le_sum (g := fun _ => r*m*n^r) (fun x hx => ?_)).trans
      · rw [sum_const,Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _))
      exact ih (U := insert x U) (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2]; omega)
    have right : ((closing M U).biUnion D).card ≤ m * n^r := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (g := fun _ => n^r) (fun x hx => ?_)).trans
      · rw [sum_const,Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (few U (by omega))
      have eq := card_insert_of_notMem (mem_filter.mp hx).2.1
      have up := full_degree_le (k := t) (⟨insert x U,eq⟩ : Face n (U.card+1)) (by omega)
      rw [show t-(U.card+1) = r by omega] at up
      exact (degree_mono (subset_univ G) (insert x U)).trans up
    apply (Nat.mul_le_mul_left n ((card_le_card sub).trans (card_union_le _ _))).trans
    rw [Nat.mul_add]
    exact (Nat.add_le_add left (Nat.mul_le_mul_left _ right)).trans_eq (by ring)

theorem start (hn : 0 < n) (ha : 1 ≤ A) (few : Few t m M) (small : A^t*t*m ≤ n)
    (G : Family n t) : Capacity A M ∅ G (∅ : Family n k) := by
  intro U hu
  have live : Live ∅ U := by simp [Live]
  have z : degree (∅ : Family n k) U = 0 := by simp [degree]
  rw [weight,ite_eq_left live,z,zero_add]
  apply Nat.le_of_mul_le_mul_left _ hn
  let r := t - U.card
  have le : r ≤ t := Nat.sub_le _ _
  calc
    _ = A^r * (n * degree (owing M G U) U) := by unfold r; ring
    _ ≤ A^r * (r*m*n^r) := Nat.mul_le_mul_left _ (owing_bound few G r (by unfold r; omega))
    _ = (A^r*r*m)*n^r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_right ha le) le)).trans small)

end
end Designs.Link
