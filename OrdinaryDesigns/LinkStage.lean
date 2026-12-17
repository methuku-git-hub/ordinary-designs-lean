module

public import OrdinaryDesigns.LinkTrials
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k A m C D κ p : ℕ} {G : Family n t} {M H : Finset (Finset (Fin n))}
  {F : Family n k}

theorem face_count_bound (ht : t ≤ n) (faces : ∀ S ∈ M, S.Nonempty ∧ S.card < t) :
    M.card ≤ n^(t+1) := by
  have sub : M ⊆ (range t).biUnion fun j => powersetCard j (univ : Finset (Fin n)) := by
    intro S h
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (faces S h).2,
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply (sum_le_sum (g := fun _ => n^t) (fun j hj => ?_)).trans
  · rw [sum_const,Nat.nsmul_eq_mul,card_range,pow_succ,Nat.mul_comm t]
    exact Nat.mul_le_mul_left _ ht
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  have := mem_range.mp hj
  exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem fail_bound (h : Ready A C D κ p M G F) (sz : n ≤ 2^(κ*m)) (sub : H ⊆ M) :
    n^p * (fail A m M H G F).card ≤ H.card * Fintype.card (Lists n k t m) := by
  have hk := h.hk
  have ht := h.ht
  have hn := h.hn
  induction H using Finset.induction_on with
  | empty =>
    obtain ⟨a,few,_,small⟩ := h.few
    have first (x : Lists n k t m) : State A M ∅ G F x ∅ := by
      refine ⟨empty_subset _,empty_subset _,by simp [IsPacking],by simp [Live],?_⟩
      exact start (by omega) h.pos few small _
    have z : fail A m M ∅ G F = ∅ := eq_empty_of_forall_notMem fun x hx =>
      (mem_filter.mp hx).2 ⟨∅,first x⟩
    simp [z]
  | @insert S H out ih =>
    obtain ⟨hs,inc⟩ := insert_subset_iff.mp sub
    have small := (h.faces S hs).2
    have new := first_loss (r := t-S.card) (l := k-S.card) h sz inc hs (by omega) (by omega)
    let E := fail A m M (insert S H) G F
    let Z := fail A m M H G F
    have cover : E ⊆ E \ Z ∪ Z :=
      fun _ hx => mem_union.mpr (or_iff_not_imp_right.mpr fun a => mem_sdiff.mpr ⟨hx,a⟩)
    apply (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans
    rw [Nat.mul_add,card_insert_of_notMem out,Nat.succ_mul,Nat.add_comm (H.card * _)]
    exact Nat.add_le_add new (ih inc)

/-- Every exceptional face has been processed. An ordinary row now avoids
every exceptional face and lies in the remaining dense complex. -/
def Cleared (C : ℕ) (M : Finset (Finset (Fin n))) (G : Family n t) (F X : Family n k) :=
  ∃ W ⊆ G, Dense C W ∧ Partial (loadOf G) (loadOf W) F X ∧ ∀ e ∈ W, Live M e.val

theorem clear (h : Ready A C D κ (p+(t+1)) M G F) : Reliable t κ p (Cleared C M G F) := by
  intro m sz
  have hk := h.hk
  have hn := h.hn
  have count := face_count_bound (by omega) h.faces
  have b := (fail_bound h sz (Subset.refl _)).trans (Nat.mul_le_mul_right _ count)
  rw [pow_add,Nat.mul_comm (n^p),Nat.mul_assoc] at b
  have prob := Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by omega : 0 < n))
  apply le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) prob
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨Q,st⟩
  obtain ⟨a,few,sm,_⟩ := h.few
  have dense := density h.ht hk.le h.dense few sm h.room (Subset.refl _)
    (fun S s => (h.faces S s).1) st.surv st.cap
  have sub : Q ⊆ seen x := st.use.trans (Request.available_mono x (subset_univ _))
  exact (mem_filter.mp hx).2 ⟨_,sdiff_subset,dense,Repair.partial_pack st.legalQ sub st.pack,st.surv⟩

end
end Designs.Link
