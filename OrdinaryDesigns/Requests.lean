module

public import OrdinaryDesigns.RowDraw
public import OrdinaryDesigns.Induction
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace Designs
open Finset
open scoped Classical
noncomputable section

namespace Request

variable {n k t A m L R κ M : ℕ} {V W : Family n t} {F Q : Family n k}

theorem fail_count (hk : t < k) (hn : 2*k ≤ n) (ha : A ≤ n) (pos : 1 ≤ A)
    (big : 2*R*cost k ≤ A) (hf : ∀ e ∈ V, 2*R*degree F e.val ≤ B n k t)
    (small : 2*A^t * delta (t-1) V ≤ n) (sub : W ⊆ V) :
    R^m * (fail A m V W F).card ≤ W.card * Fintype.card (Lists n k t m) := by
  induction W using Finset.induction_on with
  | empty =>
    have first (x : Lists n k t m) : State A V ∅ F x ∅ := by
      refine ⟨disjoint_empty_left _,empty_subset _,by simp [IsPacking],
        fun f _ => by simp [degree],?_⟩
      rw [sdiff_empty]
      exact start pos (Subset.refl _) small
    have eq : fail A m V ∅ F = ∅ := eq_empty_of_forall_notMem fun x h =>
      (mem_filter.mp h).2 ⟨∅,first x⟩
    simp [eq]
  | @insert e W ew ih =>
    obtain ⟨ev,sub⟩ := insert_subset_iff.mp sub
    have prev := ih sub
    have next := first_failure (m := m) hk hn ha big (hf e ev) ev ew
    let Z := fail A m V (insert e W) F
    let Y := fail A m V W F
    have cover : Z ⊆ (Z \ Y) ∪ Y :=
      fun _ hz => mem_union.mpr (or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨hz,h⟩)
    apply (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans
    rw [Nat.mul_add,card_insert_of_notMem ew,Nat.succ_mul,Nat.add_comm (W.card * _)]
    exact Nat.add_le_add next prev

theorem covered_budget (ht : 1 ≤ t) (hk : t < k) (big : L*(d k t+1) ≤ A)
    (cap : Budget A V W Q) : L * delta (t-1) (covered t Q) ≤ n := by
  have bound : A * delta (t-1) Q ≤ n := by
    by_cases h : A = 0
    · simp [h]
    have hp := Nat.pos_of_ne_zero h
    rw [Nat.mul_comm,← Nat.le_div_iff_mul_le hp]
    apply Finset.sup_le
    intro U _
    have b := cap U.val (by rw [U.property]; omega)
    rw [U.property,show t-(t-1) = 1 by omega,pow_one,pow_one] at b
    rw [Nat.le_div_iff_mul_le hp,Nat.mul_comm]
    exact (Nat.mul_le_mul_left A (Nat.le_add_left _ _)).trans b
  apply (Nat.mul_le_mul_left L (covered_delta ht hk.le Q)).trans
  rw [Nat.mul_comm (delta (t-1) Q),← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ big).trans bound

theorem requests_at (hk : t < k) (ht : 1 ≤ t) (hn : 2*k ≤ n)
    (ha : A ≤ n) (pos : 1 ≤ A) (big : 2*R*cost k ≤ A) (hf : ∀ e ∈ V, 2*R*degree F e.val ≤ B n k t)
    (small : 2*A^t * delta (t-1) V ≤ n) (sub : W ⊆ V) (room : L*(d k t+1) ≤ A)
    (rate : R = 2^(κ*(M+t))) : Residual.Reliable t κ M (Residual.Serve L V W F) := by
  intro m size
  have b := fail_count (m := m) hk hn ha pos big hf small sub
  have power : n^M * n^t ≤ R^m := by
    rw [rate,← pow_add,← pow_mul]
    have z := Nat.pow_le_pow_left size (M+t)
    rw [← pow_mul,Nat.mul_assoc,Nat.mul_comm m,← Nat.mul_assoc] at z
    exact z
  have card : W.card ≤ n^t :=
    (card_le_univ _).trans ((face_count n t).le.trans (Nat.choose_le_pow _ _))
  have prob : n^M * (fail A m V W F).card ≤ Fintype.card (Lists n k t m) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t) (by omega : 0 < n))
    rw [← Nat.mul_assoc,Nat.mul_comm (n^t)]
    exact ((Nat.mul_le_mul_right _ power).trans b).trans (Nat.mul_le_mul_right _ card)
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) prob
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨Q,s⟩
  exact (mem_filter.mp hx).2 ⟨Q,s.clean,s.present.trans (available_mono x (subset_univ _)),
    s.pack,s.root,covered_budget ht hk room s.cap⟩

end Request

open Request in
/-- Sparse requests are served unconditionally, including at strength one. -/
theorem sparse_requests : Residual.SparseRequests := by
  intro k t κ M L hk ht _ _ _
  let R := 2^(κ*(M+t))
  let A := 2*R*cost k + L*(d k t+1) + 1
  let C := 2*A^t + 2*R + 1
  refine ⟨C,by unfold C; omega,2*k+A,?_⟩
  intro n hn V hv W sub F hf
  have small := (Nat.mul_le_mul_right (delta (t-1) V)
    (show 2*A^t ≤ C by unfold C; omega)).trans hv
  have f := (Nat.mul_le_mul_right (delta t F)
    (show 2*R ≤ C by unfold C; omega)).trans hf
  exact requests_at hk ht (by omega) (by omega) (by unfold A; omega)
    (by unfold A; omega) (fun e _ => (Nat.mul_le_mul_left _ (degree_le_delta F e)).trans f)
    small sub (by unfold A; omega) rfl

theorem prescribing_of_unit_near_checks (unit : Residual.UnitRows)
    (near : Residual.NearPacking) (checks : SparseChecks) : Prescribing :=
  prescribing_of_unit_near_requests_checks unit near sparse_requests checks

end
end Designs
