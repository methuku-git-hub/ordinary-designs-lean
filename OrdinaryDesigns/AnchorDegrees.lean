module

public import OrdinaryDesigns.AnchorVector
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section

variable {n t k j r : ℕ} {R S U : Finset (Fin n)} {x : Fin n}
  {v : Face n t → ℤ} {a : Finset (Fin n) → ℤ}

theorem Anchors.degrees (h : Anchors R r a) (le : t ≤ r)
    (dis : Disjoint S R) (st : S.card ≤ t) (ut : U.card ≤ t) :
    moment (vector a t S) U =
      (-1 : ℤ)^(S \ U).card * ((t-S.card).choose (t-U.card) : ℤ) * a (U \ S) := by
  induction S using Finset.induction_on generalizing t U with
  | empty =>
    have eq : vector a t ∅ = (fun e : Face n t => a e.val) := by
      funext e; simp [vector]
    rw [eq,h.marginal _ le]
    simp [Nat.choose_symm ut]
  | @insert x S no ih =>
    obtain ⟨out,dj⟩ := disjoint_insert_left.mp dis
    rw [card_insert_of_notMem no] at st ⊢
    cases t with
    | zero => omega
    | succ t =>
      have eq : moment (vector a (t+1) (insert x S)) U =
          moment (vector a t S) (U.erase x) - moment (vector a (t+1) S) U := by
        rw [h.insert_vector out no,← lift_moment _ (h.absent out no)]
        simp [moment,sum_sub_distrib]
      rw [eq,Nat.add_sub_add_right]
      by_cases i : x ∈ U
      · have z : moment (vector a (t+1) S) U = 0 :=
          sum_eq_zero fun e m => h.absent out no e ((mem_filter.mp m).2 i)
        have b : insert x S \ U = S \ U.erase x := by
          ext y
          by_cases m : y = x <;> simp [m,no,i]
        have c : U \ insert x S = U.erase x \ S := by
          ext y
          by_cases m : y = x <;> simp [m]
        rw [z,sub_zero,ih (by omega) dj (by omega) (by rw [card_erase_of_mem i]; omega),
          b,c,card_erase_of_mem i]
        have := card_pos.mpr (show U.Nonempty from ⟨x,i⟩)
        rw [show t-(U.card-1) = t+1-U.card by omega]
      have b : insert x S \ U = insert x (S \ U) := by
        ext y
        by_cases m : y = x <;> simp [m,i]
      have c : U \ insert x S = U \ S := by
        ext y
        by_cases m : y = x <;> simp [m,i]
      rw [erase_eq_of_notMem i,ih le dj (by omega) ut,b,c,
        card_insert_of_notMem (fun m => no (mem_sdiff.mp m).1),
        show t+1-S.card = t-S.card+1 by omega,pow_succ]
      by_cases y : U.card ≤ t
      · rw [ih (by omega) dj (by omega) y,show t+1-U.card = t-U.card+1 by omega,
          Nat.choose_succ_succ,Nat.cast_add]
        ring
      rw [zero_high _ (by omega),show t+1-U.card = 0 by omega]
      simp only [Nat.choose_zero_right,Nat.cast_one]
      ring

theorem Anchors.integral (h : Anchors R r a) (le : t ≤ r)
    (dis : Disjoint S R) (st : S.card ≤ t) :
    Integral k (fun e => (L k t S.card : ℤ) * vector a t S e) := by
  intro U u
  rw [scale_moment,h.degrees le dis st u.le]
  by_cases b : S.card ≤ U.card
  · have eq : L k t S.card * (t-S.card).choose (t-U.card) =
        (k-S.card).choose (U.card-S.card) * L k t U.card := by
      rw [L,L,← Nat.choose_symm (by omega : t-U.card ≤ t-S.card),
        show t-S.card-(t-U.card) = U.card-S.card by omega,
        Nat.choose_mul (by omega : U.card-S.card ≤ t-S.card),
        show k-S.card-(U.card-S.card) = k-U.card by omega,
        show t-S.card-(U.card-S.card) = t-U.card by omega]
    refine ⟨((k-S.card).choose (U.card-S.card) : ℤ) * (-1 : ℤ)^(S \ U).card * a (U \ S),?_⟩
    have v := congrArg (Nat.cast : ℕ → ℤ) eq
    simp only [Nat.cast_mul] at v
    rw [← mul_assoc,← mul_assoc,mul_right_comm _ ((-1 : ℤ)^(S \ U).card),v]
    ring
  rw [Nat.choose_eq_zero_of_lt (by omega : t-S.card < t-U.card)]
  simp

end
end Designs.Signed
