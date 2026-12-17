module

public import OrdinaryDesigns.TransversalAvoidance
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section

variable {r d : ℕ}


theorem count_tests (hp : 0 < r^d) (F T : Finset (Block r d)) (s : Sparse F) :
    (tables F T).card * (r.descFactorial T.card)^d ≤
      2^T.card * (tables F ∅).card := by
  induction T using Finset.induction_on generalizing F with
  | empty => simp
  | @insert e T fresh ih =>
    rw [card_insert_of_notMem fresh,Nat.descFactorial_succ,mul_pow,← Nat.mul_assoc,pow_succ]
    have a := switching F T e fresh
    have b := ih (remote F e) (s.subset (filter_subset _ _))
    apply ((Nat.mul_le_mul_right _ a).trans b).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (remote_price hp F s e)

theorem power_factorial (r : ℕ) : r^r ≤ 4^r*r.factorial := by
  have h : r^r ≤ (2*r).descFactorial r :=
    (Nat.pow_le_pow_left (by omega : r ≤ 2*r+1-r) _).trans (Nat.pow_sub_le_descFactorial _ _)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_comm] at h
  apply h.trans
  apply Nat.mul_le_mul_right
  apply (Nat.choose_le_two_pow _ _).trans
  rw [pow_mul]; exact le_rfl

theorem power_bound {l : ℕ} (hl : l ≤ r) : r^l ≤ 16^l * r.descFactorial l := by
  by_cases le : 2*l ≤ r
  · apply le_trans (Nat.pow_le_pow_left (by omega : r ≤ 16*(r+1-l)) l)
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial r l)
  have hr : 0 < r := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := r-l) hr)
  rw [← pow_add,Nat.sub_add_cancel hl]
  apply (power_factorial r).trans
  rw [← Nat.factorial_mul_descFactorial hl]
  have a : 4^r ≤ 16^l := (Nat.pow_le_pow_right (by decide : 0 < 4)
    (show r ≤ 2*l by omega)).trans_eq (by rw [pow_mul]; rfl)
  have b : (r-l).factorial ≤ r^(r-l) := by
    rw [← Nat.descFactorial_self]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  exact (Nat.mul_le_mul a (Nat.mul_le_mul_right _ b)).trans_eq (by ring)

theorem at_most {F T : Finset (Block r d)} (ok : (tables F T).Nonempty) : T.card ≤ r := by
  obtain ⟨A,hA⟩ := ok
  have hit := (mem_filter.mp hA).2.2
  apply le_trans _ (le_of_eq (Fintype.card_fin r))
  rw [← card_univ]
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  intro e he f hf eq
  exact Classical.byContradiction fun ne => separate (hit _ he) (hit _ hf) ne (Or.inl eq)

/-- Uniform distribution on the permitted transversal partitions.
The loss per test is independent of the class size. -/
theorem spread (hp : 0 < r^d) (F T : Finset (Block r d)) (s : Sparse F) :
    (r^d)^T.card * (tables F T).card ≤ (2*16^d)^T.card * (tables F ∅).card := by
  rcases eq_empty_or_nonempty (tables F T) with empty | ok
  · rw [empty,card_empty,mul_zero]; exact Nat.zero_le _
  have factor : (r^d)^T.card ≤ (16^d)^T.card * (r.descFactorial T.card)^d := by
    rw [← pow_mul,Nat.mul_comm d,pow_mul,← pow_mul 16,Nat.mul_comm d,pow_mul]
    exact Nat.pow_le_pow_left (power_bound (at_most ok)) d |>.trans_eq (mul_pow _ _ _)
  apply (Nat.mul_le_mul_right _ factor).trans
  rw [Nat.mul_assoc,Nat.mul_comm ((r.descFactorial T.card)^d)]
  apply (Nat.mul_le_mul_left _ (count_tests hp F T s)).trans_eq
  rw [mul_pow 2,← Nat.mul_assoc,Nat.mul_comm _ (2^T.card)]

end
end Designs.Transversal
