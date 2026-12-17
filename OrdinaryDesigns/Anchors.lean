module

public import OrdinaryDesigns.SignedDecomposition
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

/-- One common system of signed weights on all levels of the anchor set. -/
structure Anchors (R : Finset (Fin n)) (t : ℕ) (a : Finset (Fin n) → ℤ) : Prop where
  one : a ∅ = 1
  off : ∀ S, ¬S ⊆ R → a S = 0
  marginal : ∀ j ≤ t, ∀ U, moment (fun e : Face n j => a e.val) U =
    (j.choose U.card : ℤ) * a U

theorem scale_moment (v : Face n t → ℤ) (b : ℤ) (S : Finset (Fin n)) :
    moment (fun e => b * v e) S = b * moment v S := by
  rw [moment,moment,mul_sum]

theorem Anchors.next (h : Anchors R t a) (size : t+1+t ≤ R.card) :
    ∃ z : Face n (t+1) → ℤ, (∀ e, z e ≠ 0 → e.val ⊆ R) ∧
      ∀ U, U.card ≤ t → moment z U = ((t+1).choose U.card : ℤ) * a U := by
  let b : Face n t → ℤ := fun e => (↑(t+1) : ℤ) * a e.val
  have m (U : Finset (Fin n)) (le : U.card ≤ t) :
      moment b U = (L (t+1) t U.card : ℤ) * (((t+1).choose U.card : ℤ) * a U) := by
    have eq : L (t+1) t U.card = t+1-U.card := by
      rw [L,← Nat.choose_symm (by omega : t-U.card ≤ t+1-U.card),
        show t+1-U.card-(t-U.card) = 1 by omega,Nat.choose_one_right]
    have z := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq t U.card)
    simp only [Nat.cast_mul] at z
    unfold b
    rw [scale_moment,h.marginal _ le_rfl,eq,← mul_assoc,mul_comm _ (↑(t.choose U.card) : ℤ),
      z,mul_comm _ (↑(t+1-U.card) : ℤ),mul_assoc]
  have div : Integral (t+1) b := fun U lt => ⟨_,m U lt.le⟩
  have inc : On R ∅ 1 b := by
    intro e ne
    exact ⟨by_contra fun out => ne (by simp [b,h.off e.val out]),by simp⟩
  obtain ⟨z,bnd,add⟩ := decompose (by omega : t ≤ t+1) (by simpa) inc div
  refine ⟨z,fun e ne => (bnd e ne).1,?_⟩
  intro U le
  have eq := shadow_moment U le z
  rw [add,m U le] at eq
  have pos : 0 < L (t+1) t U.card := Nat.choose_pos (by omega)
  exact mul_left_cancel₀ (by exact_mod_cast pos.ne') eq.symm

theorem anchors (size : 2*t ≤ R.card) : ∃ a, Anchors R t a := by
  induction t with
  | zero =>
    refine ⟨fun S => if S = ∅ then 1 else 0, rfl,
      fun S h => ite_eq_right (fun e => h (by rw [e]; apply empty_subset)),?_⟩
    intro j le U
    by_cases h : U.card ≤ j
    · have u : U.card = j := by omega
      have eq := moment_self (⟨U,u⟩ : Face n j)
        (fun e => if e.val = ∅ then 1 else 0)
      rw [u,Nat.choose_self,Nat.cast_one,one_mul]
      exact eq
    rw [zero_high _ (by omega),Nat.choose_eq_zero_of_lt (by omega)]
    simp
  | succ t ih =>
    obtain ⟨a,h⟩ := ih (by omega)
    obtain ⟨z,s,m⟩ := h.next (by omega)
    let b := fun U : Finset (Fin n) => if e : U.card = t+1 then z ⟨U,e⟩ else a U
    have old (U) (le : U.card ≤ t) : b U = a U := dite_eq_right (by omega)
    refine ⟨b,(old _ (by simp)).trans h.one,?_,?_⟩
    · intro U no
      unfold b
      split
      · exact by_contra fun ne => no (s _ ne)
      exact h.off _ no
    intro j le U
    by_cases big : j < U.card
    · rw [zero_high _ big,Nat.choose_eq_zero_of_lt big]; simp
    by_cases eq : j = t+1
    · subst j
      have f : (fun e : Face n (t+1) => b e.val) = z := by
        funext e
        exact dite_eq_left e.property
      rw [f]
      by_cases q : U.card = t+1
      · have z' := moment_self (⟨U,q⟩ : Face n (t+1)) z
        rw [q,Nat.choose_self,Nat.cast_one,one_mul]
        exact z'.trans (show b U = z ⟨U,q⟩ from dite_eq_left q).symm
      rw [old U (by omega),m U (by omega)]
    have f : (fun e : Face n j => b e.val) = (fun e => a e.val) := by
      funext e
      exact old _ (by rw [e.property]; omega)
    rw [f,old U (by omega),h.marginal _ (by omega)]

end
end Designs.Signed
