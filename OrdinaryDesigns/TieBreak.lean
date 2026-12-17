module

public import OrdinaryDesigns.LocalChecks
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

theorem encoding {α : Type} (M : ℕ) [NeZero M] (S : Finset α) :
    ∃ (c : α → ZMod M → ℕ) (b : ℕ), (∀ e, c e 0 = 0) ∧
      (∀ f : α → ZMod M, ∑ e ∈ S, c e (f e) < b) ∧
      ∀ f g : α → ZMod M, (∑ e ∈ S, c e (f e)) = (∑ e ∈ S, c e (g e)) →
        ∀ e ∈ S, f e = g e := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,1,fun _ => rfl,by simp,by simp⟩
  | @insert x S no ih =>
    obtain ⟨c,b,zero,lt,inj⟩ := ih
    let d (e : α) (v : ZMod M) := if e = x then v.val*b else c e v
    let z (f : α → ZMod M) := ∑ e ∈ S, c e (f e)
    have eq (f : α → ZMod M) :
        ∑ e ∈ insert x S, d e (f e) = (f x).val*b + z f := by
      rw [sum_insert no,show d x (f x) = (f x).val*b by simp [d]]
      exact congrArg (_ + ·) (sum_congr rfl fun e he => ite_eq_right
        (show e ≠ x from fun a => no (a ▸ he)))
    have less (f : α → ZMod M) : (f x).val*b + z f < ((f x).val+1)*b := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_lt_add_left (lt f) _
    refine ⟨d,M*b,by intro e; simp [d,zero],?_,?_⟩
    · intro f
      rw [eq]
      exact (less f).trans_le (Nat.mul_le_mul_right _ (ZMod.val_lt _))
    intro f g h
    rw [eq,eq] at h
    have ne (u v : α → ZMod M) (a : (u x).val < (v x).val) :
        (u x).val*b+z u < (v x).val*b+z v :=
      (less u).trans_le ((Nat.mul_le_mul_right b a).trans (Nat.le_add_right _ _))
    have v : (f x).val = (g x).val := le_antisymm
      (le_of_not_gt fun a => (ne g f a).ne h.symm)
      (le_of_not_gt fun a => (ne f g a).ne h)
    rw [v] at h
    intro e he
    rcases mem_insert.mp he with rfl|a
    · exact ZMod.val_injective M v
    exact inj f g (Nat.add_left_cancel h) e a

def digits (n t M : ℕ) [NeZero M] := (encoding M (α := Face n t) univ).choose
def radix (n t M : ℕ) [NeZero M] := (encoding M (α := Face n t) univ).choose_spec.choose
def tie (f : Word n t M) := ∑ e, digits n t M e (f e)

theorem digit_zero (e : Face n t) : digits n t M e 0 = 0 :=
  (encoding M (α := Face n t) univ).choose_spec.choose_spec.1 e

theorem tie_lt (f : Word n t M) : tie f < radix n t M :=
  (encoding M (α := Face n t) univ).choose_spec.choose_spec.2.1 f

theorem tie_inj {f g : Word n t M} (h : tie f = tie g) : f = g := by
  funext e
  exact (encoding M (α := Face n t) univ).choose_spec.choose_spec.2.2 f g h e (mem_univ _)

def supp (f : Word n t M) := univ.filter fun e => f e ≠ 0
def wt (f : Word n t M) := (supp f).card
def score (f : Word n t M) := wt f * radix n t M + tie f

theorem score_lt {f g : Word n t M} (h : wt f < wt g) : score f < score g := by
  have a := Nat.mul_le_mul_right (radix n t M) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at a
  unfold score
  exact (Nat.add_lt_add_left (tie_lt f) _).trans_le (a.trans (Nat.le_add_right _ _))

theorem score_inj {f g : Word n t M} (h : score f = score g) : f = g := by
  have e : wt f = wt g := le_antisymm
    (le_of_not_gt fun a => (score_lt a).ne h.symm)
    (le_of_not_gt fun a => (score_lt a).ne h)
  rw [score,score,e] at h
  exact tie_inj (Nat.add_left_cancel h)

end
end Designs.Fourier
