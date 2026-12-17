module

public import OrdinaryDesigns.Greedy
public import OrdinaryDesigns.Overlay
public import OrdinaryDesigns.Branching
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section

variable {n k t A r C : ℕ} {P V W : Family n t} {F Q : Family n k} {e : Face n t}


/-- Except for the requested row, all rows of this block may be taken
from the reserve. -/
def Through (P : Family n t) (e : Face n t) (B : Face n k) :=
  e.val ⊆ B.val ∧ ∀ f : Face n t, f.val ⊆ B.val → f = e ∨ f ∈ P

def options (P : Family n t) (F : Family n k) (e : Face n t) :=
  univ.filter fun B : Candidate k e => B.val ∉ F ∧ Through P e B.val

def Many (C : ℕ) (P : Family n t) (F : Family n k) (e : Face n t) :=
  n^d k t ≤ C * (options P F e).card

def fanout (n k t C : ℕ) := n^d k t / (4*C) + 1
def capacity (k C : ℕ) := 4*C*cost k

theorem fanout_bounds (k n t : ℕ) (hc : 1 ≤ C) :
    n^d k t ≤ 4*C * fanout n k t C ∧
    cost k * B n k t ≤ capacity k C * fanout n k t C := by
  have up : n^d k t ≤ 4*C * fanout n k t C := by
    rw [Nat.mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by omega : 0 < 4*C)).mp (Nat.lt_succ_self _)).le
  refine ⟨up,?_⟩
  have bd : B n k t ≤ n^d k t :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  apply (Nat.mul_le_mul_left _ (bd.trans up)).trans_eq
  unfold capacity; ring

theorem branches (hk : t < k) (hc : 1 ≤ C) (big : 4*C ≤ n) (h : Many C P F e) :
    2*fanout n k t C ≤ (options P F e).card := by
  have large : 4*C ≤ n^d k t := big.trans (Nat.le_self_pow (by unfold d; omega) _)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*C)
  rw [← Nat.mul_assoc, show 2*C*2 = 4*C by ring,fanout,Nat.mul_succ]
  have low := Nat.mul_div_le (n^d k t) (4*C)
  rw [Nat.mul_assoc 2]
  unfold Many at h
  omega

theorem capacity_pos (hk : t < k) (hc : 1 ≤ C) : 1 ≤ capacity k C := by
  unfold capacity cost
  exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (by omega))

theorem choose_options (hk : t < k) (hn : 2*k ≤ n) (ha : A ≤ n) (ap : 1 ≤ A)
    (rich : 2*r ≤ (options P F e).card) (room : cost k * B n k t ≤ A*r)
    (cap : Budget A V (V \ W) Q) :
    ∃ M : Family n k, M.card = r ∧ ∀ B ∈ M,
      Through P e B ∧ ∃ b : Candidate k e, b.val = B ∧ b ∉ bad A V (V \ W) Q F e := by
  let U := univ.filter fun T : Candidate k e => ¬ Safe A V (V \ W) Q e T.val
  have small : U.card ≤ r := Nat.le_of_mul_le_mul_left
    ((unsafe_count hk hn ha cap e).trans room) ap
  have enough : r ≤ (options P F e \ U).card :=
    (show r ≤ (options P F e).card - U.card by omega).trans (le_card_sdiff _ _)
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq enough
  refine ⟨S.image Subtype.val,(card_image_of_injective _ Subtype.val_injective).trans size,?_⟩
  intro B hb
  obtain ⟨b,mem,rfl⟩ := mem_image.mp hb
  obtain ⟨op,yes⟩ := mem_sdiff.mp (sub mem)
  obtain ⟨_,clean,ok⟩ := mem_filter.mp op
  refine ⟨ok,b,rfl,?_⟩
  intro miss
  exact yes (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp miss).2.resolve_left clean⟩)

end
end Designs.Extension
