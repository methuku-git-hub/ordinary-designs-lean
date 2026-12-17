module

public import OrdinaryDesigns.ReplaceRows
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

open Fourier
variable {M : ℕ} {X : Finset (Fin n)} {A : Family n t} {f : Word n t M}
  {z : Face n k → ℤ} {e : Face n t}

variable {p : Face n t → Option (Face n k)}

/-- One choice of all coefficients. Both the anchors and the replacement
function are fixed before the row to be checked is specified. -/
def project (R : Finset (Fin n)) (a : Finset (Fin n) → ℤ)
    (p : Face n t → Option (Face n k)) (f : Word n t M) (S : Finset (Fin n)) :=
  let u := form (paint p f) (vector a t S)
  if Disjoint S R ∧ (L k t S.card : ZMod M)*u = 0 then u else 0

theorem project_killed (R : Finset (Fin n)) (a : Finset (Fin n) → ℤ)
    (p : Face n t → Option (Face n k)) (f : Word n t M) (S : Finset (Fin n)) :
    (L k t S.card : ZMod M)*project R a p f S = 0 := by
  unfold project
  dsimp only
  split
  · exact ‹_ ∧ _›.2
  exact mul_zero _

theorem Tested.recover (test : Tested k X U A f) (hk : t ≤ k)
    (anchor : Anchors R t a) (free : Disjoint e.val R) (none : p e = .none)
    (ok : ∀ y : Face n t, y.val ⊆ R ∪ e.val → usable U A p y) :
    f e = ∑ S ∈ e.val.powerset.erase e.val, project R a p f S := by
  have same (S) (inc : S ⊆ e.val) (y) (h : vector a t S y ≠ 0) :
      usable U A p y := ok y ((anchor.inside h).trans
        (union_subset_union (Subset.refl _) inc))
  have top := test.replace hk (anchor.top le_rfl e free k) (same e.val (Subset.refl _))
  rw [← anchor.recover e free,form_sub,form_unit,paint_none none,form_sum] at top
  rw [sub_eq_zero.mp top]
  apply sum_congr rfl
  intro S m
  have sub := mem_powerset.mp (mem_of_mem_erase m)
  have dj := free.mono_left sub
  have le := (card_le_card sub).trans e.property.le
  have killed := test.replace hk (anchor.integral le_rfl dj le)
    (fun y b => same S sub y (right_ne_zero_of_mul b))
  rw [form_scale] at killed
  unfold project
  exact (ite_eq_left ⟨dj,killed⟩).symm

theorem project_witness (anchor : Anchors R t a) (p : Face n t → Option (Face n k))
    (f : Word n t M) (m : project R a p f S ≠ 0) :
    Disjoint S R ∧ ∃ y : Face n t, y.val ⊆ R ∪ S ∧ paint p f y ≠ 0 := by
  unfold project at m
  dsimp only at m
  split at m
  · obtain ⟨y,_,b⟩ := exists_ne_zero_of_sum_ne_zero m
    have ne : vector a t S y ≠ 0 := fun z => b (by rw [z,Int.cast_zero,zero_mul])
    exact ⟨‹_ ∧ _›.1,y,anchor.inside ne,right_ne_zero_of_mul b⟩
  contradiction

end
end Designs.Signed
