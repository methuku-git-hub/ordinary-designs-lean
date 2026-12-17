module

public import OrdinaryDesigns.RelativeDecomposition
public import OrdinaryDesigns.AnchorExpansion
public import OrdinaryDesigns.LocalChecks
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

def form (f : Word n t M) (v : Face n t → ℤ) := ∑ e, (v e : ZMod M) * f e

theorem form_sub (f : Word n t M) (v w : Face n t → ℤ) :
    form f (v-w) = form f v - form f w := by
  simp [form,sub_mul,sum_sub_distrib]

theorem form_scale (f : Word n t M) (v : Face n t → ℤ) (u : ℕ) :
    form f (fun e => (u:ℤ)*v e) = (u : ZMod M) * form f v := by
  simp [form,mul_assoc,mul_sum]

theorem form_unit (f : Word n t M) (e : Face n t) :
    form f (unitRow e) = f e := by
  simp [form,unitRow]

theorem form_sum {ι : Type} (f : Word n t M) (I : Finset ι) (v : ι → Face n t → ℤ) :
    form f (∑ i ∈ I, v i) = ∑ i ∈ I, form f (v i) := by
  simp only [form,Finset.sum_apply,Int.cast_sum,sum_mul]
  exact sum_comm

theorem form_shadow (f : Word n t M) (z : Face n k → ℤ) :
    form f (shadow t z) = ∑ B, (z B : ZMod M)*pair f (covered t {B}) := by
  simp only [form,shadow,moment,Int.cast_sum,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  have eq : covered t {B} = univ.filter (fun e : Face n t => e.val ⊆ B.val) := by
    ext e; simp [Thin.cover_mem]
  rw [pair,eq,mul_sum,sum_filter]
  apply sum_congr rfl
  intro e _
  split <;> simp

/-- All legal blocks in X are tested, and every row meeting X outside U
and lying in X is available. -/
structure Tested (k : ℕ) (X U : Finset (Fin n)) (A : Family n t) (f : Word n t M) : Prop where
  inc : U ⊆ X
  room : k+t ≤ (X \ U).card
  ready : ∀ e : Face n t, e.val ⊆ X → ¬e.val ⊆ U → e ∈ A
  zero : ∀ B : Face n k, B.val ⊆ X → covered t {B} ⊆ A → pair f (covered t {B}) = 0

theorem Tested.form_zero (h : Tested k X U A f) (hk : t ≤ k) (div : Integral k v)
    (inside : ∀ e, v e ≠ 0 → e.val ⊆ X ∧ e ∈ A) : form f v = 0 := by
  obtain ⟨z,eq,sub⟩ := relative hk h.room h.inc div (fun e b => (inside e b).1)
  rw [← eq,form_shadow]
  apply sum_eq_zero
  intro B _
  by_cases a : z B = 0
  · simp [a]
  obtain ⟨inc,ok⟩ := sub B a
  have b : covered t {B} ⊆ A := by
    intro e m
    have u : e.val ⊆ B.val := by simpa [Thin.cover_mem] using m
    by_cases i : e.val ⊆ U
    · exact (inside _ (ok _ u i)).2
    exact h.ready _ (u.trans inc) i
  rw [h.zero _ inc b,mul_zero]

end
end Designs.Signed
