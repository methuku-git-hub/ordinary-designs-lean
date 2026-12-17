module

public import OrdinaryDesigns.SignedPairing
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

def correction (p : Face n t → Option (Face n k)) (v : Face n t → ℤ) (B : Face n k) :=
  ∑ y with p y = some B, v y

def paint (p : Face n t → Option (Face n k)) (f : Word n t M) (y : Face n t) :=
  f y - ∑ B : Face n k with p y = some B, pair f (covered t {B})

def usable (U : Finset (Fin n)) (A : Family n t) (p : Face n t → Option (Face n k))
    (y : Face n t) : Prop :=
  (p y = none ∧ y.val ⊆ U ∧ y ∈ A) ∨
    ∃ B, p y = some B ∧ B.val ⊆ U ∧ y.val ⊆ B.val ∧ (covered t {B}).erase y ⊆ A

theorem paint_none (h : p e = none) (f : Word n t M) : paint p f e = f e := by
  simp [paint,h]

theorem paint_some {B : Face n k} (h : p e = some B) (inc : e.val ⊆ B.val)
    (f : Word n t M) : paint p f e = -pair f ((covered t {B}).erase e) := by
  have i : e ∈ covered t {B} := Thin.cover_mem.mpr ⟨B,mem_singleton_self _,inc⟩
  have b : univ.filter (fun C : Face n k => p e = some C) = {B} := by
    ext C; simp [h,eq_comm]
  rw [paint,b,sum_singleton,pair,← add_sum_erase _ f i,pair]
  simp

theorem replace_form (p : Face n t → Option (Face n k)) (f : Word n t M)
    (v : Face n t → ℤ) :
    form (paint p f) v = form f (v-shadow t (correction p v)) := by
  rw [form_sub,form_shadow]
  simp only [form,paint,mul_sub,sum_sub_distrib,correction,Int.cast_sum,sum_mul,mul_sum]
  congr 1
  simp only [sum_filter]
  exact sum_comm

theorem outside_correction (ok : ∀ y, v y ≠ 0 → usable U A p y)
    (outside : ¬(e.val ⊆ U ∧ e ∈ A)) : shadow t (correction p v) e = v e := by
  have eq (B : Face n k) (sub : e.val ⊆ B.val) :
      correction p v B = if p e = some B then v e else 0 := by
    rw [correction,sum_filter,sum_eq_single_of_mem e (mem_univ _)]
    intro y _ ne
    by_cases a : p y = some B
    · rw [ite_eq_left a]
      by_contra b
      rcases ok y b with ⟨h,_,_⟩|⟨C,h,i,_,l⟩
      · simp [a] at h
      rw [a] at h
      cases Option.some.inj h
      exact outside ⟨sub.trans i,l (mem_erase.mpr ⟨ne.symm,
        Thin.cover_mem.mpr ⟨B,mem_singleton_self _,sub⟩⟩)⟩
    rw [ite_eq_right a]
  rw [shadow,moment,sum_congr rfl (fun B m => eq B (mem_filter.mp m).2)]
  by_cases b : v e = 0
  · simp [b]
  rcases ok e b with ⟨_,i,j⟩|⟨B,h,_,s,_⟩
  · exact False.elim (outside ⟨i,j⟩)
  simp [h,s]

theorem Tested.replace (h : Tested k X U A f) (hk : t ≤ k) (div : Integral k v)
    (ok : ∀ y, v y ≠ 0 → usable U A p y) : form (paint p f) v = 0 := by
  rw [replace_form]
  apply h.form_zero hk (div.sub (shadow_integral _ _))
  intro y m
  have b : y.val ⊆ U ∧ y ∈ A := by_contra fun no =>
    m (sub_eq_zero.mpr (outside_correction ok no).symm)
  exact ⟨b.1.trans h.inc,b.2⟩

end
end Designs.Signed
