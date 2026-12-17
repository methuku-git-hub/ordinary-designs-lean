module

public import OrdinaryDesigns.SignedDecomposition
public import OrdinaryDesigns.TileAssembly
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section

variable {n t k j r : ℕ} {X U : Finset (Fin n)}
  {v : Face n t → ℤ} {z : Face n k → ℤ} {x : Fin n}

open Residual

variable {M : Family n t}

def tally (p : Face n k → ℕ) (e : Face n t) := ∑ B : Face n k with e.val ⊆ B.val, p B

def attachTo (V : Finset (Fin n)) (k : ℕ) (M : Family n t) : Family n k :=
  univ.filter fun B => ∃ e ∈ M, B.val = e.val ∪ V

theorem attachment {V : Finset (Fin n)} (sub : ∀ e ∈ M, e.val ⊆ U)
    (dj : Disjoint U V) (B : Face n k) (mem : B ∈ attachTo V k M) :
    ∃ e ∈ M, B.val ∩ U = e.val ∧ B.val = e.val ∪ V := by
  obtain ⟨e,h,eq⟩ := (mem_filter.mp mem).2
  refine ⟨e,h,?_,eq⟩
  rw [eq,union_inter_distrib_right,inter_eq_left.mpr (sub e h),
    disjoint_iff_inter_eq_empty.mp dj.symm,union_empty]

theorem attachment_trace {V : Finset (Fin n)} (sub : ∀ e ∈ M, e.val ⊆ U)
    (dj : Disjoint U V) (size : t + V.card = k) (e : Face n t) (s : e.val ⊆ U) :
    shadow t (fun B => (loadOf (attachTo V k M) B : ℤ)) e = (loadOf M e : ℤ) := by
  let B : Face n k := ⟨e.val ∪ V,by rw [card_union_of_disjoint (dj.mono_left s),e.property,size]⟩
  have a : B ∈ attachTo V k M ↔ e ∈ M := by
    constructor
    · intro h
      obtain ⟨f,hf,eq,_⟩ := attachment sub dj B h
      have le : e.val ⊆ f.val := by rw [← eq]; exact subset_inter subset_union_left s
      exact (show f = e from Subtype.ext (eq_of_subset_of_card_le le
        (f.property.trans e.property.symm).le).symm) ▸ hf
    exact fun he => mem_filter.mpr ⟨mem_univ _,e,he,rfl⟩
  unfold shadow moment
  rw [sum_eq_single B]
  · simp [loadOf,a]
  · intro T h ne
    have no : T ∉ attachTo V k M := by
      intro mem
      obtain ⟨f,_,eq,b⟩ := attachment sub dj T mem
      have le : e.val ⊆ f.val := by rw [← eq]; exact subset_inter (mem_filter.mp h).2 s
      have same := eq_of_subset_of_card_le le (f.property.trans e.property.symm).le
      exact ne (Subtype.ext (b.trans (congrArg (· ∪ V) same.symm)))
    simp [loadOf,no]
  exact fun no => False.elim (no (mem_filter.mpr ⟨mem_univ _,subset_union_left⟩))

theorem profile (hk : t ≤ k) (room : k+t ≤ ((univ : Finset (Fin n)) \ U).card)
    (sub : ∀ e ∈ M, e.val ⊆ U) (div : Divisible k (loadOf M)) :
    ∃ z : Face n k → ℤ, shadow t z = (fun e => (loadOf M e : ℤ)) ∧
      (∀ B, z B ≠ 0 → (B.val ∩ U).card ≤ t) ∧
      (∀ B, z B < 0 → (B.val ∩ U).card < t) := by
  obtain ⟨V,inc,c⟩ := exists_subset_card_eq (show k-t ≤ ((univ : Finset (Fin n)) \ U).card by omega)
  have dj : Disjoint U V := sdiff_disjoint.symm.mono_right inc
  let v := fun e => (loadOf M e : ℤ)
  let b := fun B => (loadOf (attachTo V k M) B : ℤ)
  have zero (e) (s : e.val ⊆ U) : (v - shadow t b) e = 0 :=
    sub_eq_zero.mpr (attachment_trace sub dj (by omega : t+V.card = k) e s).symm
  obtain ⟨z,a,eq⟩ := external hk room
    ((integral_of_nat div).sub (shadow_integral t b)) (fun _ _ => subset_univ _) zero
  refine ⟨z+b,?_,?_,?_⟩
  · rw [shadow_add,eq,sub_add_cancel]
  · intro B h
    by_cases p : z B = 0
    · have m : B ∈ attachTo V k M := by
        by_contra no
        simp [p,b,loadOf,no] at h
      obtain ⟨e,_,s,_⟩ := attachment sub dj _ m
      rw [s,e.property]
    exact (a B p).2.le
  intro B h
  have nonneg : 0 ≤ b B := Nat.cast_nonneg _
  rw [Pi.add_apply] at h
  exact (a B (by omega)).2

theorem balance (z : Face n k → ℤ) (e : Face n t) :
    shadow t z e = (tally (fun B => (z B).toNat) e : ℤ) -
      (tally (fun B => (-z B).toNat) e : ℤ) := by
  simp only [tally,Nat.cast_sum,← sum_sub_distrib,shadow,moment]
  exact sum_congr rfl fun B _ => by omega

structure Profile (k : ℕ) (U : Finset (Fin n)) (M : Family n t) where
  plus : Face n k → ℕ
  minus : Face n k → ℕ
  positive : ∀ B, 0 < plus B → (B.val ∩ U).card ≤ t
  negative : ∀ B, 0 < minus B → (B.val ∩ U).card < t
  eq : ∀ e : Face n t, tally plus e = tally minus e + loadOf M e

theorem profiles (hk : t ≤ k) (room : k+t ≤ ((univ : Finset (Fin n)) \ U).card)
    (sub : ∀ e ∈ M, e.val ⊆ U) (div : Divisible k (loadOf M)) :
    Nonempty (Profile k U M) := by
  obtain ⟨z,h,pos,neg⟩ := profile hk room sub div
  refine ⟨⟨fun B => (z B).toNat,fun B => (-z B).toNat,
    fun B h => pos B (by omega),fun B h => neg B (by omega),?_⟩⟩
  intro e
  have a := balance z e
  rw [h] at a
  dsimp only at a
  omega

end
end Designs.Signed
