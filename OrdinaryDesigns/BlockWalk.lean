module

public import OrdinaryDesigns.SignedProfile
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

variable {m : ℕ} {M W : Family n t} {c d : Face n t → ℕ} {p : Face n k → ℕ}

/-- An ordinary step toggles a block. A private step toggles a row and one
fresh set of private rows. Both types of step are reversible. -/
inductive Walk (k t m : ℕ) (U : Finset (Fin n)) :
    Family n t → (Face n t → ℕ) → Family n t → (Face n t → ℕ) → Prop
  | same (W : Family n t) (c : Face n t → ℕ) : Walk k t m U W c W c
  | back {V W : Family n t} {c d : Face n t → ℕ} : Walk k t m U V c W d → Walk k t m U W d V c
  | thenStep {V W Y : Family n t} {c d f : Face n t → ℕ} : Walk k t m U V c W d → Walk k t m U W d Y f → Walk k t m U V c Y f
  | block (B : Face n k) (W : Family n t) (c : Face n t → ℕ) (size : (B.val ∩ U).card ≤ t)
      (dj : Disjoint W (covered t {B})) : Walk k t m U W c (W ∪ covered t {B}) c
  | store (e : Face n t) (W : Family n t) (c : Face n t → ℕ) (out : e ∉ W) (room : c e < m) :
      Walk k t m U W c (insert e W) (c + loadOf {e})

theorem store_set (k : ℕ) (U : Finset (Fin n)) (dj : Disjoint M W) (h : ∀ e ∈ W, c e < m) :
    Walk k t m U M c (M ∪ W) (c + loadOf W) := by
  induction W using Finset.induction_on with
  | empty =>
    have z : loadOf (∅ : Family n t) = 0 := by funext e; simp [loadOf]
    rw [union_empty,z,add_zero]
    exact .same _ _
  | @insert e W out ih =>
    obtain ⟨a,b⟩ := disjoint_insert_right.mp dj
    have prev := ih b (fun f hf => h f (mem_insert_of_mem hf))
    have pos : (c + loadOf W) e < m := by
      simpa [loadOf,out] using h e (mem_insert_self _ _)
    have next := Walk.store (k := k) (U := U) e (M ∪ W) (c+loadOf W) (by simp [a,out]) pos
    have eq : loadOf (insert e W) = loadOf W + loadOf {e} := by
      funext f
      by_cases b : f = e
      · simp [b,loadOf,out]
      simp [loadOf,b]
    rw [eq,← add_assoc,union_insert]
    exact prev.thenStep next

theorem tally_single (B : Face n k) (e : Face n t) :
    tally (loadOf {B}) e = loadOf (covered t {B}) e := by
  have eq : e ∈ covered t {B} ↔ e.val ⊆ B.val := by simp [Thin.cover_mem]
  by_cases a : e.val ⊆ B.val <;> simp [tally,loadOf,eq,a]

theorem tally_split {B : Face n k} (b : 0 < p B) (e : Face n t) :
    tally p e = tally (p - loadOf {B}) e + loadOf (covered t {B}) e := by
  rw [← tally_single]
  unfold tally
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  rw [Pi.sub_apply]
  exact (Nat.sub_add_cancel (show loadOf {B} T ≤ p T by
    by_cases h : T = B <;> simp [loadOf,h]
    exact b)).symm

theorem smaller (p : Face n k → ℕ) (B : Face n k) (h : 0 < p B) :
    (∑ T, (p - loadOf {B}) T) < ∑ T, p T := by
  apply sum_lt_sum
  · intro T _
    exact Nat.sub_le _ _
  exact ⟨B,mem_univ _,by simp [loadOf]; omega⟩

theorem remove_block (k : ℕ) (U : Finset (Fin n)) {B : Face n k}
    (ok : (B.val ∩ U).card ≤ t) (room : ∀ e ∈ covered t {B} \ M, c e < m) :
    Walk k t m U M c (M \ covered t {B}) (c + loadOf (covered t {B} \ M)) := by
  have first := store_set k U sdiff_disjoint.symm room
  have second := Walk.block (m := m) (U := U) B (M \ covered t {B})
    (c + loadOf (covered t {B} \ M)) ok sdiff_disjoint
  have eq : M ∪ (covered t {B} \ M) = M \ covered t {B} ∪ covered t {B} := by
    ext
    simp
  rw [eq] at first
  exact first.thenStep second.back

theorem step_account (eq : ∀ e, tally p e + c e = d e + loadOf M e)
    {B : Face n k} (b : 0 < p B) :
    ∀ e, tally (p - loadOf {B}) e + (c + loadOf (covered t {B} \ M)) e =
      d e + loadOf (M \ covered t {B}) e := by
  intro e
  have a := eq e
  rw [tally_split b] at a
  by_cases g : e ∈ M <;> by_cases h : e ∈ covered t {B} <;>
    simp [loadOf,g,h] at a ⊢ <;> omega

end
end Designs.Signed
