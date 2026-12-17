module

public import OrdinaryDesigns.ProjectionBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Balance Reserve Residual
variable {A V W : Family n t} {K Q F : Family n k} {tiles kept : Finset (Family n t)}
  {f g u : Word n t M} {γ c D L α C₀ ξ : ℝ}

variable {z y : Finset (Fin n) → ZMod M} {S : Finset (Fin n)}
  {C : ℝ}

open Signed

/-- A common set of anchors and one choice per replacement row. The
extra points used to test an expansion may depend on the target row. -/
structure Probe (n k t : ℕ) where
  R : Finset (Fin n)
  size : 2*t ≤ R.card
  p : Face n t → Option (Face n k)
  U : Face n t → Finset (Fin n)
  X : Face n t → Finset (Fin n)

variable {i : Probe n k t} {e u : Face n t} {B : Face n k}

def Probe.coefficients (i : Probe n k t) (f : Word n t M) :=
  project i.R (anchors i.size).choose i.p f

def Probe.Reaches (i : Probe n k t) (S : Finset (Fin n)) (u : Face n t) :=
  ∃ y : Face n t, y.val ⊆ i.R ∪ S ∧
    (u = y ∨ ∃ B, i.p y = some B ∧ u.val ⊆ B.val)

def Probe.Prepared (i : Probe n k t) (A : Family n t) (e : Face n t) :=
  Disjoint e.val i.R ∧ i.p e = none ∧
    (∀ y : Face n t, y.val ⊆ i.R ∪ e.val → usable (i.U e) A i.p y) ∧
    i.U e ⊆ i.X e ∧ k+t ≤ (i.X e \ i.U e).card ∧
    ∀ y : Face n t, y.val ⊆ i.X e → ¬y.val ⊆ i.U e → y ∈ A

def Probe.expense (i : Probe n k t) (α : ℝ) (u : Face n t) :=
  ∑ S ∈ lower n t with Disjoint S i.R ∧ i.Reaches S u, reference t α S

def Probe.failures (i : Probe n k t) (A : Family n t) (u : Face n t) :=
  A.filter fun e => ¬i.Prepared A e ∧ i.Reaches e.val u

def Probe.search (i : Probe n k t) (A : Family n t) (B : Face n k) :=
  A.filter fun e => i.Prepared A e ∧ B.val ⊆ i.X e

omit [NeZero M] in
theorem Probe.killed (i : Probe n k t) (f : Word n t M) : Killed k t (i.coefficients f) :=
  fun S _ => project_killed _ _ _ _ S

omit [NeZero M] in
theorem Probe.witness (m : i.coefficients f S ≠ 0) :
    Disjoint S i.R ∧ ∃ u ∈ supp f, i.Reaches S u := by
  obtain ⟨dj,y,sub,nz⟩ := project_witness (anchors i.size).choose_spec i.p f m
  refine ⟨dj,?_⟩
  by_cases a : f y = 0
  · have h : (∑ B : Face n k with i.p y = some B, pair f (covered t {B})) ≠ 0 :=
      fun b => nz (by rw [paint,a,b,sub_zero])
    obtain ⟨B,hB,q⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨u,j,v⟩ := exists_ne_zero_of_sum_ne_zero q
    exact ⟨u,mem_supp.mpr v,y,sub,.inr ⟨B,(mem_filter.mp hB).2,by
      simpa [Thin.cover_mem] using j⟩⟩
  exact ⟨y,mem_supp.mpr a,y,sub,.inl rfl⟩

omit [NeZero M] in
theorem Probe.error_witness (m : e ∈ A) (err : f e ≠ relation A (i.coefficients f) e) :
    ∃ u ∈ supp f, i.Reaches e.val u := by
  by_cases a : f e = 0
  · rw [a,relation_at _ m] at err
    obtain ⟨S,j,b⟩ := exists_ne_zero_of_sum_ne_zero (Ne.symm err)
    obtain ⟨_,u,s,y,h,c⟩ := Probe.witness b
    exact ⟨u,s,y,h.trans (union_subset_union (Subset.refl _)
      (mem_powerset.mp (mem_of_mem_erase j))),c⟩
  exact ⟨e,mem_supp.mpr a,e,subset_union_right,.inl rfl⟩

omit [NeZero M] in
theorem Probe.find (ht : t ≤ k) (m : e ∈ A) (good : i.Prepared A e)
    (err : f e ≠ relation A (i.coefficients f) e) :
    ∃ B ∈ detects (legal A (∅ : Family n k)) f, e ∈ i.search A B := by
  obtain ⟨dj,none,usable,sub,room,ready⟩ := good
  by_contra no
  have test : Tested k (i.X e) (i.U e) A f := by
    refine ⟨sub,room,ready,?_⟩
    intro B s v
    by_contra b
    have l : B ∈ legal A (∅ : Family n k) :=
      mem_filter.mpr ⟨mem_univ _,notMem_empty _,fun y h =>
        v (Thin.cover_mem.mpr ⟨B,mem_singleton_self _,h⟩)⟩
    exact no ⟨B,mem_filter.mpr ⟨l,b⟩,
      mem_filter.mpr ⟨m,⟨dj,none,usable,sub,room,ready⟩,s⟩⟩
  rw [relation_at _ m] at err
  exact err (test.recover ht (anchors i.size).choose_spec dj none usable)

end
end Designs.Fourier
