module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Polymer
open Finset Real
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- A finite collection of components. Each occupies a set of sites and
excludes the closed neighbourhood of those sites. -/
structure Model (α β : Type) [DecidableEq α] where
  parts : Finset β
  sites : β → Finset α
  ban : β → Finset α
  ne : ∀ p ∈ parts, (sites p).Nonempty
  self : ∀ p ∈ parts, sites p ⊆ ban p
  symm : ∀ p ∈ parts, ∀ q ∈ parts, Disjoint (sites p) (ban q) → Disjoint (sites q) (ban p)

namespace Model
variable (D : Model α β) {U V : Finset β} {I J : Finset α} {p q : β}

/-- The compatible families contained in I. -/
def families (I : Finset α) :=
  D.parts.powerset.filter fun U => ∀ p ∈ U, D.sites p ⊆ I ∧
    ∀ q ∈ U, p ≠ q → Disjoint (D.sites p) (D.ban q)

def zone (U : Finset β) := U.biUnion D.ban

def Z (w : β → ℂ) (I : Finset α) := ∑ U ∈ D.families I, ∏ p ∈ U, w p

variable {D}
theorem mem : U ∈ D.families I ↔ U ⊆ D.parts ∧ ∀ p ∈ U, D.sites p ⊆ I ∧
    ∀ q ∈ U, p ≠ q → Disjoint (D.sites p) (D.ban q) := by simp [families]

@[simp] theorem empty_mem : ∅ ∈ D.families I := by simp [mem]

theorem single_mem : {p} ∈ D.families I ↔ p ∈ D.parts ∧ D.sites p ⊆ I := by simp [mem]

theorem down (a : U ∈ D.families I) (s : V ⊆ U) : V ∈ D.families I := by
  obtain ⟨h,f⟩ := mem.mp a
  exact mem.mpr ⟨s.trans h,fun p hp => ⟨(f p (s hp)).1,
    fun q hq => (f p (s hp)).2 q (s hq)⟩⟩

theorem apart (a : U ∈ D.families I) (hp : p ∈ U) (hq : q ∈ U) (ne : p ≠ q) :
    Disjoint (D.sites p) (D.sites q) :=
  (( (mem.mp a).2 p hp).2 q hq ne).mono_right (D.self q ((mem.mp a).1 hq))

theorem extract (a : V ∈ D.families I) (s : U ⊆ V) :
    V \ U ∈ D.families (I \ D.zone U) := by
  obtain ⟨h,f⟩ := mem.mp a
  refine mem.mpr ⟨sdiff_subset.trans h,?_⟩
  intro p hp
  obtain ⟨m,no⟩ := mem_sdiff.mp hp
  refine ⟨fun x hx => mem_sdiff.mpr ⟨(f p m).1 hx,?_⟩,
    fun q hq => (f p m).2 q (mem_sdiff.mp hq).1⟩
  intro bad
  obtain ⟨q,hq,b⟩ := mem_biUnion.mp bad
  exact disjoint_left.mp ((f p m).2 q (s hq) (fun e => no (e.symm ▸ hq))) hx b

theorem outside (a : V ∈ D.families (I \ D.zone U)) (hv : p ∈ V) (hu : q ∈ U) :
    Disjoint (D.sites p) (D.ban q) := by
  apply disjoint_left.mpr
  exact fun _ h b => (mem_sdiff.mp (((mem.mp a).2 _ hv).1 h)).2
    (mem_biUnion.mpr ⟨q,hu,b⟩)

theorem separate (a : V ∈ D.families (I \ D.zone U)) : Disjoint U V := by
  apply disjoint_left.mpr
  intro p hp hv
  have inD := (mem.mp a).1 hv
  obtain ⟨x,h⟩ := D.ne p inD
  exact disjoint_left.mp (outside a hv hp) h (D.self p inD h)

theorem join (a : U ∈ D.families I) (b : V ∈ D.families (I \ D.zone U)) :
    U ∪ V ∈ D.families I := by
  obtain ⟨u,f⟩ := mem.mp a
  obtain ⟨v,g⟩ := mem.mp b
  refine mem.mpr ⟨union_subset u v,?_⟩
  intro p hp
  rcases mem_union.mp hp with x|x
  · refine ⟨(f _ x).1,?_⟩
    intro q hq ne
    rcases mem_union.mp hq with y|y
    · exact (f _ x).2 q y ne
    exact D.symm q (v y) p (u x) (outside b y x)
  refine ⟨(g _ x).1.trans sdiff_subset,?_⟩
  intro q hq ne
  rcases mem_union.mp hq with y|y
  · exact outside b x y
  exact (g _ x).2 q y ne

end Model

end
end Designs.Polymer
