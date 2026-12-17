module

public import OrdinaryDesigns.ProjectionProbe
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
variable {i : Probe n k t} {e u : Face n t} {B : Face n k}

omit [NeZero M] in
theorem Probe.total_cost (i : Probe n k t) (ap : 0 < α) (f : Word n t M) :
    charge t α (i.coefficients f) ≤ ∑ u ∈ supp f, i.expense α u := by
  unfold charge terms Probe.expense
  simp only [sum_filter]
  rw [sum_comm (s := supp f)]
  apply sum_le_sum
  intro S _
  have h (u : Face n t) (_ : u ∈ supp f) :
      0 ≤ if Disjoint S i.R ∧ i.Reaches S u then reference t α S else 0 := by
    unfold reference; split <;> positivity
  split
  · rename_i b
    obtain ⟨d,u,m,r⟩ := Probe.witness b
    exact le_trans (le_of_eq (ite_eq_left (show Disjoint S i.R ∧ i.Reaches S u
      from ⟨d,r⟩)).symm) (single_le_sum h m)
  exact sum_nonneg h

omit [NeZero M] in
theorem Probe.total_error (i : Probe n k t) (ht : t ≤ k)
    (off : ∀ e ∉ A, f e = 0) :
    wt (f - relation A (i.coefficients f)) ≤
      (∑ u ∈ supp f, (i.failures A u).card) +
      ∑ B ∈ detects (legal A (∅ : Family n k)) f, (i.search A B).card := by
  let W := (supp f).biUnion (i.failures A)
  let Z := (detects (legal A (∅ : Family n k)) f).biUnion (i.search A)
  have sub : supp (f - relation A (i.coefficients f)) ⊆ W ∪ Z := by
    intro e m
    have err : f e ≠ relation A (i.coefficients f) e :=
      sub_ne_zero.mp (mem_supp.mp m)
    have a : e ∈ A := by
      by_contra out
      apply err
      simp [relation,Finset.sum_apply,term,out,off e out]
    by_cases good : i.Prepared A e
    · exact mem_union_right _ (mem_biUnion.mpr (i.find ht a good err))
    obtain ⟨u,b,c⟩ := Probe.error_witness a err
    exact mem_union_left _ (mem_biUnion.mpr ⟨u,b,mem_filter.mpr ⟨a,good,c⟩⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le)

/-- Three finite incidence estimates. They depend only on the position
of a single support row or a single detecting block. -/
structure Probe.Law {ι : Type} (I : Finset ι) (P : ι → Probe n k t)
    (w : ι → ℝ) (A : Family n t) (α γ L : ℝ) : Prop where
  positive : ∀ j ∈ I, 0 < w j
  norm : ∑ j ∈ I, w j = 1
  expense : ∀ u ∈ A, ∑ j ∈ I, w j * (P j).expense α u ≤ L/4
  failures : ∀ u ∈ A, ∑ j ∈ I, w j * ((P j).failures A u).card ≤ 1/4
  search : ∀ B ∈ legal A (∅ : Family n k), γ*(∑ j ∈ I, w j * ((P j).search A B).card) ≤ 1

end
end Designs.Fourier
