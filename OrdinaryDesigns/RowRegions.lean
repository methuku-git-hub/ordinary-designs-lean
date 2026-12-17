module

public import OrdinaryDesigns.RepresentativeSum
public import OrdinaryDesigns.PolymerSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

/-- Rows are adjacent if a tile or a sampled block uses both of them.
Working on rows avoids introducing labels for the tiles. -/
def apart (tiles : Finset (Family n t)) (Q : Family n k) (A B : Family n t) :=
  Disjoint A B ∧
    (∀ T ∈ tiles, Disjoint A T ∨ Disjoint B T) ∧
    ∀ T ∈ Q, Disjoint A (covered t {T}) ∨ Disjoint B (covered t {T})

variable {B C U : Family n t}

theorem apart.symm (a : apart tiles Q A B) : apart tiles Q B A :=
  ⟨a.1.symm,fun T h => (a.2.1 T h).symm,fun T h => (a.2.2 T h).symm⟩

theorem apart.mono (a : apart tiles Q A B) (b : U ⊆ A) (c : C ⊆ B) :
    apart tiles Q U C :=
  ⟨a.1.mono b c,fun T h => (a.2.1 T h).imp (fun d => d.mono_left b) (fun d => d.mono_left c),
    fun T h => (a.2.2 T h).imp (fun d => d.mono_left b) (fun d => d.mono_left c)⟩

theorem apart.union (a : apart tiles Q A B) (b : apart tiles Q A C) :
    apart tiles Q A (B ∪ C) := by
  refine ⟨disjoint_union_right.mpr ⟨a.1,b.1⟩,?_,?_⟩
  · intro T h
    exact or_iff_not_imp_left.mpr fun e => disjoint_union_left.mpr
      ⟨(a.2.1 T h).resolve_left e,(b.2.1 T h).resolve_left e⟩
  intro T h
  exact or_iff_not_imp_left.mpr fun e => disjoint_union_left.mpr
    ⟨(a.2.2 T h).resolve_left e,(b.2.2 T h).resolve_left e⟩

theorem apart_empty : apart tiles Q A ∅ :=
  ⟨disjoint_empty_right _,fun _ _ => Or.inr (disjoint_empty_left _),
    fun _ _ => Or.inr (disjoint_empty_left _)⟩

def expand (tiles : Finset (Family n t)) (A : Family n t) :=
  A ∪ (tiles.filter fun T => ¬Disjoint A T).biUnion id

def hood (tiles : Finset (Family n t)) (Q : Family n k) (A : Family n t) :=
  expand tiles A ∪ expand (Q.image fun T => covered t {T}) A

theorem disjoint_expand : Disjoint A (expand tiles B) ↔
    Disjoint A B ∧ ∀ T ∈ tiles, Disjoint A T ∨ Disjoint B T := by
  rw [expand,disjoint_union_right]
  refine and_congr_right fun _ => ?_
  constructor
  · intro d T h
    exact or_iff_not_imp_right.mpr fun b => d.mono_right
      (fun _ hx => mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨h,b⟩,hx⟩)
  intro h
  apply disjoint_left.mpr
  intro x ax bx
  obtain ⟨T,ht,b⟩ := mem_biUnion.mp bx
  obtain ⟨m,d⟩ := mem_filter.mp ht
  exact disjoint_left.mp ((h _ m).resolve_right d) ax b

theorem apart_iff : apart tiles Q A B ↔ Disjoint A (hood tiles Q B) := by
  rw [hood,disjoint_union_right,disjoint_expand,disjoint_expand]
  simp only [apart,forall_mem_image]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

def Linked (tiles : Finset (Family n t)) (Q : Family n k) (A : Family n t) :=
  A.Nonempty ∧ ∀ B C, B ∪ C = A → apart tiles Q B C → B = ∅ ∨ C = ∅

theorem Linked.left (h : Linked tiles Q A) (s : A ⊆ B ∪ C)
    (sep : apart tiles Q B C) (hit : ¬Disjoint A B) : A ⊆ B := by
  have e : (A ∩ B) ∪ (A ∩ C) = A := by rw [← inter_union_distrib_left,inter_eq_left.mpr s]
  have z := (h.2 _ _ e (sep.mono inter_subset_right inter_subset_right)).resolve_left
    (mt disjoint_iff_inter_eq_empty.mpr hit)
  rw [z,union_empty] at e
  exact inter_eq_left.mp e

omit [NeZero M] in
theorem zero_pair (a : Disjoint (supp f) A) : pair f A = 0 := by
  apply sum_eq_zero
  exact fun e h => by simpa using disjoint_right.mp a h

theorem apart.coeff (V : Family n t) (a : apart tiles Q (supp f) (supp g)) :
    Fourier.coeff V Q (f+g) = Fourier.coeff V Q f * Fourier.coeff V Q g := by
  apply coeff_add
  apply disjoint_left.mpr
  intro T h i
  exact ((a.2.2 T (mem_filter.mp h).1).elim
    (fun d => (mem_filter.mp h).2 (zero_pair d)) (fun d => (mem_filter.mp i).2 (zero_pair d)))

end
end Designs.Fourier
