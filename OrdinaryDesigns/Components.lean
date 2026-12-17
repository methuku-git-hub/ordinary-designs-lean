module

public import OrdinaryDesigns.RowPieces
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

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

def model (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (Q : Family n k) : Model (Face n t) (Word n t M) where
  parts := (reps M k tiles A).filter fun f => Linked tiles Q (supp f)
  sites := supp
  ban f := hood tiles Q (supp f)
  ne := fun _ h => (mem_filter.mp h).2.1
  self := fun _ _ => subset_union_left.trans subset_union_left
  symm := fun _ _ _ _ d => apart_iff.mp (apart_iff.mpr d).symm

def clusters (M : ℕ) [NeZero M] (tiles : Finset (Family n t))
    (A : Family n t) (Q : Family n k) := (model M tiles A Q).families A

def total (U : Finset (Word n t M)) : Word n t M := ∑ f ∈ U, f

omit [NeZero M] in
@[simp] theorem total_empty : total (∅ : Finset (Word n t M)) = 0 := by simp [total]

theorem rep_support (h : f ∈ reps M k tiles A) : supp f ⊆ A := by
  intro e he
  exact by_contra fun z => mem_supp.mp he ((mem_code.mp (mem_filter.mp h).1).1 e z)

theorem cluster_iff : U ∈ clusters M tiles A Q ↔
    (∀ f ∈ U, f ∈ reps M k tiles A ∧ Linked tiles Q (supp f)) ∧
      ∀ f ∈ U, ∀ g ∈ U, f ≠ g → apart tiles Q (supp f) (supp g) := by
  rw [clusters,Model.mem]
  constructor
  · exact fun ⟨s,h⟩ => ⟨fun f hf => mem_filter.mp (s hf),
      fun f hf g hg ne => apart_iff.mpr ((h f hf).2 g hg ne)⟩
  rintro ⟨h,a⟩
  exact ⟨fun _ m => mem_filter.mpr (h _ m),fun f hf => ⟨rep_support (h _ hf).1,
    fun g hg ne => apart_iff.mp (a f hf g hg ne)⟩⟩

theorem cluster_down (h : U ∈ clusters M tiles A Q) (s : S ⊆ U) :
    S ∈ clusters M tiles A Q := Model.down h s

theorem member (h : U ∈ clusters M tiles A Q) (a : f ∈ U) :
    f ∈ reps M k tiles A ∧ Linked tiles Q (supp f) := (cluster_iff.mp h).1 f a

theorem sep_total (h : U ∈ clusters M tiles A Q)
    (sep : ∀ g ∈ U, apart tiles Q (supp f) (supp g)) :
    apart tiles Q (supp f) (supp (total U)) := by
  induction U using Finset.induction_on with
  | empty => simpa [supp] using (apart_empty (A := supp f) (tiles := tiles) (Q := Q))
  | @insert g U no ih =>
    have sub := subset_insert g U
    have hs := ih (cluster_down h sub) (fun _ m => sep _ (sub m))
    rw [total,sum_insert no]
    exact ((sep g (mem_insert_self _ _)).union hs).mono (Subset.refl _) supp_add

theorem sep_insert (h : insert f U ∈ clusters M tiles A Q) (no : f ∉ U) :
    apart tiles Q (supp f) (supp (total U)) := by
  have sub := subset_insert f U
  apply sep_total (cluster_down h sub)
  intro g m
  exact (cluster_iff.mp h).2 f (mem_insert_self _ _) g (sub m) (fun e => no (e.symm ▸ m))

theorem support_total (h : U ∈ clusters M tiles A Q) : supp (total U) = U.biUnion supp := by
  induction U using Finset.induction_on with
  | empty => simp [supp]
  | @insert g U no ih =>
    have a := sep_insert h no
    rw [show total (insert g U) = g + total U from sum_insert no,
      split_supp a.1,biUnion_insert,ih (cluster_down h (subset_insert _ _))]

theorem support_part (h : U ∈ clusters M tiles A Q) (m : f ∈ U) :
    supp f ⊆ supp (total U) := by
  rw [support_total h]
  exact fun _ a => mem_biUnion.mpr ⟨_,m,a⟩

theorem product (h : U ∈ clusters M tiles A Q) (V : Family n t) :
    coeff V Q (total U) = ∏ f ∈ U, coeff V Q f := by
  induction U using Finset.induction_on with
  | empty => simp [coeff_zero]
  | @insert f U no ih =>
    rw [show total (insert f U) = f + total U from sum_insert no,
      (sep_insert h no).coeff,prod_insert no,ih (cluster_down h (subset_insert _ _))]

end
end Designs.Fourier
