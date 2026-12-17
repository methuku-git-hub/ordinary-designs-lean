module

public import OrdinaryDesigns.LightStars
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

open Real
variable {r c l δ : ℝ}

variable {ι : Type} {I : Finset ι} {stars : ι → Family n t} {scale : ι → ℝ} {L : ℝ}

/-- An outside term which is light on the old support can only increase
the weight, strictly if it is nonzero. -/
theorem light_shift (s : supp f ⊆ W) (light : 4*(supp g ∩ W).card ≤ wt g) :
    score f ≤ score (f+g) := by
  by_cases zero : g = 0
  · simp [zero]
  have gp : 0 < wt g := by
    apply card_pos.mpr
    obtain ⟨x,hx⟩ := Function.ne_iff.mp zero
    exact ⟨x,mem_supp.mpr hx⟩
  have near : (supp f ∩ supp g).card ≤ (supp g ∩ W).card :=
    card_le_card fun _ e => mem_inter.mpr ⟨(mem_inter.mp e).2,s (mem_inter.mp e).1⟩
  have sub : (supp f ∪ supp g) \ (supp f ∩ supp g) ⊆ supp (f+g) := by
    intro e he
    obtain ⟨a,no⟩ := mem_sdiff.mp he
    rcases mem_union.mp a with b|b
    · have z : g e = 0 := by simpa using (show e ∉ supp g from fun p => no (mem_inter.mpr ⟨b,p⟩))
      simpa [z] using b
    have z : f e = 0 := by simpa using (show e ∉ supp f from fun p => no (mem_inter.mpr ⟨p,b⟩))
    simpa [z] using b
  have c := card_le_card sub
  rw [card_sdiff_of_subset (inter_subset_left.trans subset_union_left)] at c
  have a := card_union_add_card_inter (supp f) (supp g)
  apply (score_lt ?_).le
  unfold wt at *
  omega

theorem local_shift (lp : 0 < L) (sp : ∀ i ∈ I, 0 ≤ scale i)
    (short : Short M k tiles A I stars scale L)
    (light : LightOutside I stars scale L W B)
    (s : supp f ⊆ W) (bad : ¬Canonical (globalChecks M k tiles A) f) :
    ∃ g ∈ globalChecks M k tiles A, supp g ⊆ B ∧ score (f+g) < score f := by
  unfold Canonical at bad
  push Not at bad
  obtain ⟨g,m,better⟩ := bad
  let E := (globalChecks M k tiles A).filter fun v => ∀ e ∉ B, v e = g e
  have h : g ∈ E := mem_filter.mpr ⟨m,fun _ _ => rfl⟩
  obtain ⟨v,mv,min⟩ := exists_min_image E wt ⟨_,h⟩
  obtain ⟨a,eq⟩ := mem_filter.mp mv
  obtain ⟨u,b,e,c⟩ := trim_stars lp sp short light a
  have ext (x) (out : x ∉ B) : u x = g x := (e _ out).trans (eq x out)
  have l := c.trans (min u (mem_filter.mpr ⟨b,ext⟩))
  have sub : supp (g + -u) ⊆ B := by
    intro x hx
    by_contra out
    exact mem_supp.mp hx (by simp [ext x out])
  refine ⟨g + -u,global_add m (global_neg b),sub,?_⟩
  have step := light_shift (supp_add.trans (union_subset_union s sub)) l
  rw [add_assoc,neg_add_cancel_right] at step
  exact step.trans_lt better

theorem every_part (lp : 0 < L) (sp : ∀ i ∈ I, 0 ≤ scale i)
    (short : Short M k tiles A I stars scale L)
    (a : U ∈ (model M tiles A Q).corrections (allowed M k tiles A) A)
    (light : LightOutside I stars scale L (supp (total U)) B)
    (hf : f ∈ U) : ¬Disjoint (supp f) B := by
  obtain ⟨ok,_,ne⟩ := mem_filter.mp a
  have m : U ∈ clusters M tiles A Q := ok
  obtain ⟨S,sub,good,bad⟩ := pivotal
    (fun V v _ i => allowed_down (cluster_down m v) i) ne hf
  have no : f ∉ S := fun h => notMem_erase _ _ (sub h)
  have inc : insert f S ⊆ U := insert_subset hf (sub.trans (erase_subset _ _))
  have inside : supp (total (insert f S)) ⊆ supp (total U) := by
    rw [support_total (cluster_down m inc),support_total m]
    exact biUnion_subset_biUnion_of_subset_left supp inc
  obtain ⟨g,hg,contained,imp⟩ := local_shift lp sp short light inside bad
  have d := (sep_insert (cluster_down m inc) no).1
  intro miss
  have dis := (disjoint_union_right.mpr ⟨d,miss.mono_right contained⟩).mono_right
    (supp_add (f := total S) (g := g))
  rw [show total (insert f S) = f+total S from sum_insert no,add_assoc,score_add dis,score_add d] at imp
  exact (Nat.lt_of_add_lt_add_left imp).not_ge (good g hg)

end
end Designs.Fourier
