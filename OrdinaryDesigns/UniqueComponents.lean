module

public import OrdinaryDesigns.SplitComponents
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

theorem remove_part (a : U ∈ clusters M tiles A Q) (h : f ∈ U) :
    apart tiles Q (supp f) (supp (total (U.erase f))) ∧ f + total (U.erase f) = total U := by
  have e : insert f (U.erase f) ∈ clusters M tiles A Q := by rwa [insert_erase h]
  exact ⟨sep_insert e (notMem_erase _ _),add_sum_erase U (fun g => g) h⟩

theorem value_on (a : U ∈ clusters M tiles A Q) (h : f ∈ U)
    {e : Face n t} (m : e ∈ supp f) : total U e = f e := by
  obtain ⟨sep,eq⟩ := remove_part a h
  have z : total (U.erase f) e = 0 := by simpa using disjoint_left.mp sep.1 m
  rw [← eq,Pi.add_apply,z,add_zero]

theorem same_part (a : U ∈ clusters M tiles A Q) (h : f ∈ U)
    (b : S ∈ clusters M tiles A Q) (r : g ∈ S)
    (eq : total U = total S) (hit : ¬Disjoint (supp f) (supp g)) :
    supp f ⊆ supp g := by
  obtain ⟨sep,add⟩ := remove_part b r
  refine (member a h).2.left ?_ sep hit
  rw [← split_supp sep.1,add,← eq]
  exact support_part a h

theorem components_sub (a : U ∈ clusters M tiles A Q) (b : S ∈ clusters M tiles A Q)
    (eq : total U = total S) : U ⊆ S := by
  intro f hf
  obtain ⟨e,h⟩ := (member a hf).2.1
  have m := support_part a hf h
  rw [eq,support_total b] at m
  obtain ⟨g,hg,v⟩ := mem_biUnion.mp m
  have hit : ¬Disjoint (supp f) (supp g) := fun d => disjoint_left.mp d h v
  have i := same_part a hf b hg eq hit
  have j := same_part b hg a hf eq.symm (fun d => hit d.symm)
  have p : f = g := by
    funext x
    by_cases u : x ∈ supp f
    · rw [← value_on a hf u,← value_on b hg (i u),eq]
    have z : f x = 0 := by simpa using u
    have r : g x = 0 := by simpa using (show x ∉ supp g from fun t => u (j t))
    exact z.trans r.symm
  exact p.symm ▸ hg

theorem cluster_valid (h : U ∈ clusters M tiles A Q) : Valid k tiles A (total U) := by
  induction U using Finset.induction_on with
  | empty => rw [total_empty]; exact valid_zero
  | @insert f U no ih =>
    rw [show total (insert f U) = f + total U from sum_insert no]
    have a := (member h (mem_insert_self _ _)).1
    exact (mem_code.mp (mem_filter.mp a).1).add (ih (cluster_down h (subset_insert _ _)))

def allowed (M k : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (U : Finset (Word n t M)) := Canonical (globalChecks M k tiles A) (total U)

theorem allowed_empty : allowed M k tiles A ∅ := by
  rw [allowed,total_empty]
  exact canonical_zero

theorem cluster_sum (sep : SeparateTiles tiles) (M : ℕ) [NeZero M]
    (A V : Family n t) (Q : Family n k) :
    ∑ f ∈ reps M k tiles A, coeff V Q f =
      (model M tiles A Q).restricted (coeff V Q) (allowed M k tiles A) A := by
  symm
  apply sum_bij (fun U _ => total U)
  · intro U hU
    obtain ⟨a,b⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨mem_code.mpr (cluster_valid a),b⟩
  · intro U hU S hS eq
    have a := (mem_filter.mp hU).1
    have b := (mem_filter.mp hS).1
    exact Subset.antisymm (components_sub a b eq) (components_sub b a eq.symm)
  · intro f hf
    obtain ⟨U,h,e⟩ := split_rep sep Q hf
    exact ⟨U,mem_filter.mpr ⟨h,by rw [allowed,e]; exact (mem_filter.mp hf).2⟩,e⟩
  exact fun _ h => (product (mem_filter.mp h).1 V).symm

end
end Designs.Fourier
