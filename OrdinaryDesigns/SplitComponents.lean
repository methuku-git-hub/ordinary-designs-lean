module

public import OrdinaryDesigns.Components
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

theorem unite (a : U ∈ clusters M tiles A Q) (b : S ∈ clusters M tiles A Q)
    (sep : apart tiles Q (supp (total U)) (supp (total S))) :
    U ∪ S ∈ clusters M tiles A Q ∧ total (U ∪ S) = total U + total S := by
  have h (f) (m : f ∈ U) (g) (i : g ∈ S) :=
    sep.mono (support_part a m) (support_part b i)
  have dis : Disjoint U S := by
    apply disjoint_left.mpr
    intro f l r
    obtain ⟨e,p⟩ := (member a l).2.1
    exact disjoint_left.mp (h f l f r).1 p p
  refine ⟨cluster_iff.mpr ⟨?_,?_⟩,sum_union dis⟩
  · intro f hf
    exact (mem_union.mp hf).elim (member a) (member b)
  intro f hf g hg ne
  rcases mem_union.mp hf with l|l <;> rcases mem_union.mp hg with r|r
  · exact (cluster_iff.mp a).2 f l g r ne
  · exact h f l g r
  · exact (h g r f l).symm
  exact (cluster_iff.mp b).2 f l g r ne

theorem split_rep (sep : SeparateTiles tiles) (Q : Family n k)
    (a : f ∈ reps M k tiles A) :
    ∃ U ∈ clusters M tiles A Q, total U = f := by
  generalize eq : supp f = B
  induction B using Finset.strongInductionOn generalizing f with
  | _ B ih =>
    rcases eq_empty_or_nonempty B with rfl|ne
    · refine ⟨∅,Model.empty_mem,?_⟩
      rw [total_empty]
      funext e
      exact Eq.symm (by_contra fun h => notMem_empty e (eq ▸ mem_supp.mpr h))
    by_cases linked : Linked tiles Q B
    · refine ⟨{f},Model.single_mem.mpr
        ⟨mem_filter.mpr ⟨a,by rwa [eq]⟩,rep_support a⟩,by simp [total]⟩
    have cuttable : ¬∀ C D, C ∪ D = B → apart tiles Q C D → C = ∅ ∨ D = ∅ :=
      fun h => linked ⟨ne,h⟩
    push Not at cuttable
    obtain ⟨C,D,h,d,cne,dne⟩ := cuttable
    rw [← h] at ih eq
    have l : supp (cut f C) = C := cut_supp (by rw [eq]; exact subset_union_left)
    have r : supp (cut f D) = D := cut_supp (by rw [eq]; exact subset_union_right)
    have add := cut_sum eq.symm d.1
    have apart' : apart tiles Q (supp (cut f C)) (supp (cut f D)) := by rwa [l,r]
    have lc : C ⊂ C ∪ D := by
      obtain ⟨e,m⟩ := dne
      exact ⟨subset_union_left,fun s => disjoint_right.mp d.1 m (s (mem_union_right _ m))⟩
    have rd : D ⊂ C ∪ D := by
      obtain ⟨e,m⟩ := cne
      exact ⟨subset_union_right,fun s => disjoint_left.mp d.1 m (s (mem_union_left _ m))⟩
    obtain ⟨U,u,eu⟩ := ih _ lc (rep_left sep (by rwa [add]) apart') l
    obtain ⟨S,s,es⟩ := ih _ rd (rep_left sep (by rwa [add_comm,add]) apart'.symm) r
    obtain ⟨p,q⟩ := unite u s (by rwa [eu,es])
    exact ⟨_,p,by rw [q,eu,es,add]⟩

end
end Designs.Fourier
