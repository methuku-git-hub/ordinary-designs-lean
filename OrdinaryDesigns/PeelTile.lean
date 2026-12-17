module

public import OrdinaryDesigns.FourierCriterion
public import OrdinaryDesigns.RootedMass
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

variable {T : Family n t}

def localWords (M k : ℕ) [NeZero M] (T : Family n t) :=
  (code M k {T} T).filter fun f => f ≠ 0

theorem local_cut (sep : SeparateTiles tiles) (val : Valid k tiles A f)
    (sub : T ⊆ A) (m : T ∈ tiles) (hit : ¬Disjoint (supp f) T) :
    cut f T ∈ localWords M k T := by
  refine mem_filter.mpr ⟨mem_code.mpr ⟨fun e h => by simp [cut,h],?_⟩,?_⟩
  · intro W h ok
    have eq : pair (cut f T) W = pair f W :=
      sum_congr rfl fun e he => by simp [cut,h he]
    rw [eq]
    apply val.2 W (h.trans sub)
    intro B hb
    by_cases e : T = B
    · rw [← e]
      exact ok _ (mem_singleton_self _)
    rw [disjoint_iff_inter_eq_empty.mp ((sep T m B hb e).mono_left h)]
    intro j _ X
    simp [loadOf]
  obtain ⟨x,a,b⟩ := not_disjoint_iff.mp hit
  intro zero
  have z := congrFun zero x
  exact mem_supp.mp a (by simpa [cut,b] using z)

omit [NeZero M] in
theorem cut_tile_support (f : Word n t M) (T : Family n t) :
    supp (cut f T) = supp f ∩ T := by
  ext e
  by_cases a : e ∈ T <;> simp [cut,a]

omit [NeZero M] in
theorem apart_tile (sep : SeparateTiles tiles) (m : T ∈ tiles) (A : Family n t) :
    apart tiles (∅ : Family n k) (A ∩ T) (A \ T) := by
  refine ⟨sdiff_disjoint.symm.mono_left inter_subset_right,?_,by simp⟩
  intro C h
  by_cases e : T = C
  · exact Or.inr (e ▸ sdiff_disjoint)
  exact Or.inl ((sep T m C h e).mono_left inter_subset_right)

theorem peel (sep : SeparateTiles tiles) (sub : T ⊆ A) (m : T ∈ tiles)
    (a : f ∈ (model M tiles A Q).parts) (hit : ¬Disjoint (supp f) T) :
    ∃ U ∈ clusters M tiles A Q, f = cut f T + total U ∧
      cut f T ∈ localWords M k T ∧
      Disjoint (supp (cut f T)) (supp (total U)) ∧
      ∀ g ∈ U, wt g < wt f ∧ ¬Disjoint (supp g) (hood tiles Q T) := by
  obtain ⟨r,conn⟩ := mem_filter.mp a
  let V := supp f \ T
  have cv : supp (cut f V) = V := cut_supp sdiff_subset
  have ct := cut_tile_support f T
  have sum : cut f T + cut f V = f := by
    funext e
    by_cases z : f e = 0
    · simp [cut,z]
    by_cases h : e ∈ T <;> simp [cut,V,h,z]
  have ap : apart tiles (∅ : Family n k) (supp (cut f T)) (supp (cut f V)) := by
    rw [ct,cv]
    exact apart_tile sep m _
  have v : cut f V ∈ reps M k tiles A := rep_left sep (by rwa [add_comm,sum]) ap.symm
  obtain ⟨U,b,e⟩ := split_rep sep Q v
  have eq : supp (total U) = V := e ▸ cv
  have eq' : f = cut f T + total U := by rw [e,sum]
  have l := local_cut sep (mem_code.mp (mem_filter.mp r).1) sub m hit
  refine ⟨U,b,eq',l,by rw [e]; exact ap.1,?_⟩
  intro g hg
  have sg := support_part b hg
  rw [eq] at sg
  have strict : V ⊂ supp f := by
    obtain ⟨x,p,q⟩ := not_disjoint_iff.mp hit
    exact ⟨sdiff_subset,fun s => (mem_sdiff.mp (s p)).2 q⟩
  refine ⟨(card_le_card sg).trans_lt (card_lt_card strict),?_⟩
  intro no
  have one := (apart_iff.mpr no).mono (Subset.refl _) (ct.le.trans inter_subset_right)
  obtain ⟨two,add⟩ := remove_part b hg
  have combo := one.union two
  have all : supp g ∪ (supp (cut f T) ∪ supp (total (U.erase g))) = supp f := by
    rw [union_left_comm,← split_supp two.1,add,e,← split_supp ap.1,sum]
  have z := (conn.2 _ _ all combo).resolve_left (member b hg).2.1.ne_empty
  obtain ⟨x,p,q⟩ := not_disjoint_iff.mp hit
  have y : x ∈ supp (cut f T) := ct.symm ▸ mem_inter.mpr ⟨p,q⟩
  exact notMem_empty _ (z ▸ mem_union_left (supp (total (U.erase g))) y)

end
end Designs.Fourier
