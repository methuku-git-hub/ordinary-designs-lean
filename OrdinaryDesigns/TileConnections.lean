module

public import OrdinaryDesigns.TestedTiles
public import OrdinaryDesigns.NetworkTree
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

variable {K : Family n k}

def atoms (M k : ℕ) [NeZero M] (tiles : Finset (Family n t)) :=
  tiles.biUnion (localWords M k)

theorem is_atom (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T)
    (a : f ∈ reps M k tiles A) (conn : Linked tiles (∅ : Family n k) (supp f)) :
    f ∈ atoms M k tiles := by
  obtain ⟨e,he⟩ := conn.1
  obtain ⟨T,hT,m⟩ := cover e (rep_support a he)
  have hit := not_disjoint_iff.mpr ⟨e,he,m⟩
  have h : supp f ⊆ A ∩ T := conn.left (by
    intro x m
    by_cases hx : x ∈ T
    · exact mem_union_left _ (mem_inter.mpr ⟨rep_support a m,hx⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨rep_support a m,hx⟩))
    (apart_tile sep hT A) (not_disjoint_iff.mpr ⟨e,he,mem_inter.mpr ⟨rep_support a he,m⟩⟩)
  have eq : cut f T = f := by
    funext x
    by_cases hx : x ∈ T
    · simp [cut,hx]
    have z : f x = 0 := by_contra fun nz => hx (mem_inter.mp (h (mem_supp.mpr nz))).2
    simp [cut,hx,z]
  exact mem_biUnion.mpr ⟨T,hT,eq ▸ local_cut sep (mem_code.mp (mem_filter.mp a).1)
    (sub T hT) hT hit⟩

theorem tile_bridge (a : U ∈ clusters M tiles A (∅ : Family n k))
    (conn : Linked tiles Q (supp (total U))) (s : S ⊆ U) (ne : S.Nonempty) (lt : S ≠ U) :
    ∃ T ∈ Q, ∃ f ∈ S, ∃ g ∈ U \ S, ¬Disjoint (supp f) (covered t {T}) ∧
      ¬Disjoint (covered t {T}) (supp g) := by
  have d (f) (m : f ∈ S) (g) (u : g ∈ U \ S) :=
    (cluster_iff.mp a).2 f (s m) g (mem_sdiff.mp u).1
      (fun e => (mem_sdiff.mp u).2 (e ▸ m))
  have eq : S.biUnion supp ∪ (U \ S).biUnion supp = supp (total U) := by
    rw [← union_biUnion,union_sdiff_of_subset s,support_total a]
  have pos (V) (h : V ⊆ U) (v : V.Nonempty) : V.biUnion supp ≠ ∅ := by
    obtain ⟨f,m⟩ := v
    exact ((member a (h m)).2.1.mono (subset_biUnion_of_mem _ m)).ne_empty
  have neg := (sdiff_nonempty.mpr (show ¬U ⊆ S from fun h => lt (Subset.antisymm s h)))
  have bad : ¬apart tiles Q (S.biUnion supp) ((U \ S).biUnion supp) :=
    fun h => pos _ sdiff_subset neg ((conn.2 _ _ eq h).resolve_left (pos _ s ne))
  by_contra! none
  apply bad
  constructor
  · refine disjoint_left.mpr fun x m u => ?_
    obtain ⟨f,m,i⟩ := mem_biUnion.mp m
    obtain ⟨g,u,j⟩ := mem_biUnion.mp u
    exact disjoint_left.mp (d _ m _ u).1 i j
  constructor
  · intro T h
    apply or_iff_not_imp_left.mpr
    intro overlap
    obtain ⟨x,mx,xt⟩ := not_disjoint_iff.mp overlap
    obtain ⟨f,m,i⟩ := mem_biUnion.mp mx
    refine disjoint_left.mpr fun y my yt => ?_
    obtain ⟨g,u,j⟩ := mem_biUnion.mp my
    exact disjoint_left.mp (((d _ m _ u).2.1 _ h).resolve_left
      (not_disjoint_iff.mpr ⟨x,i,xt⟩)) j yt
  intro T h
  apply or_iff_not_imp_left.mpr
  intro overlap
  obtain ⟨x,mx,xt⟩ := not_disjoint_iff.mp overlap
  obtain ⟨f,m,i⟩ := mem_biUnion.mp mx
  refine disjoint_left.mpr fun y my yt => ?_
  obtain ⟨g,u,j⟩ := mem_biUnion.mp my
  exact disjoint_left.mp (none T h f m g u (not_disjoint_iff.mpr ⟨x,i,xt⟩)) yt j

end
end Designs.Fourier
