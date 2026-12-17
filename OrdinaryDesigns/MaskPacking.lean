module

public import OrdinaryDesigns.MaskAdvance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

variable {P Q R : Family n k}

/-- A partial packing in the common sample X. Live rows are deliberately
separate from rows lost through collisions. The latter share one budget
over all prescriptions. -/
structure Frame (A : Family n t) (K X P : Family n k) (L : Family n t) (c : ℝ) : Prop where
  pack : IsPacking t P
  ok : P ⊆ K
  seen : P ⊆ X
  inside : L ⊆ A
  free : Disjoint L (covered t P)
  lost : (((A \ covered t P) \ L).card:ℝ) ≤ c

def addBlocks (K P : Family n k) (L : Family n t) (R Y : Family n k) :=
  P ∪ (active K L Y ∩ alone t R)

theorem Frame.packs (h : Frame A K X P L c) (R Y : Family n k) :
    IsPacking t (addBlocks K P L R Y) := by
  apply Finset.sup_le
  intro e _
  by_cases live : e ∈ L
  · have no : ∀ T ∈ P, ¬e.val ⊆ T.val :=
      fun T m z => disjoint_left.mp h.free live (Thin.cover_mem.mpr ⟨T,m,z⟩)
    have s : (addBlocks K P L R Y).filter (fun B => e.val ⊆ B.val) ⊆
        (alone t R).filter (fun B => e.val ⊆ B.val) := by
      intro B m
      obtain ⟨l,i⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨(mem_inter.mp
        ((mem_union.mp l).resolve_left (fun p => no _ p i))).2,i⟩
    exact (card_le_card s).trans ((degree_le_delta _ e).trans (alone_packs R t))
  have s : (addBlocks K P L R Y).filter (fun B => e.val ⊆ B.val) ⊆
      P.filter (fun B => e.val ⊆ B.val) := by
    intro B m
    obtain ⟨l,i⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨(mem_union.mp l).resolve_right
      (fun p => live ((mem_filter.mp (mem_inter.mp p).1).2.2 (in_trace.mpr i))),i⟩
  exact (card_le_card s).trans ((degree_le_delta _ e).trans h.pack)

theorem Frame.step (h : Frame A K X P L c) (sub : Y ⊆ R) :
    Frame A K (X ∪ alone t R) (addBlocks K P L R Y) (nextRows K L Y)
      (c + (k.choose t:ℝ)*(R \ alone t R).card) := by
  refine ⟨h.packs R Y,union_subset h.ok (fun _ m => (mem_filter.mp (mem_inter.mp m).1).2.1),
    union_subset_union h.seen inter_subset_right,sdiff_subset.trans h.inside,?_,?_⟩
  · apply disjoint_left.mpr
    intro e m a
    obtain ⟨l,v⟩ := mem_sdiff.mp m
    obtain ⟨B,b,u⟩ := Thin.cover_mem.mp a
    rcases mem_union.mp b with z|z
    · exact disjoint_left.mp h.free l (Thin.cover_mem.mpr ⟨B,z,u⟩)
    exact v (Thin.cover_mem.mpr ⟨B,(mem_inter.mp z).1,u⟩)
  have inc : (A \ covered t (addBlocks K P L R Y)) \ nextRows K L Y ⊆
      ((A \ covered t P) \ L) ∪ covered t (R \ alone t R) := by
    intro e m
    obtain ⟨a,v⟩ := mem_sdiff.mp m
    obtain ⟨g,z⟩ := mem_sdiff.mp a
    by_cases l : e ∈ L
    · have x : e ∈ covered t (active K L Y) := by
        by_contra no
        exact v (mem_sdiff.mpr ⟨l,no⟩)
      obtain ⟨B,b,u⟩ := Thin.cover_mem.mp x
      exact mem_union_right _ (Thin.cover_mem.mpr ⟨B,mem_sdiff.mpr
        ⟨sub (mem_filter.mp b).1,fun t => z (Thin.cover_mem.mpr
          ⟨B,mem_union_right _ (mem_inter.mpr ⟨b,t⟩),u⟩)⟩,u⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨g,fun r => z (Thin.cover_le subset_union_left r)⟩,l⟩)
  apply (Nat.cast_le.mpr ((card_le_card inc).trans (card_union_le _ _))).trans
  rw [Nat.cast_add,mul_comm]
  exact add_le_add h.lost (by exact_mod_cast Draw.rows_bound (t := t) (R \ alone t R))

theorem Frame.missing (h : Frame A K X P L c) :
    ((A \ covered t P).card:ℝ) ≤ L.card+c := by
  have z : A \ covered t P ⊆ L ∪ ((A \ covered t P) \ L) := by
    intro e m
    by_cases l : e ∈ L
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,l⟩)
  refine (Nat.cast_le.mpr ((card_le_card z).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add le_rfl h.lost

end
end Designs.Masks
