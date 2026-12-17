module

public import OrdinaryDesigns.JoinRepair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Designs.Reserve
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n k t : ℕ} {A V W P J : Family n t} {Q X F : Family n k}
  {tiles : Finset (Family n t)}

/-- Each tile has its own local divisibility conditions. -/
def Tilewise (k : ℕ) (tiles : Finset (Family n t)) (W : Family n t) : Prop :=
  ∀ T ∈ tiles, Divisible k (loadOf (W ∩ T))

/-- The sampled family supports every assignment of divisible states, including
the empty state on each tile discarded after sampling. -/
def Universal (tiles : Finset (Family n t)) (A J : Family n t) (F X : Family n k) : Prop :=
  ∀ W ⊆ A, Tilewise k tiles W → Fill (loadOf (J ∪ W)) F X

/-- The subset-sum conclusion on the surviving tiles. -/
def Adjust (tiles : Finset (Family n t)) (A : Family n t) (Q : Family n k) : Prop :=
  ∀ V ⊆ A, covered t Q ⊆ V → Divisible k (loadOf V) →
    ∃ S ⊆ Q, Tilewise k tiles (V \ covered t S)

theorem fill_div (h : Fill (loadOf J) F X) : Divisible k (loadOf J) := by
  obtain ⟨D,_,_,eq⟩ := h
  intro j hj U
  simp_rw [← eq]
  rw [flag_count D U hj.le]
  exact Nat.dvd_mul_left _ _

theorem empty_states (support : Universal tiles A J F X) : Divisible k (loadOf J) := by
  have h : Tilewise k tiles (∅ : Family n t) := by
    intro T _ j _ U
    simp [loadOf]
  simpa using fill_div (support ∅ (empty_subset _) h)

theorem div_right (dj : Disjoint J V) (h : Divisible k (loadOf (J ∪ V)))
    (base : Divisible k (loadOf J)) : Divisible k (loadOf V) := by
  have add : loadOf (J ∪ V) = fun e => loadOf J e + loadOf V e := by
    funext e
    by_cases a : e ∈ J
    · simp [loadOf,a,disjoint_left.mp dj a]
    simp [loadOf,a]
  intro j hj U
  have s := h j hj U
  rw [add,sum_add_distrib] at s
  exact (Nat.dvd_add_iff_right (base j hj U)).mpr s

theorem discard_tiles {kept : Finset (Family n t)}
    (sub : V ⊆ A) (del : ∀ T ∈ tiles, T ∉ kept → Disjoint V T)
    (support : Universal tiles A J F X) : Universal kept V J F X := by
  intro W hw good
  apply support W (hw.trans sub)
  intro T hT
  by_cases a : T ∈ kept
  · exact good T a
  have z : W ∩ T = ∅ := disjoint_iff_inter_eq_empty.mp ((del T hT a).mono_left hw)
  intro j _ U
  simp [z,loadOf]

/-- Section 13, property (b). The sampled family X and the available packing Q
are fixed before the arbitrary subset U of the ports is specified. -/
theorem assemble (ht : t ≤ k) (dj : Disjoint J A)
    (support : Universal tiles A J F X)
    (sub : P ⊆ A) (sep : Disjoint P (covered t Q))
    (leg : Q ⊆ legal A F) (pack : IsPacking t Q) (adj : Adjust tiles A Q) :
    Absorbs (J ∪ A) P F (X ∪ Q) := by
  refine ⟨sub.trans subset_union_right,?_⟩
  intro U hu div
  let V := A \ U
  have eq : (J ∪ A) \ U = J ∪ V := by
    ext e
    by_cases h : e ∈ J
    · have no : e ∉ U := fun u => disjoint_left.mp dj h (sub (hu u))
      simp [h,no]
    simp [V,h]
  rw [eq] at div ⊢
  have inside : V ⊆ A := sdiff_subset
  have alive : covered t Q ⊆ V := fun _ he =>
    mem_sdiff.mpr ⟨Repair.legal_rows leg he,fun u => disjoint_right.mp sep he (hu u)⟩
  have dvd := div_right (dj.mono_right inside) div (empty_states support)
  obtain ⟨S,hs,states⟩ := adj V inside alive dvd
  have ok : S ⊆ legal V F := by
    intro T hT
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (leg (hs hT))).2.1,
      fun e he => alive (Thin.cover_mem.mpr ⟨T,hs hT,he⟩)⟩
  have small : IsPacking t S := by
    apply Finset.sup_le
    intro e _
    exact (degree_mono hs e.val).trans ((degree_le_delta Q e).trans pack)
  have step := Partial.keep (dj.mono_right inside).symm sdiff_subset
    (Repair.partial_pack ok hs small)
  have finish := support _ (sdiff_subset.trans inside) states
  rw [union_comm X Q]
  exact step.combine ht (fun e => by unfold loadOf; split <;> omega) finish

end
end Designs.Reserve
