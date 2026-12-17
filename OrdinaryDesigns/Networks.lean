module

public import OrdinaryDesigns.RootedMass
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Network
open Finset Real Polymer
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β] {s : α → Finset β}
  {X Y Z D : Finset α} {i : α}

/-- A collection of sets is connected if it has no nontrivial separation
into subcollections using disjoint sites. -/
def Linked (s : α → Finset β) (X : Finset α) :=
  X.Nonempty ∧ ∀ Y Z, Y ∪ Z = X → Disjoint Y Z →
    Disjoint (Y.biUnion s) (Z.biUnion s) → Y = ∅ ∨ Z = ∅

def components (s : α → Finset β) (X : Finset α) (F : Finset (Finset α)) :=
  F.biUnion id = X ∧ (∀ Y ∈ F, Linked s Y) ∧
    ∀ Y ∈ F, ∀ Z ∈ F, Y ≠ Z → Disjoint Y Z ∧ Disjoint (Y.biUnion s) (Z.biUnion s)

variable {F G : Finset (Finset α)}

theorem components.sub (a : components s X F) (m : Y ∈ F) : Y ⊆ X := by
  rw [← a.1]
  exact fun _ h => mem_biUnion.mpr ⟨_,m,h⟩

theorem components.merge (a : components s X F) (b : components s Y G)
    (d : Disjoint X Y) (e : Disjoint (X.biUnion s) (Y.biUnion s)) :
    components s (X ∪ Y) (F ∪ G) := by
  have pair (Z) (m : Z ∈ F) (W) (n : W ∈ G) :
      Disjoint Z W ∧ Disjoint (Z.biUnion s) (W.biUnion s) :=
    ⟨d.mono (a.sub m) (b.sub n),
      e.mono (biUnion_subset_biUnion_of_subset_left _ (a.sub m))
        (biUnion_subset_biUnion_of_subset_left _ (b.sub n))⟩
  refine ⟨by rw [union_biUnion,a.1,b.1],fun Z m =>
    (mem_union.mp m).elim (a.2.1 Z) (b.2.1 Z),?_⟩
  intro Z m W n ne
  rcases mem_union.mp m with u|u <;> rcases mem_union.mp n with v|v
  · exact a.2.2 Z u W v ne
  · exact pair _ u _ v
  · exact ⟨(pair _ v _ u).1.symm,(pair _ v _ u).2.symm⟩
  exact b.2.2 Z u W v ne

theorem split (s : α → Finset β) (X : Finset α) : ∃ F, components s X F := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases eq_empty_or_nonempty X with rfl|ne
    · exact ⟨∅,by simp [components]⟩
    by_cases h : Linked s X
    · exact ⟨{X},by simp [components,h]⟩
    simp only [Linked,ne,true_and] at h
    push Not at h
    obtain ⟨Y,Z,rfl,d,e,y,z⟩ := h
    have lt {A B : Finset α} (a : Disjoint A B) (b : B.Nonempty) : A ⊂ A ∪ B := by
      obtain ⟨p,m⟩ := b
      exact ⟨subset_union_left,fun c => disjoint_right.mp a m (c (mem_union_right _ m))⟩
    obtain ⟨F,f⟩ := ih _ (lt d z)
    obtain ⟨G,g⟩ := ih _ (by rw [union_comm]; exact lt d.symm y : Z ⊂ Y ∪ Z)
    exact ⟨_,f.merge g d e⟩

theorem components.product (a : components s X F) (w : α → ℝ) :
    (∏ i ∈ X, w i) = ∏ Y ∈ F, ∏ i ∈ Y, w i := by
  rw [← a.1]
  exact prod_biUnion fun _ m _ n ne => (a.2.2 _ m _ n ne).1

theorem touches (h : Linked s X) (m : i ∈ X) (a : components s (X.erase i) F)
    (u : Y ∈ F) : ¬Disjoint (Y.biUnion s) (s i) := by
  intro no
  let Z := insert i ((F.erase Y).biUnion id)
  have eq : Y ∪ Z = X := by
    have e : (insert Y (F.erase Y)).biUnion id = X.erase i := by rw [insert_erase u,a.1]
    rw [biUnion_insert,id_eq] at e
    unfold Z
    rw [union_insert,e,insert_erase m]
  have d : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro j jy jz
    rcases mem_insert.mp jz with rfl|b
    · exact notMem_erase _ _ (a.sub u jy)
    obtain ⟨W,w,q⟩ := mem_biUnion.mp b
    exact disjoint_left.mp (a.2.2 _ (mem_erase.mp w).2 _ u (mem_erase.mp w).1).1 q jy
  have e : Disjoint (Y.biUnion s) (Z.biUnion s) := by
    apply disjoint_left.mpr
    intro x xy xz
    obtain ⟨j,jz,xj⟩ := mem_biUnion.mp xz
    rcases mem_insert.mp jz with rfl|b
    · exact disjoint_left.mp no xy xj
    obtain ⟨W,w,q⟩ := mem_biUnion.mp b
    exact disjoint_left.mp (a.2.2 _ (mem_erase.mp w).2 _ u (mem_erase.mp w).1).2
      (mem_biUnion.mpr ⟨j,q,xj⟩) xy
  have z := (h.2 _ _ eq d e).resolve_left (a.2.1 _ u).1.ne_empty
  exact (show Z.Nonempty from ⟨i,mem_insert_self _ _⟩).ne_empty z

end
end Designs.Network
