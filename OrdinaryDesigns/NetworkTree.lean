module

public import OrdinaryDesigns.NetworkMass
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

theorem singleton (s : α → Finset β) (i : α) : Linked s {i} := by
  refine ⟨singleton_nonempty _,?_⟩
  intro Y Z eq d _
  by_cases e : Y = ∅
  · exact Or.inl e
  right
  obtain ⟨a,m⟩ := nonempty_iff_ne_empty.mpr e
  apply eq_empty_of_forall_notMem
  intro b n
  have x : a = i := mem_singleton.mp (eq ▸ mem_union_left Z m)
  have y : b = i := mem_singleton.mp (eq ▸ mem_union_right Y n)
  exact disjoint_left.mp d m ((y.trans x.symm) ▸ n)

theorem Linked.side (a : Linked s X) (sub : X ⊆ Y ∪ Z) (d : Disjoint Y Z)
    (sep : Disjoint (Y.biUnion s) (Z.biUnion s)) : X ⊆ Y ∨ X ⊆ Z := by
  have eq : X ∩ Y ∪ X ∩ Z = X := by rw [← inter_union_distrib_left,inter_eq_left.mpr sub]
  have h := a.2 _ _ eq (d.mono inter_subset_right inter_subset_right)
    (sep.mono (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
      (biUnion_subset_biUnion_of_subset_left _ inter_subset_right))
  rcases h with h|h
  · rw [h,empty_union] at eq; exact Or.inr (inter_eq_left.mp eq)
  rw [h,union_empty] at eq; exact Or.inl (inter_eq_left.mp eq)

theorem Linked.union (a : Linked s X) (b : Linked s Y)
    (touch : ¬ Disjoint (X.biUnion s) (Y.biUnion s)) : Linked s (X ∪ Y) := by
  refine ⟨a.1.mono subset_union_left,?_⟩
  intro V W eq d sep
  have l := a.side (by rw [eq]; exact subset_union_left) d sep
  have r := b.side (by rw [eq]; exact subset_union_right) d sep
  have first (h : X ∪ Y ⊆ V) : W = ∅ := eq_empty_of_forall_notMem fun _ m =>
    disjoint_right.mp d m (h (eq ▸ mem_union_right _ m))
  have snd (h : X ∪ Y ⊆ W) : V = ∅ := eq_empty_of_forall_notMem fun _ m =>
    disjoint_left.mp d m (h (eq ▸ mem_union_left _ m))
  rcases l with l|l <;> rcases r with r|r
  · exact Or.inr (first (union_subset l r))
  · exact False.elim (touch (sep.mono (biUnion_subset_biUnion_of_subset_left _ l)
      (biUnion_subset_biUnion_of_subset_left _ r)))
  · exact False.elim (touch (sep.symm.mono (biUnion_subset_biUnion_of_subset_left _ l)
      (biUnion_subset_biUnion_of_subset_left _ r)))
  exact Or.inl (snd (union_subset l r))

theorem Linked.insert {j : α} (h : Linked s X) (m : j ∈ X)
    (touch : ¬ Disjoint (s j) (s i)) : Linked s (insert i X) := by
  have d : ¬Disjoint (X.biUnion s) (({i} : Finset α).biUnion s) := by
    rw [singleton_biUnion]
    exact fun bad => touch (bad.mono_left (subset_biUnion_of_mem s m))
  simpa using h.union (singleton s i) d

/-- A connecting collection needs fewer auxiliary objects than original
objects, regardless of the number of available witnesses. -/
theorem span (a : X.Nonempty)
    (bridge : ∀ Y ⊆ X, Y.Nonempty → Y ≠ X →
      ∃ z ∈ D, ∃ x ∈ Y, ∃ y ∈ X \ Y, ¬ Disjoint (s x) (s z) ∧ ¬Disjoint (s z) (s y)) :
    ∃ B ⊆ D, B.card < X.card ∧ Linked s (X ∪ B) := by
  let R := X.powerset.filter fun Y => Y.Nonempty ∧
    ∃ B ⊆ D, B.card < Y.card ∧ Linked s (Y ∪ B)
  obtain ⟨x,m⟩ := a
  have init : {x} ∈ R := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),
    singleton_nonempty _,∅,empty_subset _,by simp,by simpa using singleton s x⟩
  obtain ⟨Y,mY,max⟩ := exists_max_image R Finset.card ⟨_,init⟩
  obtain ⟨sub,ne,B,b,c,h⟩ := mem_filter.mp mY
  by_cases e : Y = X
  · exact e ▸ (show ∃ B ⊆ D, B.card < Y.card ∧ Linked s (Y ∪ B) from ⟨B,b,c,h⟩)
  obtain ⟨z,hz,x,hx,y,hy,p,q⟩ := bridge Y (mem_powerset.mp sub) ne e
  have conn := (h.insert (mem_union_left B hx) p).insert (mem_insert_self _ _) q
  have hy' := mem_sdiff.mp hy
  have hit : insert y Y ∈ R := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy'.1 (mem_powerset.mp sub)),
      insert_nonempty _ _,insert z B,insert_subset hz b,?_,?_⟩
    · rw [card_insert_of_notMem hy'.2]
      exact (card_insert_le _ _).trans_lt (Nat.succ_lt_succ c)
    rwa [insert_union,union_insert]
  have z := max _ hit
  rw [card_insert_of_notMem hy'.2] at z
  omega

end
end Designs.Network
