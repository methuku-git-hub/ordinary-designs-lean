module

public import OrdinaryDesigns.RoundTarget
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

abbrev Test (ι : Type) (n t : ℕ) := (ι × ι) ⊕ Face n t

def pairs (t : ℕ) (E : Finset ι) (u : ι → Face n k) :=
  (E ×ˢ E).filter fun z => z.1 ≠ z.2 ∧ z.2 ∈ neighbors t E u z.1

def tests (E : Finset ι) (u : ι → Face n k) (G : Family n t) : Finset (Test ι n t) :=
  (pairs t E u).image Sum.inl ∪ G.image Sum.inr

def relevant (E : Finset ι) (u : ι → Face n k) : Test ι n t → Finset ι
  | .inl z => {z.1,z.2}
  | .inr v => support E u v

def bad (E : Finset ι) (u : ι → Face n k) (p z : ℝ) : Test ι n t → Finset ι → Prop
  | .inl h => fun A => h.1 ∈ A ∧ h.2 ∈ A
  | .inr v => fun A => z ≤ |score E u v A - Coin.mean E p (score E u v)|

theorem uses (E : Finset ι) (u : ι → Face n k) (p z : ℝ) (e : Test ι n t) :
    Local.Uses (bad E u p z e) (relevant E u e) := by
  intro a h A
  cases e with
  | inl b =>
    have n₁ : b.1 ≠ a := fun h' => h (by simp [relevant,h'])
    have n₂ : b.2 ≠ a := fun h' => h (by simp [relevant,h'])
    simp [bad,n₁,n₂]
  | inr v =>
    simp only [bad,score,independent (show a ∉ support E u v from h)]

theorem tests_left : Sum.inl (i,j) ∈ tests E u G ↔
    (i ∈ E ∧ j ∈ E) ∧ i ≠ j ∧ j ∈ neighbors t E u i := by
  simp [tests,pairs]

theorem tests_right : Sum.inr v ∈ tests E u G ↔ v ∈ G := by
  simp [tests]

def conflicts (t : ℕ) (E : Finset ι) (u : ι → Face n k) (a : ι) : Finset (Test ι n t) :=
  (pairs t E u |>.filter fun h => a = h.1 ∨ a = h.2).image Sum.inl

theorem conflict_size (reg : Regular C ε D G F X E u)
    (pos : 0 ≤ D) (small : ε ≤ 1) (a : ι) :
    ((conflicts t E u a).card:ℝ) ≤ 4*b k t*D := by
  let S := (pairs t E u).filter fun h => a = h.1 ∨ a = h.2
  apply (Nat.cast_le.mpr (show (conflicts t E u a).card ≤ S.card from card_image_le)).trans
  by_cases ha : a ∈ E
  · let U := neighbors t E u a
    have sub : S ⊆ U.image (fun i => (a,i)) ∪ U.image (fun i => (i,a)) := by
      rintro ⟨i,j⟩ h
      obtain ⟨mem,h⟩ := mem_filter.mp h
      obtain ⟨he,_,ij⟩ := mem_filter.mp mem
      rcases h with h|h
      · change a = i at h
        subst i
        exact mem_union_left _ (mem_image.mpr ⟨j,ij,rfl⟩)
      change a = j at h
      subst j
      exact mem_union_right _ (mem_image.mpr ⟨i,symmetry (mem_product.mp he).1 ij,rfl⟩)
    have cmp := ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add card_image_le card_image_le)
    apply (Nat.cast_le.mpr cmp).trans
    rw [Nat.cast_add]
    unfold U
    linarith only [neighbor_size reg pos small ha]
  have no : S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro h hh
    obtain ⟨mem,eq⟩ := mem_filter.mp hh
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp mem).1
    exact ha (eq.elim (fun q => q.symm ▸ l) (fun q => q.symm ▸ r))
  rw [no,card_empty,Nat.cast_zero]
  positivity

end
end Designs.Round
