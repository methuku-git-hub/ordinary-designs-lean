module

public import OrdinaryDesigns.MaskCoupling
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

variable [Fintype α] [Fintype β] [DecidableEq γ]
  {V U : Finset γ} {z : γ} {D : Die α} {E : Die β} {X : α → Finset γ}

def extend (z : γ) (X : α → Finset γ) (P : β → Prop) (i : α × β) :=
  if P i.2 then insert z (X i.1) else X i.1

omit [Fintype α] [Fintype β] in
theorem extend_sub (h : ∀ i, X i ⊆ V) (P : β → Prop) (i : α × β) :
    extend z X P i ⊆ insert z V := by
  unfold extend
  split
  · exact insert_subset_insert _ (h _)
  exact (h _).trans (subset_insert _ _)

omit [Fintype α] [Fintype β] in
theorem extend_mono {Y : α → Finset γ} {P Q : β → Prop}
    (h : ∀ i, X i ⊆ Y i) (pq : ∀ i, P i → Q i) (i : α × β) :
    extend z X P i ⊆ extend z Y Q i := by
  unfold extend
  by_cases p : P i.2
  · rw [ite_eq_left p,ite_eq_left (pq _ p)]
    exact insert_subset_insert _ (h _)
  rw [ite_eq_right p]
  split
  · exact (h _).trans (subset_insert _ _)
  exact h _

theorem erase_subset_iff : U.erase z ⊆ V ↔ U ⊆ insert z V := by
  constructor
  · intro h x m
    by_cases l : x = z
    · exact mem_insert.mpr (.inl l)
    exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨l,m⟩)))
  exact fun h _ m => (mem_insert.mp (h (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1

theorem extend_has (m : z ∉ V) (sub : ∀ i, X i ⊆ V) (P : β → Prop)
    (pr : E.prob P = p)
    (h : ∀ U ⊆ V, D.prob (fun i => U ⊆ X i) = p^U.card)
    (l : U ⊆ insert z V) :
    (D.prod E).prob (fun i => U ⊆ extend z X P i) = p^U.card := by
  by_cases u : z ∈ U
  · have v : U.erase z ⊆ V := erase_subset_iff.mpr l
    have eq : ∀ i, U ⊆ extend z X P i ↔ U.erase z ⊆ X i.1 ∧ P i.2 := by
      intro i
      unfold extend
      split
      · rename_i p
        simp only [p,and_true,erase_subset_iff]
      rename_i p
      exact iff_of_false (fun a => m (sub _ (a u))) (fun a => p a.2)
    rw [(D.prod E).same eq,D.both E (fun i => U.erase z ⊆ X i) P,h _ v,pr,
      ← pow_succ,card_erase_add_one u]
  have v : U ⊆ V := fun _ q => (mem_insert.mp (l q)).resolve_left (by rintro rfl; contradiction)
  have eq : ∀ i, U ⊆ extend z X P i ↔ U ⊆ X i.1 := by
    intro i
    unfold extend
    split
    · rw [← erase_subset_iff,erase_eq_of_notMem u]
    rfl
  rw [(D.prod E).same eq,D.first E (fun i => U ⊆ X i),h _ v]

theorem extend_miss (m : z ∉ V) (sub : ∀ i, X i ⊆ V) (P : β → Prop)
    {w : γ → ℝ} (pr : E.prob (fun i => ¬P i) = exp (-(a*w z)))
    (h : ∀ U ⊆ V, D.prob (fun i => Disjoint U (X i)) = exp (-(a*∑ z ∈ U, w z)))
    (l : U ⊆ insert z V) :
    (D.prod E).prob (fun i => Disjoint U (extend z X P i)) = exp (-(a*∑ z ∈ U, w z)) := by
  by_cases u : z ∈ U
  · have v : U.erase z ⊆ V := erase_subset_iff.mpr l
    have eq : ∀ i, Disjoint U (extend z X P i) ↔ Disjoint (U.erase z) (X i.1) ∧ ¬P i.2 := by
      intro i
      have nz : z ∉ X i.1 := fun j => m (sub _ j)
      have q : Disjoint U (X i.1) ↔ Disjoint (U.erase z) (X i.1) := by
        conv => lhs; rw [← insert_erase u,disjoint_insert_left]
        simp [nz]
      unfold extend
      split
      · rename_i h
        simp [u,h]
      rename_i h
      simp [q,h]
    rw [(D.prod E).same eq,D.both E (fun i => Disjoint (U.erase z) (X i)) (fun i => ¬P i),
      h _ v,pr,← exp_add,← sum_erase_add U w u,mul_add,neg_add]
  have v : U ⊆ V := fun _ q => (mem_insert.mp (l q)).resolve_left (by rintro rfl; contradiction)
  have eq : ∀ i, Disjoint U (extend z X P i) ↔ Disjoint U (X i.1) := by
    intro i
    unfold extend
    split
    · simp [disjoint_insert_right,u]
    rfl
  rw [(D.prod E).same eq,D.first E (fun i => Disjoint U (X i)),h _ v]

end
end Designs.Masks
