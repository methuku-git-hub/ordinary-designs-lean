module

public import OrdinaryDesigns.RetainedDetection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

theorem force {α : Type} [DecidableEq α] {S E : Finset α} (sub : S ⊆ E)
    (p : ℝ) (f : Finset α → Prop) :
    pr E p (fun B => S ⊆ B ∧ f B) = p^S.card * pr E p (fun B => f (S ∪ B)) := by
  have e : pr E p (fun B => S ⊆ B ∧ f B) =
      pr E p (fun B => S ⊆ B ∧ f (S ∪ B)) := by
    refine pr_congr fun B _ => and_congr_right fun s => ?_
    rw [union_eq_right.mpr s]
  rw [e,pr_independent E p (fun B => S ⊆ B) (fun B => f (S ∪ B)) ?_,
    Lopsided.specified p sub]
  intro i _
  by_cases m : i ∈ S
  · exact Or.inr fun B => by rw [union_insert,insert_eq_of_mem (mem_union_left _ m)]
  exact Or.inl fun B => ⟨fun s j a => (mem_insert.mp (s a)).resolve_left
    (fun eq => m (eq ▸ a)),fun s => s.trans (subset_insert _ _)⟩

def totalDegree (K : Family n k) (W : Family n t) (Q : Family n k) : ℝ :=
  ∑ e ∈ W, ((Draw.star K e ∩ Q).card : ℝ)

theorem total_eq (sub : Q ⊆ K) (W : Family n t) :
    totalDegree K W Q = ∑ e ∈ W, (degree Q e.val:ℝ) := by
  apply sum_congr rfl
  intro e _
  have eq : Draw.star K e ∩ Q = Draw.star Q e := by
    ext T
    simp only [Draw.star,mem_inter,mem_filter]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨sub a.1,a.2⟩,a.1⟩⟩
  rw [eq]
  rfl

theorem expected (K : Family n k) (W : Family n t) (p : ℝ) :
    Coin.mean K p (totalDegree K W) = ∑ e ∈ W, (degree K e.val:ℝ)*p := by
  unfold totalDegree
  rw [Coin.expectation_sum]
  exact sum_congr rfl fun e _ => Lopsided.average p (filter_subset _ _)

theorem one_change {α : Type} [da : DecidableEq α] (S : Finset α) :
    Coin.LocalChange S 1 (fun D => ((S ∩ D).card : ℝ)) := by
  rw [show da = (fun a b => Classical.propDecidable (a=b)) from Subsingleton.elim _ _]
  exact Lopsided.one_change S

theorem total_change (K : Family n k) (W : Family n t) :
    Coin.LocalChange (around K W) (b k t) (totalDegree K W) := by
  intro T Q
  unfold totalDegree
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := W) fun e _ =>
    one_change (Draw.star K e) T Q).trans
  let U := W.filter fun e => T ∈ Draw.star K e
  apply le_trans (b := (U.card:ℝ))
  · have eq : (∑ e ∈ W, if T ∈ Draw.star K e then (1:ℝ) else 0) = U.card := by
      rw [sum_boole]
    rw [← eq]
    apply sum_le_sum
    intro i _
    by_cases h : T ∈ Draw.star K i <;> simp [h]
  split
  · have sub : U ⊆ covered t {T} := fun e h => Thin.cover_mem.mpr
      ⟨_,mem_singleton_self _,(mem_filter.mp (mem_filter.mp h).2).2⟩
    exact Nat.cast_le.mpr ((card_le_card sub).trans (single_size _ _))
  next no =>
    have van : U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e m
      obtain ⟨i,j⟩ := mem_filter.mp m
      obtain ⟨z,w⟩ := mem_filter.mp j
      exact no (mem_filter.mpr ⟨z,not_disjoint_iff.mpr
        ⟨e,i,Thin.cover_mem.mpr ⟨_,mem_singleton_self _,w⟩⟩⟩)
    simp [van]

end
end Designs.Trimming
