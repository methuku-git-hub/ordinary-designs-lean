module

public import OrdinaryDesigns.PatternTail
public import OrdinaryDesigns.DenseCandidates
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

open Pattern Balance Extension
variable {C J : ℕ} {T : Face n k} {B : Family n t} {F : Family n k}

def picked (r : ℕ) (tiles : Finset (Family n t)) (X : Family n t) :=
  X.filter fun e => (expand tiles {e} ∩ X).card ≤ r

theorem picked_sub (r : ℕ) (tiles : Finset (Family n t)) (X : Family n t) :
    picked r tiles X ⊆ X := filter_subset _ _

theorem cap (k : ℕ) (tiles : Finset (Family n t)) (X : Family n t) :
    RowCap k tiles (picked (b k t) tiles X) := by
  intro T m
  rcases eq_empty_or_nonempty (T ∩ picked (b k t) tiles X) with z|ne
  · rw [z,card_empty]; exact Nat.zero_le _
  obtain ⟨e,s⟩ := ne
  obtain ⟨i,u⟩ := mem_inter.mp s
  have inc : T ⊆ expand tiles {e} := fun x h => mem_union_right _ (mem_biUnion.mpr
    ⟨T,mem_filter.mpr ⟨m,not_disjoint_iff.mpr ⟨_,mem_singleton_self _,i⟩⟩,h⟩)
  exact (card_le_card (inter_subset_inter inc (picked_sub _ _ _))).trans (mem_filter.mp u).2

theorem in_expand (e : Face n t) (h : e ∈ W) : expand tiles {e} ⊆ expand tiles W := by
  have a := singleton_subset_iff.mpr h
  exact union_subset_union a (biUnion_subset_biUnion_of_subset_left _ fun T m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,fun d => (mem_filter.mp m).2 (d.mono_left a)⟩)

theorem unaffected (r : ℕ) (x : Face n t) (out : x ∉ expand tiles W) (X : Family n t)
    (m : e ∈ W) :
    e ∈ picked r tiles (insert x X) ↔ e ∈ picked r tiles X := by
  have no : x ∉ expand tiles {e} := fun j => out (in_expand e m j)
  have ne : e ≠ x := fun h => out (mem_union_left _ (h ▸ m))
  have eq : expand tiles {e} ∩ insert x X = expand tiles {e} ∩ X := by
    ext y
    by_cases h : y = x <;> simp [h,no]
  simp [picked,eq,ne]

theorem success (r : ℕ) (size : W.card ≤ r) (X : Family n t) (inc : W ⊆ X)
    (no : Disjoint (expand tiles W \ W) X) :
    W ⊆ picked r tiles X := by
  intro e h
  refine mem_filter.mpr ⟨inc h,(card_le_card ?_).trans size⟩
  intro y m
  obtain ⟨a,z⟩ := mem_inter.mp m
  exact by_contra fun out => disjoint_left.mp no
    (mem_sdiff.mpr ⟨in_expand e h a,out⟩) z

def chance (k t h : ℕ) (p : ℝ) := p^b k t*(1-p)^((1+h^t)*b k t)

theorem can_pick (k : ℕ) (sep : SeparateTiles tiles) (sh : Shape h tiles)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (sub : W ⊆ A) (size : W.card ≤ b k t) :
    chance k t h p ≤ pr A p (fun X => W ⊆ picked (b k t) tiles X) := by
  let R := (expand tiles W \ W) ∩ A
  have cap : R.card ≤ (1+h^t)*b k t :=
    (card_le_card (inter_subset_left.trans sdiff_subset)).trans
      ((expand_bound sep (fun _ m => tile_size_bound sh m) _).trans (Nat.mul_le_mul_left _ size))
  let f := fun X => W ⊆ X
  let g := fun X => Disjoint R X
  apply le_trans _ (pr_mono hp hp' (f := fun X => f X ∧ g X) ?_)
  · rw [pr_independent A p f g ?_]
    · unfold f g
      rw [Lopsided.specified p sub,Round.absent p (show R ⊆ A from inter_subset_right)]
      exact mul_le_mul (pow_le_pow_of_le_one hp hp' size)
        (pow_le_pow_of_le_one (by linarith) (by linarith) cap)
        (pow_nonneg (by linarith) _) (pow_nonneg hp _)
    intro x _
    by_cases m : x ∈ W
    · have no : x ∉ R := fun i => (mem_sdiff.mp (mem_inter.mp i).1).2 m
      exact Or.inr fun X => by simp [g,disjoint_insert_right,no]
    exact Or.inl fun X => ⟨fun s y a => (mem_insert.mp (s a)).resolve_left
      (fun h => m (h ▸ a)),fun s => s.trans (subset_insert _ _)⟩
  intro X x m
  exact success _ size X m.1 (disjoint_left.mpr fun i h j =>
    disjoint_left.mp m.2 (mem_inter.mpr ⟨h,x j⟩) j)

theorem can_skip (k : ℕ) (tiles : Finset (Family n t)) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (sub : W ⊆ A) (size : W.card ≤ b k t) :
    1-b k t*p ≤ pr A p (fun X => Disjoint W (picked (b k t) tiles X)) := by
  apply le_trans _ (pr_mono hp hp' (f := fun X => Disjoint W X)
    (fun X _ z => z.mono_right (picked_sub _ _ _)))
  rw [Round.absent p sub,sub_eq_add_neg 1 p]
  apply le_trans _ (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -p) W.card)
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (W.card:ℝ) ≤ b k t) hp]

end
end Designs.Trimming
