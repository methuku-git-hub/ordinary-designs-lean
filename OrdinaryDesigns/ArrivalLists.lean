module

public import OrdinaryDesigns.MergeSamples
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Poisson
open Finset Real Filter Topology Draw
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [DecidableEq β] {A : Finset β} {i : β}
  {f g : Finset β → Prop} {x u p R : ℝ} {m : ℕ}

variable {n k t : ℕ} {K : Family n k} {S : Family n t} {e : Face n t} {F : Family n k → Prop}

def label (k : ℕ) (e : Face n t) : Candidate k e ↪ Face n k := ⟨Subtype.val,Subtype.val_injective⟩

def draw (S : Family n t) (y : Lists n k t m) :=
  S.biUnion fun e => occupied (label k e) (y e)

def pool (ht : t ≤ k) (K : Family n k) (S : Family n t) :=
  K.filter fun T => Sampling.root ht T ∈ S

theorem card_at (ht : t ≤ k) (e : Face n t) : Fintype.card (Candidate k e) = B n k t :=
  (Fintype.card_congr (Sampling.alphabet ht e)).trans (Fintype.card_fin _)

theorem local_pool (ht : t ≤ k) (K : Family n k) (e : Face n t) :
    pool ht K {e} ⊆ univ.image (label k e) := by
  intro T m
  have eq := mem_singleton.mp (mem_filter.mp m).2
  exact mem_image.mpr ⟨⟨T,eq ▸ Sampling.incident ht T⟩,mem_univ _,rfl⟩

theorem combine_pool (ht : t ≤ k) (K : Family n k) (ofree : e ∉ S) :
    pool ht K {e} ∪ pool ht K S = pool ht K (insert e S) ∧
      Disjoint (pool ht K {e}) (pool ht K S) := by
  constructor
  · ext T
    simp [pool,and_or_left]
  apply disjoint_left.mpr
  intro T m i
  exact ofree ((mem_singleton.mp (mem_filter.mp m).2) ▸ (mem_filter.mp i).2)

theorem draw_update (y : Lists n k t m) (ofree : e ∉ S) (a : Fin m → Candidate k e) :
    draw (insert e S) (Function.update y e a) = occupied (label k e) a ∪ draw S y := by
  rw [draw,biUnion_insert,Function.update_self]
  congr 1
  apply biUnion_congr rfl
  intro f j
  rw [Function.update_of_ne (show f ≠ e from fun h => ofree (h ▸ j))]

theorem compare_pools (ht : t ≤ k) (hn : k ≤ n) (K : Family n k) (m : ℕ)
    (rp : 1 ≤ R) (z : 0 ≤ x) (S : Family n t) (d : Down F) :
    Draw.chance (fun y : Lists n k t m => F (draw S y)) ≤
      pr (pool ht K S) (tick x) F + S.card*extra (B n k t) m R x := by
  have letters (e : Face n t) : Nonempty (Candidate k e) := by
    apply Fintype.card_pos_iff.mp
    rw [card_at ht]
    exact Nat.choose_pos (by unfold Designs.d; omega)
  have ready : Nonempty (Lists n k t m) :=
    ⟨fun e _ => (letters e).some⟩
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simp [pool,Draw.chance,draw,bit]
    exact expect_le (Finset.univ_nonempty (α := Lists n k t m)) fun _ _ => le_rfl
  | @insert e S out ih =>
    let E := pool ht K {e}
    let err := extra (B n k t) m R x
    have one (y : Lists n k t m) :
        (𝔼 a, bit (F (draw (insert e S) (Function.update y e a)))) ≤
        pr E (tick x) (fun U => F (U ∪ draw S y)) + err := by
      let g := fun U => F (U ∪ draw S y)
      have dec : Down g := fun _ _ s => d (union_subset_union s (Subset.refl _))
      simp_rw [draw_update y out]
      apply (one_row (label k e) rp m dec z).trans
      rw [card_at ht]
      exact add_le_add (restrict (tick_pos z) (tick_le x) dec (local_pool ht K e)) le_rfl
    obtain ⟨eq,dis⟩ := combine_pool ht K out
    have h := compose (tick_pos z) (tick_le x) dis F (draw S (m := m))
      (u := S.card*err) (fun U => ih (fun _ _ s => d (union_subset_union (Subset.refl U) s)))
    rw [Draw.chance,refresh (fun f : Face n t => Fin m → Candidate k f) e]
    apply (expect_le_expect (s := univ) (fun y _ => one y)).trans
    rw [expect_add_distrib,Fintype.expect_const,card_insert_of_notMem out,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,← add_assoc]
    rw [← eq]
    exact add_le_add h le_rfl

theorem compare_lists (ht : t ≤ k) (hn : k ≤ n) (K : Family n k) (m : ℕ)
    (rp : 1 ≤ R) (z : 0 ≤ x) (d : Down F) :
    Draw.chance (fun y : Lists n k t m => F (seen y)) ≤
      pr K (tick x) F + N n t*extra (B n k t) m R x := by
  have a := compare_pools ht hn K m rp z univ d
  rw [card_univ,face_count,show pool ht K univ = K by simp [pool]] at a
  exact a

end
end Designs.Poisson
