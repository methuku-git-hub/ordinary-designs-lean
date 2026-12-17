module

public import OrdinaryDesigns.MenuRows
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

theorem hit_iff {α ι : Type} {I : Finset ι} {S : ι → Finset α} {x : α} {i : ι} :
    i ∈ hits I S x ↔ i ∈ I ∧ x ∈ S i := mem_filter

theorem read_count (ht : t < k) (hn : 2*k ≤ n) (A : Family n t) (F : Family n k)
    (sep : SeparateTiles tiles) (sh : Shape h tiles) (e x : Face n t) :
    n*(hits (offers A F e) (reads tiles e) x).card ≤
      (1+h^t)*(2*Designs.d k t)*Designs.B n k t := by
  let W := (expand tiles {x}).erase e
  have sub : hits (offers A F e) (reads tiles e) x ⊆ W.biUnion (Draw.joint univ e) := by
    intro T z
    obtain ⟨i,u⟩ := hit_iff.mp z
    obtain ⟨f,m,a⟩ := reverse_expand u
    obtain ⟨ne,b⟩ := mem_erase.mp a
    obtain ⟨U,iu,ft⟩ := Thin.cover_mem.mp b
    exact mem_biUnion.mpr ⟨f,mem_erase.mpr ⟨ne,m⟩,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2.2.1⟩,(mem_singleton.mp iu) ▸ ft⟩⟩
  have size : W.card ≤ 1+h^t := (card_le_card (erase_subset _ _)).trans
    ((expand_bound sep (fun _ m => tile_size_bound sh m) _).trans_eq (by simp))
  have one (f) (i : f ∈ W) : n*(Draw.joint (univ : Family n k) e f).card ≤
      2*Designs.d k t*Designs.B n k t := by
    have eq : (Draw.joint (univ : Family n k) e f).card = overlap (univ : Family n k) e f := by
      simp only [Draw.joint,Draw.star,filter_filter,overlap]
    rw [eq]
    apply (Nat.mul_le_mul_right _ (show n ≤ 2*(n-t) by omega)).trans
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 (overlap_bound _ (mem_erase.mp i).1.symm ht
      (by omega))).trans_eq (by ring)
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum one).trans
  rw [sum_const,Nat.nsmul_eq_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)

def cost (k t h : ℕ) (ρ : ℝ) :=
  1 + (((1+h^t)*b k t:ℕ):ℝ) + (((1+h^t)*(2*Designs.d k t):ℕ):ℝ)/ρ

theorem cost_pos (k t h : ℕ) (rp : 0 < ρ) : 0 < cost k t h ρ := by
  unfold cost; positivity

theorem menu_bound (ht : t < k) (hn : 2*k ≤ n) (sep : SeparateTiles tiles) (sh : Shape h tiles)
    (rp : 0 < ρ) (low : ρ*Designs.B n k t ≤ (offers A F e).card)
    (x : Face n t) :
    (n:ℝ)*(hits (offers A F e) (reads tiles e) x).card ≤ cost k t h ρ*(offers A F e).card := by
  let z := (((1+h^t)*(2*Designs.d k t):ℕ):ℝ)
  have a : (n:ℝ)*(hits (offers A F e) (reads tiles e) x).card ≤ z*Designs.B n k t :=
    by unfold z; exact_mod_cast read_count ht hn A F sep sh e x
  apply a.trans
  have b : z/ρ ≤ cost k t h ρ := le_add_of_nonneg_left (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _))
  have zp : 0 ≤ z := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div,le_div_iff₀ rp]
  linarith [mul_le_mul_of_nonneg_left low zp]

theorem menu_small (sep : SeparateTiles tiles) (sh : Shape h tiles) (rp : 0 < ρ)
    (e : Face n t) (T : Face n k) :
    ((reads tiles e T).card:ℝ) ≤ cost k t h ρ := by
  apply (Nat.cast_le.mpr (reads_bound sep sh e T)).trans
  unfold cost
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))

end
end Designs.Trimming
