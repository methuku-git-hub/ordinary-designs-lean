module

public import OrdinaryDesigns.MenuPattern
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

variable {M : ℕ} [NeZero M] {f : Word n t M} {δ : ℝ}

theorem light_cap (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) (mark : RowCap k tiles P)
    (heavy : Heavy M k tiles δ (b k t)) (a : f ∈ reps M k tiles A) :
    ((supp f ∩ P).card:ℝ) ≤ δ*wt f := by
  obtain ⟨U,u,rfl⟩ := split_rep sep (∅ : Family n k) a
  have eq : supp (total U) ∩ P = U.biUnion fun g => supp g ∩ P := by
    rw [support_total u]
    ext x
    simp only [mem_inter,mem_biUnion]
    exact ⟨fun ⟨⟨g,m,v⟩,w⟩ => ⟨g,m,v,w⟩,fun ⟨g,m,v,w⟩ => ⟨⟨g,m,v⟩,w⟩⟩
  rw [eq,weight_total u,Nat.cast_sum,mul_sum]
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro g m
  have i := is_atom sep sub cover (member u m).1 (member u m).2
  obtain ⟨T,z,h⟩ := mem_biUnion.mp i
  apply (Nat.cast_le.mpr ((card_le_card (inter_subset_inter (atom_supported h)
    (Subset.refl P))).trans (mark T z))).trans
  exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans (heavy g i)

omit [NeZero M] in
theorem lost_detection (dense : (delta t K:ℝ) ≤ D) (inc : supp f ⊆ A)
    (low : ∀ e ∈ A \ P, (degree (K \ Q) e.val:ℝ) ≤ δ*D)
    (light : ((supp f ∩ P).card:ℝ) ≤ δ*wt f) (dp : 0 ≤ δ) :
    ((detects K f).card:ℝ) ≤ (detects Q f).card + 2*δ*D*wt f := by
  have pos := (Nat.cast_nonneg _).trans dense
  have sub : detects K f ⊆ detects Q f ∪ (supp f).biUnion (Draw.star (K \ Q)) := by
    intro T m
    obtain ⟨u,v⟩ := mem_filter.mp m
    by_cases h : T ∈ Q
    · exact mem_union_left _ (mem_filter.mpr ⟨h,v⟩)
    obtain ⟨e,j,z⟩ := not_disjoint_iff.mp
      (show ¬Disjoint (supp f) (covered t {T}) from fun d => v (zero_pair d))
    obtain ⟨B,i,x⟩ := Thin.cover_mem.mp z
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,j,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨u,h⟩,(mem_singleton.mp i) ▸ x⟩⟩)
  have bound := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  apply (Nat.cast_le.mpr bound).trans
  rw [Nat.cast_add,Nat.cast_sum]
  apply add_le_add le_rfl
  have one (e) (m : e ∈ supp f) :
      ((Draw.star (K \ Q) e).card:ℝ) ≤ δ*D + Draw.bit (e ∈ P)*D := by
    by_cases yes : e ∈ P
    · rw [Draw.bit_yes yes,one_mul]
      exact (Nat.cast_le.mpr ((degree_mono sdiff_subset e.val).trans
        (degree_le_delta K e))).trans (dense.trans (le_add_of_nonneg_left (by positivity)))
    rw [Draw.bit_no yes,zero_mul,add_zero]
    exact low e (mem_sdiff.mpr ⟨inc m,yes⟩)
  apply (sum_le_sum one).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,Pattern.count_bit,
    filter_mem_eq_inter]
  unfold wt at *
  linarith [mul_le_mul_of_nonneg_right light pos]

def keptBlocks (K : Family n k) (P : Family n t) :=
  K.filter fun T => Disjoint (covered t {T}) P

theorem unused (K : Family n k) (P : Family n t) :
    Disjoint (covered t (keptBlocks K P)) P := by
  apply disjoint_left.mpr
  intro e m z
  obtain ⟨T,u,v⟩ := Thin.cover_mem.mp m
  exact disjoint_left.mp (mem_filter.mp u).2 (Thin.cover_mem.mpr ⟨_,mem_singleton_self _,v⟩) z

theorem kept_degree (h : e ∈ A \ P) (F : Family n k) :
    ((offers A F e).filter fun T => useful false P e T).card =
      degree (keptBlocks (legal A F) P) e.val := by
  rw [offer_star F (mem_sdiff.mp h).1]
  apply congrArg card
  ext T
  simp only [Draw.star,keptBlocks,mem_filter,useful,others,
    Bool.false_eq_true,ite_false]
  have eq : Disjoint ((covered t {T}).erase e) P ↔ Disjoint (covered t {T}) P := by
    constructor
    · exact fun d => disjoint_left.mpr fun f m i => disjoint_left.mp d
        (mem_erase.mpr ⟨fun eq => (mem_sdiff.mp h).2 (eq ▸ i),m⟩) i
    exact fun d => d.mono_left (erase_subset _ _)
  rw [eq]
  tauto

end
end Designs.Trimming
