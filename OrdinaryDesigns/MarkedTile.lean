module

public import OrdinaryDesigns.RetainChecks
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

variable {P : Family n t} {h : ℕ}

def RowCap (k : ℕ) (tiles : Finset (Family n t)) (P : Family n t) :=
  ∀ T ∈ tiles, (T ∩ P).card ≤ Designs.b k t

theorem atom_half (ht : t ≤ k) (tp : 1 ≤ t) (sh : Shape h tiles)
    (large : 2*Designs.b k t*t*(k-t) ≤ h) (one : RowCap k tiles P) (a : f ∈ atoms M k tiles) :
    wt f ≤ 2*(supp f \ P).card := by
  obtain ⟨T,m,b⟩ := mem_biUnion.mp a
  have small := (card_le_card (inter_subset_inter (atom_supported b)
    (Subset.refl P))).trans (one T m)
  obtain ⟨Y,e,rfl⟩ := sh T m
  have bp : 0 < Designs.b k t := Nat.choose_pos ht
  have w := min_weight ht (show 1 ≤ 2*Designs.b k t*t from Nat.mul_pos (Nat.mul_pos (by decide) bp) tp) (large.trans_eq e.symm) b
  have g := (Nat.le_of_mul_le_mul_left
    ((Nat.mul_comm (2*Designs.b k t) t).symm.le.trans w) (show 0 < t from tp))
  have eq := card_sdiff_add_card_inter (supp f) P
  unfold wt at *
  omega

theorem rep_half (ht : t ≤ k) (tp : 1 ≤ t) (sh : Shape h tiles)
    (large : 2*Designs.b k t*t*(k-t) ≤ h) (one : RowCap k tiles P)
    (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) (m : f ∈ reps M k tiles A) :
    wt f ≤ 2*(supp f \ P).card := by
  obtain ⟨U,a,rfl⟩ := split_rep sep (∅ : Family n k) m
  have eq : supp (total U) \ P = U.biUnion fun g => supp g \ P := by
    rw [support_total a]
    ext x
    simp only [mem_sdiff,mem_biUnion]
    exact ⟨fun ⟨⟨g,m,u⟩,v⟩ => ⟨g,m,u,v⟩,fun ⟨g,m,u,v⟩ => ⟨⟨g,m,u⟩,v⟩⟩
  have dj : Set.PairwiseDisjoint (↑U : Set (Word n t M)) (fun g => supp g \ P) := by
    intro f u g v ne
    exact ((cluster_iff.mp a).2 f u g v ne).1.mono sdiff_subset sdiff_subset
  rw [eq,card_biUnion dj,weight_total a,mul_sum]
  exact sum_le_sum fun g b => atom_half ht tp sh large one
    (is_atom sep sub cover (member a b).1 (member a b).2)

variable {e : Face n t} {T : Face n k} {L : ℕ}

def exclusive (K : Family n k) (W : Family n t) (e : Face n t) :=
  (Draw.star K e).filter fun T => ∀ g ∈ W, g ≠ e → ¬g.val ⊆ T.val

theorem exclusive_size (co : Draw.Codegrees L t K) (W : Family n t) (e : Face n t) :
    degree K e.val ≤ (exclusive K W e).card + W.card*L := by
  have a : Draw.star K e ⊆ exclusive K W e ∪ (W.erase e).biUnion (Draw.joint K e) := by
    intro T i
    apply mem_union.mpr
    by_cases good : ∀ g ∈ W, g ≠ e → ¬g.val ⊆ T.val
    · exact Or.inl (mem_filter.mpr ⟨i,good⟩)
    push Not at good
    obtain ⟨g,u,v,h⟩ := good
    exact Or.inr (mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨v,u⟩,mem_filter.mpr ⟨i,h⟩⟩)
  apply ((card_le_card a).trans (card_union_le _ _)).trans
  apply Nat.add_le_add_left
  exact card_biUnion_le.trans ((sum_le_sum (s := W.erase e) (fun g i =>
    co e g (mem_erase.mp i).1.symm)).trans (by
      rw [sum_const,Nat.nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))))

omit [NeZero M] in
theorem detects_exclusive (m : e ∈ supp f) (i : T ∈ exclusive K (supp f) e) :
    T ∈ detects K f := by
  obtain ⟨a,h⟩ := mem_filter.mp i
  obtain ⟨u,v⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨u,?_⟩
  have hit : e ∈ covered t {T} := Thin.cover_mem.mpr ⟨_,mem_singleton_self _,v⟩
  rw [pair,sum_eq_single_of_mem e hit]
  · exact mem_supp.mp m
  intro g j ne
  obtain ⟨B,b,d⟩ := Thin.cover_mem.mp j
  exact by_contra fun z => h g (mem_supp.mpr z) ne ((mem_singleton.mp b) ▸ d)

end
end Designs.Fourier
