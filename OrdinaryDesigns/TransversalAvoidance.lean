module

public import OrdinaryDesigns.Switch
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section

variable {r d : ℕ}


def Sparse (F : Finset (Block r d)) :=
  ∀ e : Block r d, 4*(F.filter (meet e)).card ≤ r^d

theorem Sparse.subset {F G : Finset (Block r d)} (h : Sparse F) (sub : G ⊆ F) :
    Sparse G := fun e =>
  (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))).trans (h e)

theorem single_switch (F : Finset (Block r d)) (e : Block r d) :
    (tables F {e}).card * r^d ≤ (tables (remote F e) ∅).card := by
  simpa using switching F ∅ e (notMem_empty _)

theorem loss {G F : Finset (Block r d)} (hp : 0 < r^d)
    (small : 4 * (F \ G).card ≤ r^d)
    (avoid : ∀ f, (tables G {f}).card * r^d ≤ 2 * (tables G ∅).card) :
    (tables G ∅).card ≤ 2 * (tables F ∅).card := by
  let U := (F \ G).biUnion fun f => tables G {f}
  have inc : tables G ∅ ⊆ tables F ∅ ∪ U := by
    intro A ha
    by_cases h : ∀ f ∈ F, ¬Contains A f
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,by simp⟩)
    push Not at h
    obtain ⟨f,hf,hit⟩ := h
    have ok := (mem_filter.mp ha).2.1
    have out : f ∉ G := fun fg => ok f fg hit
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨f,mem_sdiff.mpr ⟨hf,out⟩,mem_filter.mpr ⟨mem_univ _,ok,by simpa⟩⟩)
  have bound : U.card * r^d ≤ (F \ G).card * (2 * (tables G ∅).card) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul,← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun f _ => avoid f
  have half : 2*U.card ≤ (tables G ∅).card := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.mul_assoc]
    apply (Nat.mul_le_mul_left _ bound).trans
    rw [show 2*((F \ G).card * (2 * (tables G ∅).card)) =
      (tables G ∅).card * (4*(F \ G).card) by ring]
    exact Nat.mul_le_mul_left _ small
  have le := (card_le_card inc).trans (card_union_le _ _)
  omega

theorem remote_price (hp : 0 < r^d) (F : Finset (Block r d)) (s : Sparse F)
    (e : Block r d) : (tables (remote F e) ∅).card ≤ 2 * (tables F ∅).card := by
  induction F using Finset.strongInductionOn generalizing e with
  | _ F ih =>
    have sub : remote F e ⊆ F := filter_subset _ _
    by_cases eq : remote F e = F
    · rw [eq]; omega
    have strict : remote F e ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩
    have small : 4 * (F \ remote F e).card ≤ r^d := by
      apply le_trans _ (s e)
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro f hf
      obtain ⟨a,b⟩ := mem_sdiff.mp hf
      exact mem_filter.mpr ⟨a,Classical.byContradiction fun h => b (mem_filter.mpr ⟨a,h⟩)⟩
    apply loss hp small
    intro f
    exact (single_switch _ _).trans (ih _ strict (s.subset sub) f)

theorem single_price (hp : 0 < r^d) (F : Finset (Block r d)) (s : Sparse F)
    (e : Block r d) : (tables F {e}).card * r^d ≤ 2 * (tables F ∅).card :=
  (single_switch _ _).trans (remote_price hp F s e)

theorem exists_table (hp : 0 < r^d) (F : Finset (Block r d)) (s : Sparse F) :
    (tables F ∅).Nonempty := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => Equiv.refl _,by simp [tables]⟩
  | @insert e F out ih =>
    have sub := s.subset (subset_insert e F)
    have small : 4 * (insert e F \ F).card ≤ r^d := by
      apply le_trans _ (s e)
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro f h
      obtain ⟨hf,ne⟩ := mem_sdiff.mp h
      have eq := (mem_insert.mp hf).resolve_right ne
      exact mem_filter.mpr ⟨hf,Or.inl (congrArg Prod.fst eq.symm)⟩
    have take := loss hp small (single_price hp F sub)
    have one := card_pos.mpr (ih sub)
    exact card_pos.mp (by omega)

end
end Designs.Transversal
