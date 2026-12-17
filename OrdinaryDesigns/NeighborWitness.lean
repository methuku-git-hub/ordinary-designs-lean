module

public import OrdinaryDesigns.JointTail
public import OrdinaryDesigns.Neighbors
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {s : ℕ} {X : Family n k} {E : Family n t} {e : Face n t}

/-- Rows of E sharing an accepted block with the root e. This includes
the root itself if it is marked and covered. -/
def adjacent (E : Family n t) (X : Family n k) (e : Face n t) :=
  E ∩ covered t (Draw.star X e)

theorem cover_mem : e ∈ covered t X ↔ ∃ T ∈ X, e.val ⊆ T.val := by
  rw [covered,mem_filter,and_iff_right (mem_univ _),degree,card_pos]
  exact ⟨fun ⟨T,h⟩ => ⟨T,(mem_filter.mp h).1,(mem_filter.mp h).2⟩,
    fun ⟨T,h,u⟩ => ⟨T,mem_filter.mpr ⟨h,u⟩⟩⟩

theorem cover_le {Y : Family n k} (h : X ⊆ Y) : covered t X ⊆ covered t Y := by
  intro f hf
  obtain ⟨T,hT,hf⟩ := cover_mem.mp hf
  exact cover_mem.mpr ⟨T,h hT,hf⟩

theorem small_witness (wide : s*b k t < (E ∩ covered t X).card) :
    ∃ R ⊆ X, R.card = s ∧ ∃ S ⊆ covered t R, S.card = s ∧ S ⊆ E := by
  induction s with
  | zero => exact ⟨∅,empty_subset _,rfl,∅,empty_subset _,rfl,empty_subset _⟩
  | succ s ih =>
    rw [Nat.succ_mul] at wide
    obtain ⟨R,hR,hr,S,hS,hs,sub⟩ := ih (by omega)
    have cmp : (covered t R).card ≤ s*b k t := hr ▸ Draw.rows_bound R
    have no : ¬ E ∩ covered t X ⊆ covered t R :=
      fun bad => by have := card_le_card bad; omega
    obtain ⟨f,hf,out⟩ := not_subset.mp no
    obtain ⟨fe,inX⟩ := mem_inter.mp hf
    obtain ⟨T,hT,hfT⟩ := cover_mem.mp inX
    have fresh : T ∉ R := fun h => out (cover_mem.mpr ⟨T,h,hfT⟩)
    exact ⟨insert T R,insert_subset hT hR,by rw [card_insert_of_notMem fresh,hr],
      insert f S,insert_subset (cover_mem.mpr ⟨T,mem_insert_self _ _,hfT⟩)
        (hS.trans (cover_le (subset_insert _ _))),
      by rw [card_insert_of_notMem (fun h => out (hS h)),hs],insert_subset fe sub⟩

def rootTests (k s : ℕ) (e : Face n t) : Finset (Family n k) :=
  (Draw.star univ e).powersetCard s

def rowTests (s : ℕ) (G : Family n t) (R : Family n k) :=
  (covered t R ∩ G).powersetCard s

theorem root_card (ht : t ≤ k) (s : ℕ) (e : Face n t) :
    (rootTests k s e).card ≤ (B n k t)^s := by
  rw [rootTests,card_powersetCard,show (Draw.star (univ : Family n k) e).card = B n k t
    from full_degree _ ht]
  exact Nat.choose_le_pow _ _

theorem row_card {R : Family n k} (hR : R ∈ rootTests k s e) (G : Family n t) :
    (rowTests s G R).card ≤ 2^(s*b k t) := by
  have he := (mem_powersetCard.mp hR).2
  have le : rowTests s G R ⊆ (covered t R).powerset :=
    fun S h => mem_powerset.mpr ((mem_powersetCard.mp h).1.trans inter_subset_left)
  apply (card_le_card le).trans
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) ((Draw.rows_bound R).trans_eq (by rw [he]))

end
end Designs.Thin
