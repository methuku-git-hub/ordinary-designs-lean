module

public import OrdinaryDesigns.Cuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t h : ℕ} {a : Schedule h}

def chooseUpTo (v : ℕ) (A : Family n k) :=
  Classical.choose (exists_subset_card_eq (s := A) (n := min v A.card) (min_le_right _ _))

theorem upTo_spec (v : ℕ) (A : Family n k) :
    chooseUpTo v A ⊆ A ∧ (chooseUpTo v A).card = min v A.card :=
  Classical.choose_spec (exists_subset_card_eq (s := A) (n := min v A.card) (min_le_right _ _))

def earlier (S : Stage a → Family n k) (i : Stage a) := (univ.filter (· < i)).biUnion S

theorem earlier_eq {S S' : Stage a → Family n k} (i : Stage a) (hs : ∀ j < i, S j = S' j) :
    earlier S i = earlier S' i :=
  biUnion_congr rfl fun j hj => hs j (mem_filter.mp hj).2

/-- Use at most the requested number of incident blocks, removing
all earlier choices at this root before making the next choice. -/
def slices (a : Schedule h) (B : Stage a → Family n k) : Stage a → Family n k :=
  wellFounded_lt.fix (C := fun _ : Stage a => Family n k) fun i prev =>
    chooseUpTo (step a i) (B i \ earlier (a := a) (fun j => if hj : j < i then prev j hj else ∅) i)

theorem slices_eq (a : Schedule h) (B : Stage a → Family n k) (i : Stage a) :
    slices a B i = chooseUpTo (step a i) (B i \ earlier (slices a B) i) := by
  conv => lhs; unfold slices; rw [WellFounded.fix_eq]
  congr 2
  exact earlier_eq i fun j hj => by rw [dite_eq_left hj]; rfl

variable {B B' : Stage a → Family n k}

theorem slices_congr (i : Stage a) (eq : ∀ j ≤ i, B j = B' j) :
    slices a B i = slices a B' i := by
  induction i using (wellFounded_lt (α := Stage a)).induction with
  | h i ih =>
    have earlier' := earlier_eq (S := slices a B) (S' := slices a B') i fun j hj =>
      ih j hj fun l hl => eq l (hl.trans hj.le)
    rw [slices_eq, slices_eq a B',eq i le_rfl,earlier']

theorem slices_sub (i : Stage a) : slices a B i ⊆ B i \ earlier (slices a B) i := by
  conv => lhs; rw [slices_eq]
  exact (upTo_spec _ _).1

theorem slices_card (i : Stage a) : (slices a B i).card ≤ step a i := by
  rw [slices_eq,(upTo_spec _ _).2]
  exact min_le_left _ _

theorem slices_full (i : Stage a) (enough : level a i ≤ (B i).card) :
    (slices a B i).card = step a i := by
  have small : (earlier (slices a B) i).card ≤ prior a i :=
    card_biUnion_le.trans (sum_le_sum fun j _ => slices_card j)
  rw [level_eq] at enough
  rw [slices_eq,(upTo_spec _ _).2]
  apply min_eq_left
  have bd := card_le_card (show B i ⊆ (B i \ earlier (slices a B) i) ∪ earlier (slices a B) i
    from fun T hT => mem_union.mpr ((em (T ∈ earlier (slices a B) i)).symm.imp_left
      (fun hn => mem_sdiff.mpr ⟨hT,hn⟩)))
  have b := bd.trans (card_union_le _ _)
  omega

theorem slices_disjoint (a : Schedule h) (B : Stage a → Family n k) :
    Pairwise fun i j => Disjoint (slices a B i) (slices a B j) := by
  have lt (i j : Stage a) (hij : i < j) : Disjoint (slices a B i) (slices a B j) := by
    refine disjoint_left.mpr fun T hT hT' => (mem_sdiff.mp (slices_sub j hT')).2 ?_
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hij⟩,hT⟩
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim (lt i j) fun h => (lt j i h).symm

end
end Designs.Draw
