module

public import OrdinaryDesigns.RowRegions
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

def SeparateTiles (tiles : Finset (Family n t)) :=
  ∀ B ∈ tiles, ∀ C ∈ tiles, B ≠ C → Disjoint B C

variable {B C : Family n t}

theorem whole (sep : SeparateTiles tiles) (B : Family n t) (h : C ∈ tiles) :
    C ⊆ expand tiles B ∨ Disjoint (expand tiles B) C := by
  by_cases d : Disjoint B C
  · right
    apply Disjoint.symm
    rw [disjoint_expand]
    refine ⟨d.symm,fun T m => or_iff_not_imp_right.mpr fun a =>
      sep _ h _ m (fun e => a (e ▸ d))⟩
  exact Or.inl fun x hx => mem_union_right _ (mem_biUnion.mpr
    ⟨C,mem_filter.mpr ⟨h,d⟩,hx⟩)

theorem intersect_states (sep : SeparateTiles tiles)
    (h : Tilewise k tiles V) (B : Family n t) :
    Tilewise k tiles (V ∩ expand tiles B) := by
  intro T m
  rw [inter_assoc]
  rcases whole sep B m with a|a
  · rw [inter_eq_right.mpr a]
    exact h T m
  rw [disjoint_iff_inter_eq_empty.mp a,inter_empty]
  intro j _ U
  simp [loadOf]

omit [NeZero M] in
theorem split_supp (d : Disjoint (supp f) (supp g)) :
    supp (f+g) = supp f ∪ supp g :=
  eq_of_subset_of_card_le supp_add (by
    rw [card_union_of_disjoint d]
    exact (weight_add d).symm.le)

omit [NeZero M] in
theorem Valid.left (sep : SeparateTiles tiles)
    (a : Valid k tiles A (f+g)) (h : apart tiles Q (supp f) (supp g)) :
    Valid k tiles A f := by
  constructor
  · intro e out
    by_contra z
    have m : e ∈ supp (f+g) := (split_supp h.1).symm ▸ mem_union_left _ (mem_supp.mpr z)
    exact mem_supp.mp m (a.1 e out)
  intro W sub d
  have b := a.2 _ (inter_subset_left.trans sub) (intersect_states sep d (supp f))
  have z : Disjoint (supp g) (expand tiles (supp f)) :=
    disjoint_expand.mpr ⟨h.symm.1,h.symm.2.1⟩
  rw [pair_add,zero_pair (z.mono_right inter_subset_right),add_zero] at b
  refine Eq.trans (Eq.symm ?_) b
  apply sum_subset inter_subset_left
  intro e he no
  exact by_contra fun ne => no (mem_inter.mpr ⟨he,mem_union_left _ (mem_supp.mpr ne)⟩)

theorem rep_left (sep : SeparateTiles tiles) (a : f+g ∈ reps M k tiles A)
    (h : apart tiles Q (supp f) (supp g)) : f ∈ reps M k tiles A := by
  obtain ⟨val,b⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨mem_code.mpr ((mem_code.mp val).left sep h),b.heredity h.1⟩

def cut (f : Word n t M) (B : Family n t) : Word n t M := fun e => if e ∈ B then f e else 0

omit [NeZero M] in
theorem cut_supp (s : B ⊆ supp f) : supp (cut f B) = B := by
  ext e
  by_cases a : e ∈ B
  · simp [cut,a,mem_supp.mp (s a)]
  simp [cut,a]

omit [NeZero M] in
theorem cut_sum (eq : B ∪ C = supp f) (d : Disjoint B C) : cut f B + cut f C = f := by
  funext e
  by_cases a : e ∈ B
  · simp [cut,a,disjoint_left.mp d a]
  by_cases b : e ∈ C
  · simp [cut,a,b]
  have z : f e = 0 := by
    by_contra h
    exact (mem_union.mp (eq.symm ▸ mem_supp.mpr h)).elim a b
  simp [cut,z]

end
end Designs.Fourier
