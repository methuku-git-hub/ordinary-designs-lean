module

public import OrdinaryDesigns.TieBreak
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

omit [NeZero M] in
@[simp] theorem mem_supp {e : Face n t} : e ∈ supp f ↔ f e ≠ 0 := by simp [supp]

omit [NeZero M] in
theorem supp_add : supp (f+g) ⊆ supp f ∪ supp g := by
  intro e he
  simp only [mem_union,mem_supp] at *
  by_contra! no
  simp [no] at he

omit [NeZero M] in
theorem weight_add (h : Disjoint (supp f) (supp g)) :
    wt (f+g) = wt f + wt g := by
  have eq : supp (f+g) = supp f ∪ supp g := by
    refine Subset.antisymm supp_add ?_
    intro e he
    rcases mem_union.mp he with a|a
    · have z : g e = 0 := by simpa using disjoint_left.mp h a
      simpa [z] using a
    have z : f e = 0 := by simpa using disjoint_right.mp h a
    simpa [z] using a
  rw [wt,eq,card_union_of_disjoint h]; rfl

theorem score_add (h : Disjoint (supp f) (supp g)) :
    score (f+g) = score f + score g := by
  have eq : tie (f+g) = tie f + tie g := by
    unfold tie
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases a : f e = 0
    · simp [a,digit_zero]
    have z : g e = 0 := by simpa using disjoint_left.mp h (mem_supp.mpr a)
    simp [z,digit_zero]
  rw [score,score,score,weight_add h,eq,Nat.add_mul]
  omega

theorem score_triangle (f g : Word n t M) :
    score (f+g) ≤ score f + score g := by
  by_cases a : Disjoint (supp f) (supp g)
  · exact (score_add a).le
  have count := card_union_add_card_inter (supp f) (supp g)
  have pos : 0 < (supp f ∩ supp g).card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr a))
  have lt : wt (f+g) < wt f + wt g :=
    (card_le_card supp_add).trans_lt (by unfold wt; omega)
  have b := Nat.mul_le_mul_right (radix n t M) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul,Nat.add_mul] at b
  have c := tie_lt (f+g)
  unfold score
  omega

/-- The rank orders minimum-weight words uniquely and is additive on
disjoint supports. It replaces the lexicographic tie rule in Appendix H. -/
def Canonical (K : Finset (Word n t M)) (f : Word n t M) :=
  ∀ g ∈ K, score f ≤ score (f+g)

variable {K : Finset (Word n t M)}

theorem Canonical.minimal (a : Canonical K f) (b : g ∈ K) : wt f ≤ wt (f+g) :=
  le_of_not_gt fun lt => (score_lt lt).not_ge (a _ b)

theorem Canonical.heredity (a : Canonical K (f+g)) (d : Disjoint (supp f) (supp g)) :
    Canonical K f := by
  intro u hu
  have b := a _ hu
  rw [score_add d,add_right_comm f g u] at b
  exact Nat.le_of_add_le_add_right (b.trans (score_triangle _ _))

@[simp] theorem score_zero : score (0 : Word n t M) = 0 := by
  simp [score,wt,supp,tie,digit_zero]

theorem canonical_zero : Canonical K (0 : Word n t M) := by
  intro g _
  rw [score_zero]
  exact Nat.zero_le _

end
end Designs.Fourier
