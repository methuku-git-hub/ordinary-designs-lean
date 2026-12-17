module

public import OrdinaryDesigns.RelationWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Balance Reserve Residual
variable {A V W : Family n t} {K Q F : Family n k} {tiles kept : Finset (Family n t)}
  {f g u : Word n t M} {γ c D L α C₀ ξ : ℝ}

variable {z y : Finset (Fin n) → ZMod M} {S : Finset (Fin n)}
  {C : ℝ}

/-- Exact representation of a global check. Each step pays for the
new terms from the decrease in residual weight. -/
theorem Projection.represent (p : Projection M tiles A K α γ L)
    (part : Partitioned tiles A) (inc : covered t K ⊆ A)
    (ap : 0 < α) (lp : 0 < L) (gp : 0 < γ)
    (m : f ∈ globalChecks M k tiles A) :
    ∃ z : Finset (Fin n) → ZMod M, Killed k t z ∧ relation A z = f ∧
      charge t α z ≤ L*wt f := by
  induction a : wt f using Nat.strong_induction_on generalizing f with
  | h u ih =>
    by_cases b : wt f = 0
    · have eq : f = 0 := by
        funext e
        exact of_not_not fun ne => notMem_empty e (α := Face n t)
          ((card_eq_zero.mp b : supp f = ∅) ▸ (mem_supp.mpr ne : e ∈ supp f))
      refine ⟨0,fun _ _ => by simp,?_,?_⟩
      · rw [eq,← relation_terms]
        simp [terms]
      simp [charge,terms,show u = 0 by omega]
    obtain ⟨z,h,cost⟩ := p _ (mem_filter.mp m).1
    let g := f-relation A z
    have mem : g ∈ globalChecks M k tiles A := by
      rw [show g = f + -relation A z from sub_eq_add_neg _ _]
      exact global_add m (global_neg (h.relation part))
    rw [tests_global m inc,card_empty,Nat.cast_zero,mul_zero,add_zero] at cost
    have c : L*(wt g:ℝ) + charge t α z ≤ L*wt f/2 := by
      apply le_of_mul_le_mul_left _ gp
      unfold g
      linarith only [cost]
    have ht : wt g < u := by
      have pos : 0 < (wt f : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero b)
      have r : (wt g:ℝ) < wt f := by
        apply lt_of_mul_lt_mul_left _ lp.le
        linarith only [c,mul_pos lp pos,charge_nonneg (t := t) ap.le z]
      rw [← a]
      exact_mod_cast r
    obtain ⟨y,killed,eq,l⟩ := ih _ ht mem rfl
    refine ⟨y+z,killed.add h,?_,(charge_add ap.le _ _).trans ?_⟩
    · rw [relation_add,eq,show g = f-relation A z from rfl,sub_add_cancel]
    rw [← a]
    linarith only [c,l,mul_nonneg lp.le (Nat.cast_nonneg (wt f) : (0:ℝ) ≤ _)]

theorem Projection.sparse (p : Projection M tiles A K α γ L)
    (part : Partitioned tiles A) (inc : covered t K ⊆ A)
    (ap : 0 < α) (lp : 0 < L) (gp : 0 < γ) :
    Sparse M k tiles A α L := by
  intro f m
  obtain ⟨z,h,eq,l⟩ := p.represent part inc ap lp gp m
  refine ⟨terms t z,filter_subset _ _,term A z,(relation_terms A z).trans eq,l,?_⟩
  intro S s
  refine ⟨h.global (mem_filter.mp s).1 part,?_⟩
  intro e a
  exact mem_filter.mpr (by_contra fun b =>
    mem_supp.mp a (show term A z S e = 0 from ite_eq_right b))

end
end Designs.Fourier
