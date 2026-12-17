module

public import OrdinaryDesigns.ProbeLoss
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

open Signed
variable {i : Probe n k t} {e u : Face n t} {B : Face n k}

variable {ι : Type} {I : Finset ι} {P : ι → Probe n k t} {w : ι → ℝ}

omit [NeZero M] in
theorem Probe.Law.mean_cost (law : Probe.Law I P w A α γ L) (ap : 0 < α)
    (inc : supp f ⊆ A) :
    ∑ j ∈ I, w j * charge t α ((P j).coefficients f) ≤ wt f * (L/4) := by
  apply le_trans (sum_le_sum (fun j m => mul_le_mul_of_nonneg_left
    ((P j).total_cost ap f) (law.positive _ m).le))
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (fun u m => law.expense _ (inc m))).trans_eq
    (by rw [sum_const,nsmul_eq_mul,wt])

omit [NeZero M] in
theorem Probe.Law.mean_error (law : Probe.Law I P w A α γ L) (ht : t ≤ k)
    (gp : 0 < γ) (off : ∀ e ∉ A, f e = 0) :
    γ*(∑ j ∈ I, w j * wt (f - relation A ((P j).coefficients f))) ≤
      γ*(wt f/4) + (detects (legal A (∅ : Family n k)) f).card := by
  let N := detects (legal A (∅ : Family n k)) f
  have inc : supp f ⊆ A := fun e h => by_contra fun a => mem_supp.mp h (off _ a)
  have per (j) (h : j ∈ I) :
      w j * wt (f - relation A ((P j).coefficients f)) ≤
      (∑ u ∈ supp f, w j * ((P j).failures A u).card) +
      ∑ B ∈ N, w j * ((P j).search A B).card := by
    rw [← mul_sum,← mul_sum,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (law.positive _ h).le
    exact_mod_cast (P j).total_error ht off
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum per) gp.le)
  rw [sum_add_distrib,mul_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ gp.le
    rw [sum_comm]
    apply (sum_le_sum (fun u m => law.failures _ (inc m))).trans_eq
    rw [sum_const,nsmul_eq_mul,wt]
    ring
  rw [sum_comm,mul_sum]
  apply (sum_le_sum (fun B (m : B ∈ N) => law.search _ (mem_filter.mp m).1)).trans_eq
  rw [sum_const,nsmul_eq_mul,mul_one]

theorem Probe.Law.projection (law : Probe.Law I P w A α γ L) (ht : t ≤ k)
    (ap : 0 < α) (gp : 0 < γ) (lp : 0 < L) :
    Projection M tiles A (legal A (∅ : Family n k)) α γ L := by
  intro f m
  have off := (mem_code.mp m).1
  have inc : supp f ⊆ A := fun e h => by_contra fun a => mem_supp.mp h (off _ a)
  have cost := law.mean_cost ap inc
  have err := law.mean_error ht gp off
  let b := γ/2*(L*wt f) + L*(detects (legal A (∅ : Family n k)) f).card
  let v j := γ*(L*wt (f - relation A ((P j).coefficients f)) +
    charge t α ((P j).coefficients f))
  have total : ∑ j ∈ I, w j * v j ≤ ∑ j ∈ I, w j * b := by
    rw [← sum_mul,law.norm,one_mul]
    unfold v b
    simp only [mul_left_comm (w _) γ,mul_add (w _),mul_left_comm (w _) L,← mul_sum,
      sum_add_distrib]
    linarith only [mul_le_mul_of_nonneg_left cost gp.le,
      mul_le_mul_of_nonneg_left err lp.le]
  have ne : I.Nonempty := by
    by_contra empty
    simpa [not_nonempty_iff_eq_empty.mp empty] using law.norm
  obtain ⟨j,hj,p⟩ := exists_le_of_sum_le ne total
  exact ⟨_,(P j).killed f,le_of_mul_le_mul_left p (law.positive j hj)⟩

end
end Designs.Fourier
