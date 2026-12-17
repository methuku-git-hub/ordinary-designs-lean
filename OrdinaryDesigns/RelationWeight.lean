module

public import OrdinaryDesigns.GlobalRelations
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

def terms (t : ℕ) (z : Finset (Fin n) → ZMod M) := (lower n t).filter fun S => z S ≠ 0

def charge (t : ℕ) (α : ℝ) (z : Finset (Fin n) → ZMod M) :=
  ∑ S ∈ terms t z, reference t α S

omit [NeZero M] in
theorem charge_nonneg (ap : 0 ≤ α) (z : Finset (Fin n) → ZMod M) :
    0 ≤ charge t α z := sum_nonneg fun _ _ => by unfold reference; positivity

omit [NeZero M] in
theorem charge_add (ap : 0 ≤ α) (z y : Finset (Fin n) → ZMod M) :
    charge t α (z+y) ≤ charge t α z + charge t α y := by
  have sub : terms t (z+y) ⊆ terms t z ∪ terms t y := by
    intro S m
    obtain ⟨b,no⟩ := mem_filter.mp m
    by_cases a : z S = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨b,by simpa [a] using no⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨b,a⟩)
  unfold charge
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold reference; positivity)).trans ?_
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by unfold reference; positivity))

omit [NeZero M] in
theorem Killed.add (a : Killed k t z) (b : Killed k t y) : Killed k t (z+y) := by
  intro S h
  rw [Pi.add_apply,mul_add,a S h,b S h,zero_add]

omit [NeZero M] in
theorem relation_add (A : Family n t) (z y : Finset (Fin n) → ZMod M) :
    relation A (z+y) = relation A z + relation A y := by
  unfold relation
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  funext e
  simp only [term,Pi.add_apply]
  split <;> simp

omit [NeZero M] in
theorem relation_terms (A : Family n t) (z : Finset (Fin n) → ZMod M) :
    (∑ S ∈ terms t z, term A z S) = relation A z := by
  apply sum_subset (filter_subset _ _)
  intro S h m
  have eq : z S = 0 := by_contra fun a => m (mem_filter.mpr ⟨h,a⟩)
  funext e
  simp [term,eq]

/-- Joint bound for the cost and the weight of the error. The same
choice of coefficients is used for both quantities. -/
def Projection (M : ℕ) [NeZero M] (tiles : Finset (Family n t))
    (A : Family n t) (K : Family n k) (α γ L : ℝ) :=
  ∀ f ∈ code M k tiles A, ∃ z : Finset (Fin n) → ZMod M, Killed k t z ∧
    γ*(L*wt (f - relation A z) + charge t α z) ≤
      γ/2*(L*wt f) + L*(detects K f).card

theorem Projection.detect (p : Projection M tiles A K α γ L)
    (part : Partitioned tiles A) (ap : 0 < α) (lp : 0 < L) (gp : 0 < γ) :
    Detect M tiles A K (γ/2) := by
  intro f m
  obtain ⟨b,r⟩ := mem_filter.mp m
  obtain ⟨z,h,cost⟩ := p f b
  have le : wt f ≤ wt (f-relation A z) := by
    rw [sub_eq_add_neg]
    exact le_of_not_gt fun x => (score_lt x).not_ge (r _ (global_neg (h.relation part)))
  have a := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (mul_pos gp lp).le
  apply le_of_mul_le_mul_left _ lp
  linarith only [cost,a,mul_nonneg gp.le (charge_nonneg (t := t) ap.le z)]

end
end Designs.Fourier
