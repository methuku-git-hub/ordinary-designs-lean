module

public import OrdinaryDesigns.CorrectionMass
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

variable {ι : Type} {I : Finset ι} {stars : ι → Family n t} {scale : ι → ℝ} {L : ℝ}

/-- Each summand of a short global representation is supported on a star.
The scale of a star is the reference size, not its observed size. -/
def Short (M k : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (I : Finset ι) (stars : ι → Family n t) (scale : ι → ℝ) (L : ℝ) :=
  ∀ g ∈ globalChecks M k tiles A, ∃ R ⊆ I, ∃ z : ι → Word n t M,
    (∑ i ∈ R, z i) = g ∧ (∑ i ∈ R, scale i) ≤ L*wt g ∧
      ∀ i ∈ R, z i ∈ globalChecks M k tiles A ∧ supp (z i) ⊆ stars i

def LightOutside (I : Finset ι) (stars : ι → Family n t) (scale : ι → ℝ)
    (L : ℝ) (W B : Family n t) :=
  ∀ i ∈ I, stars i ⊆ B ∨ 4*L*((stars i ∩ (W ∪ B)).card : ℝ) ≤ scale i

theorem sum_global (R : Finset ι) (z : ι → Word n t M)
    (a : ∀ i ∈ R, z i ∈ globalChecks M k tiles A) :
    ∑ i ∈ R, z i ∈ globalChecks M k tiles A := by
  induction R using Finset.induction_on with
  | empty => rw [sum_empty]; exact global_zero
  | @insert i R no ih =>
    rw [sum_insert no]
    exact global_add (a _ (mem_insert_self _ _)) (ih (fun j h => a _ (mem_insert_of_mem h)))

omit [NeZero M] in
theorem sum_meet (R : Finset ι) (z : ι → Word n t M) (W : Family n t)
    (sub : ∀ i ∈ R, supp (z i) ⊆ stars i) :
    (supp (∑ i ∈ R, z i) ∩ W).card ≤ ∑ i ∈ R, (stars i ∩ W).card := by
  apply le_trans _ (card_biUnion_le (s := R) (t := fun i => stars i ∩ W))
  apply card_le_card
  intro e he
  obtain ⟨a,b⟩ := mem_inter.mp he
  by_contra no
  apply mem_supp.mp a
  rw [Finset.sum_apply]
  apply sum_eq_zero
  intro i hi
  exact by_contra fun h => no (mem_biUnion.mpr
    ⟨i,hi,mem_inter.mpr ⟨sub i hi (mem_supp.mpr h),b⟩⟩)

theorem trim_stars (lp : 0 < L) (sp : ∀ i ∈ I, 0 ≤ scale i)
    (short : Short M k tiles A I stars scale L)
    (light : LightOutside I stars scale L W B)
    (a : g ∈ globalChecks M k tiles A) :
    ∃ u ∈ globalChecks M k tiles A, (∀ e ∉ B, u e = g e) ∧
      4*(supp u ∩ (W ∪ B)).card ≤ wt g := by
  obtain ⟨R,m,z,eq,b,d⟩ := short _ a
  let S := R.filter fun i => ¬stars i ⊆ B
  have s : S ⊆ R := filter_subset _ _
  refine ⟨_,sum_global S z (fun i h => (d i (s h)).1),?_,?_⟩
  · intro e out
    rw [← eq,Finset.sum_apply,Finset.sum_apply]
    apply sum_subset s
    intro i h no
    have sub : stars i ⊆ B := by_contra fun n => no (mem_filter.mpr ⟨h,n⟩)
    exact by_contra fun ne => out (sub ((d i h).2 (mem_supp.mpr ne)))
  have bound := (sum_le_sum (s := S) fun i h =>
    (light i (m (s h))).resolve_left (mem_filter.mp h).2).trans
    ((sum_le_sum_of_subset_of_nonneg s (fun i h _ => sp i (m h))).trans b)
  rw [← mul_sum,← Nat.cast_sum] at bound
  have c := sum_meet (stars := stars) S z (W ∪ B) (fun i h => (d i (s h)).2)
  apply (Nat.mul_le_mul_left 4 c).trans
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_le_mul_iff_right₀ lp).mp
  rwa [← mul_assoc,mul_comm L]

end
end Designs.Fourier
