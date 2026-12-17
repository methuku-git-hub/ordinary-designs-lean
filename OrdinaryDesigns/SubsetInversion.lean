module

public import OrdinaryDesigns.Orthogonal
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

def coeff (V : Family n t) (Q : Family n k) (f : Word n t M) : ℂ :=
  phase (-pair f V) * ∏ B ∈ Q, factor (pair f (covered t {B}))

omit [NeZero M] in
theorem coeff_zero : coeff V Q (0 : Word n t M) = 1 := by simp [coeff,pair]

theorem expansion (pack : IsPacking t Q) (h : covered t Q ⊆ V) (f : Word n t M) :
    coeff V Q f * 2^Q.card =
      ∑ S ∈ Q.powerset, phase (-pair f (V \ covered t S)) := by
  unfold coeff
  have two : (2 : ℂ)^Q.card = ∏ _ ∈ Q, (2 : ℂ) := by rw [prod_const]
  rw [two,mul_assoc,← prod_mul_distrib]
  have e (x : ZMod M) : factor x * 2 = 1 + phase x :=
    div_mul_cancel₀ _ (by norm_num)
  simp_rw [e]
  rw [prod_one_add,mul_sum]
  apply sum_congr rfl
  intro S hs
  have a := mem_powerset.mp hs
  rw [pair_diff _ ((trace_sub a).trans h),trace_sum (pack_sub a pack),
    sub_eq_add_neg,neg_add,neg_neg,phase_add,phase_sum]

/-- Appendix H, Fourier inversion in counting form. The right side counts
actual subsets, without any multiplicities on selected blocks. -/
theorem inversion (b : Base k t M) (pack : IsPacking t Q)
    (h : covered t Q ⊆ V) (sub : V ⊆ A) (tiles : Finset (Family n t)) :
    (∑ f ∈ code M k tiles A, coeff V Q f) * 2^Q.card =
      ((Q.powerset.filter fun S => Tilewise k tiles (V \ covered t S)).card : ℂ) *
        (code M k tiles A).card := by
  rw [sum_mul]
  simp_rw [expansion pack h]
  rw [sum_comm]
  have e (S : Family n k) (_ : S ∈ Q.powerset) :=
    orthogonal (tiles := tiles) b (sdiff_subset.trans sub : V \ covered t S ⊆ A)
  rw [sum_congr rfl e,← sum_filter,sum_const,nsmul_eq_mul]

theorem choose_subset (b : Base k t M) (pack : IsPacking t Q)
    (h : covered t Q ⊆ V) (sub : V ⊆ A)
    (nonzero : (∑ f ∈ code M k tiles A, coeff V Q f) ≠ 0) :
    ∃ S ⊆ Q, Tilewise k tiles (V \ covered t S) := by
  have eq := inversion b pack h sub tiles
  have ne := (mul_ne_zero nonzero (pow_ne_zero Q.card (by norm_num : (2:ℂ) ≠ 0)))
  rw [eq] at ne
  have p := left_ne_zero_of_mul ne
  obtain ⟨S,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp p))
  exact ⟨S,mem_powerset.mp (mem_filter.mp hs).1,(mem_filter.mp hs).2⟩

theorem adjust (b : Base k t M) (pack : IsPacking t Q)
    (nonzero : ∀ V ⊆ A, covered t Q ⊆ V → Divisible k (loadOf V) →
      (∑ f ∈ code M k tiles A, coeff V Q f) ≠ 0) : Adjust tiles A Q :=
  fun V sub h div => choose_subset b pack h sub (nonzero V sub h div)

end
end Designs.Fourier
