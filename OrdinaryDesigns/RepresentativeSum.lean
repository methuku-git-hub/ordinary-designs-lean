module

public import OrdinaryDesigns.GlobalChecks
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

theorem rep_sum (M : ℕ) [NeZero M] (tiles : Finset (Family n t))
    (sub : V ⊆ A) (div : Divisible k (loadOf V)) (h : covered t Q ⊆ A) :
    ∑ f ∈ code M k tiles A, coeff V Q f =
      ((globalChecks M k tiles A).card : ℂ) * ∑ f ∈ reps M k tiles A, coeff V Q f := by
  let K := globalChecks M k tiles A
  let R := reps M k tiles A
  have eq : ∑ x ∈ K ×ˢ R, coeff V Q x.2 = ∑ f ∈ code M k tiles A, coeff V Q f := by
    apply sum_bij (fun x _ => x.2+x.1)
    · intro x hx
      obtain ⟨a,b⟩ := mem_product.mp hx
      exact mem_code.mpr ((mem_code.mp (mem_filter.mp b).1).add
        (mem_code.mp (mem_filter.mp a).1))
    · rintro ⟨u,f⟩ hx ⟨v,g⟩ hy eq
      obtain ⟨a,b⟩ := mem_product.mp hx
      obtain ⟨c,d⟩ := mem_product.mp hy
      change f+u = g+v at eq
      have t : f = g := unique b d (global_add a (global_neg c))
        (by rw [← add_assoc,eq,add_neg_cancel_right])
      subst g
      exact Prod.ext (add_left_cancel eq) rfl
    · intro f hf
      obtain ⟨g,a,u,b,c⟩ := decompose hf
      exact ⟨(u,g),mem_product.mpr ⟨b,a⟩,c⟩
    exact fun x hx => (coeff_global sub div h (mem_product.mp hx).1 _).symm
  rw [← eq,sum_product]
  simp only [sum_const,nsmul_eq_mul,K,R]

theorem adjust_reps (b : Base k t M) (pack : IsPacking t Q)
    (nonzero : ∀ V ⊆ A, covered t Q ⊆ V → Divisible k (loadOf V) →
      (∑ f ∈ reps M k tiles A, coeff V Q f) ≠ 0) : Adjust tiles A Q := by
  refine adjust b pack (fun V s h dvd => ?_)
  rw [rep_sum M _ s dvd (h.trans s)]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨_,global_zero⟩).ne')
    (nonzero V s h dvd)

def detects (Q : Family n k) (f : Word n t M) :=
  Q.filter fun B => pair f (covered t {B}) ≠ 0

omit [NeZero M] in
/-- Every block that detects f incurs a fixed strict contraction. -/
theorem decay {r : ℝ} (hr : ∀ x : ZMod M, x ≠ 0 → ‖factor x‖ ≤ r)
    (V : Family n t) (Q : Family n k) (f : Word n t M) :
    ‖coeff V Q f‖ ≤ r^(detects Q f).card := by
  have eq : (∏ B ∈ Q, factor (pair f (covered t {B}))) =
      ∏ B ∈ detects Q f, factor (pair f (covered t {B})) := by
    symm
    apply prod_subset (filter_subset _ _)
    intro B hb no
    have e : pair f (covered t {B}) = 0 := by simpa [detects,hb] using no
    rw [e,factor_zero]
  rw [coeff,norm_mul,phase_norm,one_mul,eq,norm_prod]
  have pow : r^(detects Q f).card = ∏ _ ∈ detects Q f, r := (prod_const _).symm
  rw [pow]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ h => hr _ (mem_filter.mp h).2)

theorem coeff_add (V : Family n t)
    (sep : Disjoint (detects Q f) (detects Q g)) :
    coeff V Q (f+g) = coeff V Q f * coeff V Q g := by
  rw [coeff,coeff,coeff,pair_add,neg_add,phase_add,mul_mul_mul_comm,
    ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro B hb
  rw [pair_add]
  by_cases a : pair f (covered t {B}) = 0
  · simp [a]
  have z := disjoint_left.mp sep (mem_filter.mpr ⟨hb,a⟩)
  have b : pair g (covered t {B}) = 0 := by simpa [detects,hb] using z
  simp [b]

end
end Designs.Fourier
