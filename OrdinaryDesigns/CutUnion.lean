module

public import OrdinaryDesigns.CutTails
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A X : Finset α} {J U V : Finset ι} {f : α → ℝ}
  {p a s δ C u ε ξ : ℝ} {n t : ℕ}

variable {d : ι → ℝ} {r : ℝ}

def mass (d : ι → ℝ) (U : Finset ι) := ∑ j ∈ U, d j

def factor (d : ι → ℝ) (u : ℝ) (U : Finset ι) := exp (-(u * mass d U))

theorem factors (J : Finset ι) (d : ι → ℝ) (u : ℝ) :
    ∑ U ∈ J.powerset, factor d u U ≤ exp (∑ i ∈ J, exp (-(u*d i))) := by
  unfold factor mass
  simp only [mul_sum,← sum_neg_distrib,exp_sum]
  rw [← exp_sum]
  exact Polymer.all_subsets J _ (fun _ => (exp_pos _).le)

theorem tail_factor (hp : 0 ≤ p) (hs : p ≤ 1) (cp : 0 < C)
    (xp : 0 < ξ) (rp : 0 ≤ r) (dl : ∀ i ∈ J, r ≤ d i)
    (sub : U ⊆ J) (sub' : V ⊆ J) (ne : U.Nonempty)
    (pos : ∀ i ∈ A, 0 ≤ f i) (lim : ∀ i ∈ A, f i ≤ C) :
    pr A p (fun X => 2*(p*∑ i ∈ A, f i) + ξ*(mass d U + mass d V) < ∑ i ∈ X, f i) ≤
      exp (-(ξ/(2*C)*r))*factor d (ξ/(2*C)) U*factor d (ξ/(2*C)) V := by
  have nn (i) (m : i ∈ J) := rp.trans (dl i m)
  obtain ⟨j,hj⟩ := ne
  have l : r ≤ mass d U := (dl j (sub hj)).trans
    (single_le_sum (fun i h => nn i (sub h)) hj)
  have v : 0 ≤ mass d V := sum_nonneg fun i h => nn i (sub' h)
  apply (upper_tail hp hs cp pos lim le_rfl _).trans
  rw [factor,factor,← exp_add,← exp_add,exp_le_exp]
  field_simp
  linarith only [l,v]

theorem weighted_union (hp : 0 ≤ p) (hs : p ≤ 1)
    (F : Finset ι → Finset ι → Finset α → Prop)
    (lim : exp (∑ i ∈ J, exp (-(u*d i))) ≤ 2)
    (per : ∀ U ⊆ J, ∀ V ⊆ J, U.Nonempty →
      pr A p (F U V) ≤ exp (-r)*factor d u U*factor d u V) :
    pr A p (fun X => ∃ U ⊆ J, ∃ V ⊆ J, U.Nonempty ∧ F U V X) ≤ 4 * exp (-r) := by
  have lo := (factors J d u).trans lim
  have pos (S) : 0 ≤ factor d u S := (exp_pos _).le
  let a := exp (-r)
  let P := fun U X => ∃ V ⊆ J, U.Nonempty ∧ F U V X
  have each (U) (m : U ∈ J.powerset) : pr A p (P U) ≤ a*factor d u U*2 := by
    by_cases e : U.Nonempty
    · apply le_trans (pr_union_le hp hs J.powerset (F U) ?_)
      · apply le_trans (sum_le_sum (fun V h => per U (mem_powerset.mp m) V
          (mem_powerset.mp h) e))
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left lo (mul_nonneg (exp_pos _).le (pos _))
      rintro X _ ⟨V,h,_,j⟩
      exact ⟨V,mem_powerset.mpr h,j⟩
    apply le_trans (pr_mono (g := fun _ => False) hp hs ?_)
    · rw [pr_false]
      exact mul_nonneg (mul_nonneg (exp_pos _).le (pos _)) (by norm_num)
    rintro _ _ ⟨_,_,b,_⟩
    exact e b
  apply le_trans (pr_union_le hp hs J.powerset P ?_)
  · apply le_trans (sum_le_sum each)
    rw [← sum_mul,← mul_sum]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo (exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rintro _ _ ⟨U,m,b⟩
  exact ⟨U,mem_powerset.mpr m,b⟩

end
end Designs.Cut
