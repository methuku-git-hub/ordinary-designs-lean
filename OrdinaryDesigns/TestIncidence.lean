module

public import OrdinaryDesigns.TestLaw
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Draw Fourier Signed Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {μ : Law α} {Q P : α → Prop} {T : Finset ι}

theorem boxes_count {v : ι → Site n} (inj : Function.Injective v) (le : X.card ≤ b)
    (T : Finset ι) :
    ((T.filter fun j => v j ⊆ X).card:ℝ) ≤ 2^b := by
  have q : (T.filter fun j => v j ⊆ X).card ≤ X.powerset.card :=
    card_le_card_of_injOn v (fun _ m => mem_powerset.mpr (mem_filter.mp m).2) inj.injOn
  exact_mod_cast q.trans ((card_powerset _).trans_le (Nat.pow_le_pow_right (by decide) le))

theorem Law.by_box {v : ι → Site n} (inj : Function.Injective v)
    {cost : ι → ℝ} {F : Site n → ℝ} {Q : ι → α → Prop} {box : ι → α → Site n}
    (cp : ∀ j ∈ T, 0 ≤ cost j) (fp : ∀ X, 0 ≤ F X)
    (sz : ∀ j ∈ T, ∀ i ∈ μ.support, v j ⊆ box j i ∧ (box j i).card ≤ b)
    (need : ∀ j ∈ T, ∀ i ∈ μ.support, Q j i → H ⊆ box j i)
    (per : ∀ j ∈ T, ∀ X ∈ boxes b H,
      cost j * μ.prob (fun i => box j i = X ∧ Q j i) ≤ F X) :
    ∑ i ∈ μ.support, μ.p i * ∑ j ∈ T, cost j * bit (Q j i) ≤
      2^b * ∑ X ∈ boxes b H, F X := by
  let V := fun j X i => box j i = X ∧ Q j i
  have each (j) (m : j ∈ T) :
      cost j * μ.prob (Q j) ≤ ∑ X ∈ boxes b H, cost j * μ.prob (V j X) := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (cp j m)
    exact Law.cover fun i l q => ⟨box j i,mem_filter.mpr
      ⟨mem_univ _,need j m i l q,(sz j m i l).2⟩,rfl,q⟩
  rw [μ.cost]
  apply le_trans (sum_le_sum each)
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro X x
  have term (j) (m : j ∈ T) : cost j * μ.prob (V j X) ≤
      if v j ⊆ X then F X else 0 := by
    split
    · exact per j m X x
    next no =>
      have z : μ.prob (V j X) = 0 := Law.zero fun i l q => no (q.1 ▸ (sz j m i l).1)
      rw [z,mul_zero]
  apply (sum_le_sum term).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (boxes_count inj (mem_filter.mp x).2.2 T) (fp X)

end
end Designs.Testing
