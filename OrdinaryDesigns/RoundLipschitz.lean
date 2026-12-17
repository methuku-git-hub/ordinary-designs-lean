module

public import OrdinaryDesigns.RoundSupport
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

theorem loss (reg : Regular C ε D G F X E u)
    (v : Face n t) (a : ι) (A : Finset ι) :
    (retained E u v A \ retained E u v (insert a A)).card ≤ b k t*C := by
  let W := (rows t u a).erase v
  have sub : retained E u v A \ retained E u v (insert a A) ⊆ star E u v ∩ zone E u W := by
    intro i hi
    obtain ⟨keep,bad⟩ := mem_sdiff.mp hi
    obtain ⟨h,free⟩ := mem_filter.mp keep
    have mem : a ∈ other E u v i := by
      by_contra no
      exact bad (mem_filter.mpr ⟨h,disjoint_insert_right.mpr ⟨no,free⟩⟩)
    obtain ⟨_,f,hf,fa⟩ := mem_zone.mp mem
    obtain ⟨ne,fi⟩ := mem_erase.mp hf
    exact mem_inter.mpr ⟨h,mem_zone.mpr
      ⟨(mem_star.mp h).1,f,mem_erase.mpr ⟨ne,fa⟩,fi⟩⟩
  apply ((card_le_card sub).trans (shared reg (notMem_erase v _))).trans
  exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans_eq (num_rows t u a))

theorem score_changes (reg : Regular C ε D G F X E u) (v : Face n t) :
    Coin.LocalChange (support E u v) ((b k t:ℝ)*C) (score E u v) := by
  intro a A
  unfold score
  split
  · have sub : retained E u v (insert a A) ⊆ retained E u v A := by
      intro i h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₁,(disjoint_insert_right.mp h₂).2⟩
    have le := loss reg v a A
    rw [card_sdiff_of_subset sub] at le
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (card_le_card sub))),neg_sub,
      ← Nat.cast_sub (card_le_card sub),← Nat.cast_mul,Nat.cast_le]
    exact le
  rename_i h
  rw [independent h,sub_self,abs_zero]

theorem score_tail (reg : Regular C ε D G F X E u)
    (pos : 0 ≤ D) (small : ε ≤ 1) (hv : v ∈ G) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {a : ℝ} (pa : 0 ≤ a) (scale : a*((b k t:ℝ)*C) ≤ 1) (z : ℝ) :
    pr E p (fun A => z ≤ |score E u v A - Coin.mean E p (score E u v)|) ≤
      2 * exp (4*b k t*D^2*(p*(a*((b k t:ℝ)*C))^2) - a*z) := by
  apply (Coin.two_sides hp hp' (support_sub E u v) (score_changes reg v) pa scale z).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub
    (mul_le_mul_of_nonneg_right (support_size reg pos small hv) (by positivity))
    le_rfl)) (by norm_num)

end
end Designs.Round
