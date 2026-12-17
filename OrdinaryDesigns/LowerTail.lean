module

public import OrdinaryDesigns.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {α : Type} [Fintype α] [Nonempty α] {d l q : ℕ} {θ p : ℝ}
    {f : ℕ → (Fin d → α) → ℕ}

theorem Progress.iterate (D : Fixing α d) (g : Progress l q p f)
    (ld : l ≤ d) (ht : 0 ≤ θ) (j : ℕ) (jl : j ≤ l) :
    (𝔼 x, weight q θ (f j (D.read x))) ≤
      exp ((-(1-exp (-θ)) * p) * D.freshCount j) := by
  induction j with
  | zero =>
    apply expect_le univ_nonempty
    intro x _
    rw [show D.freshCount 0 = 0 by simp [Fixing.freshCount], Nat.cast_zero,mul_zero]
    unfold weight
    split
    · exact exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    exact (exp_pos _).le
  | succ j ih =>
    let i : Fin d := ⟨j,jl.trans ld⟩
    have step := D.fresh_succ i
    change D.freshCount (j+1) = D.freshCount j + _ at step
    rw [step]
    have prev := ih (by omega)
    by_cases lock : i ∈ D.used
    · rw [ite_eq_left lock,add_zero]
      apply le_trans _ prev
      apply expect_le_expect
      intro x _
      have le := g.mono i jl (D.read x) (D.read x i)
      rw [Function.update_eq_self] at le
      exact weight_le ht le
    rw [ite_eq_right lock,Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add,mul_comm (exp (_ * _))]
    apply le_trans _ (mul_le_mul_of_nonneg_left prev (exp_pos _).le)
    rw [resample (fun x => weight q θ (f (j+1) (D.read x))) i, mul_expect]
    apply expect_le_expect
    intro x _
    simp only [D.read_update lock]
    exact g.avg ht i jl (D.read x)

/-- Lower tail under arbitrary exposure of at most r positions. No
independence between the several row counts is required. -/
theorem Progress.tail (D : Fixing α d) (g : Progress l q p f)
    (ld : l ≤ d) (ht : 0 ≤ θ) (hp : 0 ≤ p) {r : ℕ} (lock : D.used.card ≤ r) :
    D.prob (fun x => f l x < q) ≤
      exp (θ*q - (1-exp (-θ))*p*((l : ℝ)-r)) := by
  have le : (l : ℝ) - r ≤ D.freshCount l := by
    rw [sub_le_iff_le_add,← Nat.cast_add]
    exact Nat.cast_le.mpr ((D.fresh_lower ld).trans (Nat.add_le_add le_rfl lock))
  have coeff : 0 ≤ 1-exp (-θ) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  calc
    _ ≤ exp (θ*q) * (𝔼 x, weight q θ (f l (D.read x))) := by
      rw [Fixing.prob,chance,mul_expect]
      apply expect_le_expect
      intro x _
      by_cases h : f l (D.read x) < q
      · rw [bit_yes h,weight,ite_eq_left h,← exp_add,Real.one_le_exp_iff]
        have a := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) ht
        linarith
      rw [bit_no h]
      exact mul_nonneg (exp_pos _).le (weight_nonneg _ _ _)
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (g.iterate D ld ht l le_rfl) (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp,neg_mul,neg_mul,← sub_eq_add_neg]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left le (mul_nonneg coeff hp)) _

end
end Designs.Draw
