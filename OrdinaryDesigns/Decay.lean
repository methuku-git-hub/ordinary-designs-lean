module

public import OrdinaryDesigns.Probe
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {α : Type} [Fintype α] [Nonempty α] {d l q : ℕ} {θ p : ℝ}

/-- Once the target is reached the test has zero weight. -/
def weight (q : ℕ) (θ : ℝ) (a : ℕ) := if a < q then exp (-θ * a) else 0

theorem weight_nonneg (q : ℕ) (θ : ℝ) (a : ℕ) : 0 ≤ weight q θ a := by
  unfold weight; split <;> positivity

theorem weight_le (ht : 0 ≤ θ) {a b : ℕ} (h : a ≤ b) :
    weight q θ b ≤ weight q θ a := by
  by_cases hb : b < q
  · rw [weight,weight,ite_eq_left hb,ite_eq_left (h.trans_lt hb),exp_le_exp]
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr h) (neg_nonpos.mpr ht)
  rw [weight,ite_eq_right hb]; exact weight_nonneg _ _ _

theorem one_weight (ht : 0 ≤ θ) {a b : ℕ} (h : a ≤ b) :
    weight q θ b ≤ (1 - (1 - exp (-θ)) * bit (a < b)) * weight q θ a := by
  rcases h.eq_or_lt with rfl|lt
  · simp [bit]
  rw [bit_yes lt,mul_one,sub_sub_cancel]
  by_cases hb : b < q
  · apply (weight_le (q := q) ht (show a+1 ≤ b from lt)).trans
    rw [weight,weight,ite_eq_left (lt_of_le_of_lt (show a+1 ≤ b from lt) hb),ite_eq_left (lt.trans hb),
      ← exp_add,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by congr 1; ring)
  rw [weight,ite_eq_right hb]
  exact mul_nonneg (exp_pos _).le (weight_nonneg _ _ _)

/-- The score can depend on the previous draws. Only a lower bound on
the chance of an increment, while the score is small, is needed. -/
structure Progress (l q : ℕ) (p : ℝ) (f : ℕ → (Fin d → α) → ℕ) : Prop where
  mono : ∀ j : Fin d, j.val < l → ∀ x u, f j.val x ≤ f (j.val+1) (Function.update x j u)
  gain : ∀ j : Fin d, j.val < l → ∀ x, f j.val x < q →
    p ≤ chance (fun u => f j.val x < f (j.val+1) (Function.update x j u))

variable {f : ℕ → (Fin d → α) → ℕ}

theorem Progress.avg (g : Progress l q p f) (ht : 0 ≤ θ) (j : Fin d) (hj : j.val < l)
    (x : Fin d → α) :
    (𝔼 u, weight q θ (f (j.val+1) (Function.update x j u))) ≤
    exp (-(1-exp (-θ)) * p) * weight q θ (f j.val x) := by
  let P := fun u => f j.val x < f (j.val+1) (Function.update x j u)
  have ok (u) (_ : u ∈ univ) : weight q θ (f (j.val+1) (Function.update x j u)) ≤
      (1 - (1 - exp (-θ)) * bit (P u)) * weight q θ (f j.val x) :=
    one_weight ht (g.mono j hj x u)
  apply (expect_le_expect ok).trans
  rw [← expect_mul,expect_sub_distrib,Fintype.expect_const,← mul_expect]
  by_cases small : f j.val x < q
  · apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _ _)
    have h := mul_le_mul_of_nonneg_left (g.gain j hj x small)
      (show 0 ≤ 1 - exp (-θ) from sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    unfold chance at h
    apply le_trans _ (Real.add_one_le_exp _)
    change 1 - (1 - exp (-θ)) * chance P ≤ _
    change (1 - exp (-θ)) * p ≤ (1 - exp (-θ)) * chance P at h
    linarith only [h]
  rw [weight,ite_eq_right small,mul_zero,mul_zero]

namespace Fixing

variable (D : Fixing α d)

def freshCount (j : ℕ) := (univ.filter fun i : Fin d => i.val < j ∧ i ∉ D.used).card

omit [Fintype α] [Nonempty α] in
theorem fresh_succ (j : Fin d) : D.freshCount (j.val+1) =
    D.freshCount j.val + if j ∈ D.used then 0 else 1 := by
  let A := univ.filter fun i : Fin d => i.val < j.val ∧ i ∉ D.used
  have eq : (univ.filter fun i : Fin d => i.val < j.val+1 ∧ i ∉ D.used) =
      if j ∈ D.used then A else insert j A := by
    ext i
    by_cases ij : i = j
    · subst i; split <;> simp_all [A]
    split <;> simp [A,ij,le_iff_lt_or_eq,Fin.val_inj]
  rw [freshCount,eq]
  split
  · exact (Nat.add_zero _).symm
  exact card_insert_of_notMem (by simp [A])

omit [Fintype α] [Nonempty α] in
theorem fresh_lower (ld : l ≤ d) : l ≤ D.freshCount l + D.used.card := by
  let s := univ.filter fun i : Fin d => i.val < l ∧ i ∉ D.used
  let emb : Fin l → Fin d := Fin.castLE ld
  have sub : univ.image emb ⊆ s ∪ D.used := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    by_cases h : emb i ∈ D.used
    · exact mem_union.mpr (Or.inr h)
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,i.isLt,h⟩))
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ (Fin.castLE_injective _),card_univ,Fintype.card_fin] at h
  exact h

end Fixing
end
end Designs.Draw
