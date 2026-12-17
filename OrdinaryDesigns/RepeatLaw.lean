module

public import OrdinaryDesigns.RoundLaw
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

open Residual

def Law (r : ℝ) (G : Family n t) (F X : Family n k) :=
  ∃ (σ : Type) (_ : Fintype σ) (V : σ → Family n t) (w : σ → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i, V i ⊆ G ∧ Partial (loadOf G) (loadOf (V i)) F X) ∧
    ∀ W ⊆ G, ∑ i with W ⊆ V i, w i ≤ exp (-r*W.card)

theorem initial (G : Family n t) (F X : Family n k) : Law 0 G F X := by
  refine ⟨Unit,inferInstance,fun _ => G,fun _ => 1,fun _ => zero_le_one,by simp,
    fun _ => ⟨Subset.refl _,∅,disjoint_empty_left _,empty_subset _,fun e => by simp [degree]⟩,?_⟩
  intro W sub
  simp [sub]

theorem compose {r s : ℝ} (ht : t ≤ k) (step : StepLaw C ε D r G F X u)
    (next : ∀ (V : Family n t) S, Regular C ε D V F X S u → Law s V F X) : Law (r+s) G F X := by
  obtain ⟨σ,inst,V,S,w,pos,norm,valid,test⟩ := step
  have follows (i) := next (V i) (S i) (valid i).2.2
  unfold Law at follows
  choose τ inst' U q nn total done law using follows
  let _ : ∀ i, Fintype (τ i) := inst'
  let out := fun a : Σ i, τ i => U a.1 a.2
  let mass := fun a : Σ i, τ i => w a.1*q a.1 a.2
  refine ⟨Σ i, τ i,inferInstance,out,mass,
    fun a => mul_nonneg (pos a.1) (nn a.1 a.2),?_,?_,?_⟩
  · simp only [Fintype.sum_sigma,mass,← mul_sum,total,mul_one,norm]
  · rintro ⟨i,j⟩
    refine ⟨(done i j).1.trans (valid i).1,?_⟩
    have h := Repair.combine ht (valid i).2.1 (done i j).2
    simpa [out] using h
  intro W sub
  have one (i) (_ : i ∈ univ) :
      (∑ j : τ i, if W ⊆ out ⟨i,j⟩ then mass ⟨i,j⟩ else 0) ≤
        (if W ⊆ V i then w i else 0) * exp (-s*W.card) := by
    by_cases h : W ⊆ V i
    · rw [ite_eq_left h]
      apply le_trans _ (mul_le_mul_of_nonneg_left (law i W h) (pos i))
      rw [sum_filter,mul_sum]
      exact le_of_eq (sum_congr rfl fun j _ => by
        by_cases b : W ⊆ U i j <;> simp [out,mass,b])
    have no (j) : ¬ W ⊆ out ⟨i,j⟩ := fun b => h (b.trans (done i j).1)
    simp [h,no]
  rw [sum_filter,Fintype.sum_sigma]
  apply (sum_le_sum one).trans
  rw [← sum_mul,← sum_filter]
  apply (mul_le_mul_of_nonneg_right (test W sub) (exp_pos _).le).trans_eq
  rw [← exp_add]; congr 1; ring

theorem conclude {r : ℝ} {Y : ℕ} (hy : 0 < Y)
    (big : log Y ≤ r) (law : Law r G F X) : Leftovers Y G F X := by
  obtain ⟨σ,inst,V,w,pos,norm,done,test⟩ := law
  refine ⟨σ,inst,V,w,pos,norm,?_,done⟩
  intro W
  by_cases h : W ⊆ G
  · apply (mul_le_mul_of_nonneg_left (test _ h) (Nat.cast_nonneg _)).trans
    rw [Thin.power_exact _ hy,← exp_add,← exp_zero]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α := ℝ) W.card)]
  have no (i) : ¬W ⊆ V i := fun h' => h (h'.trans (done i).1)
  simp [no]

end
end Designs.Round
