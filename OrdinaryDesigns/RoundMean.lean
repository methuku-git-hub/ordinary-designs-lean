module

public import OrdinaryDesigns.RoundLipschitz
import Mathlib.Algebra.Order.Ring.Pow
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

theorem present (p : ℝ) (hi : i ∈ E) : pr E p (fun A => i ∈ A) = p := by
  have no : pr (E.erase i) p (fun A => i ∈ A) = 0 :=
    (pr_congr (g := fun _ => False) (fun A h => iff_false_intro
      (fun ha => notMem_erase i E (h ha)))).trans (pr_false _ _)
  rw [← insert_erase hi,pr_insert (notMem_erase _ _),no]
  simp

theorem absent (p : ℝ) (sub : A ⊆ E) :
    pr E p (fun S => Disjoint A S) = (1-p)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    obtain ⟨mem,sub⟩ := insert_subset_iff.mp sub
    have one : pr E p (fun S => i ∉ S) = 1-p :=
      (pr_compl E p (fun S => i ∈ S)).trans (by rw [present p mem])
    simp only [disjoint_insert_left,card_insert_of_notMem hi,pow_succ']
    rw [pr_independent E p (fun S => i ∉ S) (fun S => Disjoint A S) ?_,one,ih sub]
    intro x _
    by_cases h : x = i
    · exact Or.inr fun D => by simp [h,disjoint_insert_right,hi]
    exact Or.inl fun D => by simp [Ne.symm h]

theorem pair_prob (p : ℝ) (hi : i ∈ E) (hj : j ∈ E) (ne : i ≠ j) :
    pr E p (fun A => i ∈ A ∧ j ∈ A) = p^2 := by
  rw [pr_independent E p (fun A => i ∈ A) (fun A => j ∈ A) ?_,
    present p hi,present p hj,sq]
  intro a _
  by_cases h : i = a
  · exact Or.inr fun _ => by simp [← h,Ne.symm ne]
  exact Or.inl fun _ => by simp [h]

theorem expectation (E : Finset ι) (u : ι → Face n k) (v : Face n t) (p : ℝ) :
    Coin.mean E p (score E u v) = ∑ i ∈ star E u v, (1-p)^(other E u v i).card := by
  let h (i : ι) (A : Finset ι) : ℝ := if Disjoint (other E u v i) A then 1 else 0
  have eq : score E u v = fun A => ∑ i ∈ star E u v, h i A := by
    funext A
    unfold score retained h
    rw [sum_boole]
  rw [eq,Coin.expectation_sum]
  apply sum_congr rfl
  intro i _
  unfold h
  rw [Coin.indicator]
  exact absent p (zone_sub _ _ _)

theorem miss_exp (hp : p ≤ 1) (r : ℕ) : (1-p)^r ≤ exp (-(r:ℝ)*p) := by
  have cmp : 1-p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr hp) cmp r).trans_eq
  rw [← exp_nat_mul,mul_neg,neg_mul]

theorem miss_bounds (hp : 0 ≤ p) (hp' : p ≤ 1) (r : ℕ) (small : (r:ℝ)*p ≤ 1) :
    |(1-p)^r - (1-r*p)| ≤ ((r:ℝ)*p)^2 := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -p by linarith) r
  rw [← sub_eq_add_neg,mul_neg,← sub_eq_add_neg] at h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have cmp := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := -((r:ℝ)*p))
    (by rw [abs_neg,abs_of_nonneg (by positivity)]; exact small))).2
  have upper := miss_exp hp' r
  rw [neg_mul] at upper
  linarith only [cmp,upper]

end
end Designs.Round
