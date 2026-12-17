module

public import OrdinaryDesigns.WitnessTail
public import OrdinaryDesigns.Exposure
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A : Finset α} {I : Finset ι} {V : ι → Finset α}
  {P : ι → Finset α → Prop} {p a s δ C : ℝ} {n : ℕ}

def hits (I : Finset ι) (V : ι → Finset α) (x : α) := I.filter fun i => x ∈ V i

def count (I : Finset ι) (P : ι → Finset α → Prop) (X : Finset α) :=
  ∑ i ∈ I, bit (P i X)

def Uses (I : Finset ι) (V : ι → Finset α) (P : ι → Finset α → Prop) :=
  ∀ i ∈ I, ∀ x ∉ V i, ∀ X, P i (insert x X) ↔ P i X

theorem count_eq (I : Finset ι) (P : ι → Finset α → Prop) (X : Finset α) :
    count I P X = ((I.filter fun i => P i X).card:ℝ) := by
  rw [count]
  simp [bit]

theorem mean_count (A : Finset α) (p : ℝ) (h : ∀ i ∈ I, s ≤ pr A p (P i)) :
    I.card*s ≤ Coin.mean A p (count I P) := by
  unfold count
  rw [Coin.expectation_sum]
  have eq (i) : Coin.mean A p (fun X => bit (P i X)) = pr A p (P i) := Coin.indicator _ _ _
  simpa only [eq,sum_const,nsmul_eq_mul] using! sum_le_sum h

theorem count_bit (I : Finset ι) (f : ι → Prop) [DecidablePred f] :
    ∑ i ∈ I, bit (f i) = ((I.filter f).card:ℝ) := by
  rw [card_filter,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by by_cases h : f i <;> simp [bit,h]

theorem total_hits (A : Finset α) (small : ∀ i ∈ I, ((V i).card:ℝ) ≤ C) :
    ∑ x ∈ A, ((hits I V x).card:ℝ) ≤ I.card*C := by
  have eq (x) : ((hits I V x).card:ℝ) = ∑ i ∈ I, bit (x ∈ V i) := by
    exact (count_bit I (fun i => x ∈ V i)).symm
  simp_rw [eq]
  rw [sum_comm]
  apply le_trans _ ((sum_le_sum small).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  apply sum_le_sum
  intro i _
  rw [count_bit A (fun x => x ∈ V i)]
  exact Nat.cast_le.mpr (card_le_card fun _ m => (mem_filter.mp m).2)

theorem change (h : Uses I V P) (ap : 0 ≤ a) (A : Finset α) :
    Coin.Changes A (fun x => a*(hits I V x).card) (fun X => -a*count I P X) := by
  intro x _ D
  dsimp only
  rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg ap]
  apply mul_le_mul_of_nonneg_left _ ap
  rw [count,count,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have eq : ((hits I V x).card:ℝ) = ∑ i ∈ I, bit (x ∈ V i) := (count_bit I (fun i => x ∈ V i)).symm
  rw [eq]
  apply sum_le_sum
  intro i m
  by_cases z : x ∈ V i
  · rw [bit_yes z]
    by_cases a : P i (insert x D) <;> by_cases b : P i D <;> simp [bit,a,b]
  simp [h i m x z D,z]

end
end Designs.Pattern
