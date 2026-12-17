module

public import OrdinaryDesigns.WeightedLemma
public import OrdinaryDesigns.RoundMean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Lopsided
open Finset Local Real
open scoped Classical
noncomputable section

variable {α ι : Type} [dα : DecidableEq α] {A : Finset α} {I S T : Finset ι}
  {P : ι → Finset α → Prop} {p : ℝ} {f g : Finset α → Prop}

variable {V H : Finset α} {z : ℝ}

theorem specified (p : ℝ) (sub : H ⊆ A) :
    pr A p (fun S => H ⊆ S) = p^H.card := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert i H hi ih =>
    obtain ⟨mem,sub⟩ := insert_subset_iff.mp sub
    simp only [insert_subset_iff,card_insert_of_notMem hi,pow_succ']
    rw [pr_independent A p (fun S => i ∈ S) (fun S => H ⊆ S) ?_,Round.present p mem,ih sub]
    intro x _
    by_cases h : x = i
    · subst x
      exact Or.inr fun D => ⟨fun s j m => (mem_insert.mp (s m)).resolve_left
        (fun eq => hi (eq ▸ m)),fun s => s.trans (subset_insert _ _)⟩
    exact Or.inl fun D => by simp [Ne.symm h]

theorem average (p : ℝ) (sub : V ⊆ A) :
    Coin.mean A p (fun D => ((V ∩ D).card:ℝ)) = V.card*p := by
  let f (i : α) (D : Finset α) : ℝ := if i ∈ D then 1 else 0
  have eq (D : Finset α) : ((V ∩ D).card:ℝ) = ∑ i ∈ V, f i D := by
    simp [f]
  simp_rw [eq]
  rw [Coin.expectation_sum]
  have one (i : α) (m : i ∈ V) : Coin.mean A p (f i) = p :=
    (Coin.indicator A p (fun D => i ∈ D)).trans (Round.present p (sub m))
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul]

theorem one_change {β : Type} (V : Finset β) : Coin.LocalChange V 1 (fun D => ((V ∩ D).card : ℝ)) := by
    intro x D
    have a : V ∩ insert x D = if x ∈ V then insert x (V ∩ D) else V ∩ D := by
      ext y
      by_cases hx : x ∈ V <;> by_cases e : y = x <;> simp [hx,e]
    dsimp only
    rw [a]
    split
    · by_cases m : x ∈ V ∩ D
      · simp [insert_eq_of_mem m]
      simp [card_insert_of_notMem m]
    simp

theorem half_mean (hp : 0 ≤ p) (hp' : p ≤ 1) (sub : V ⊆ A)
    (h : 2*z ≤ V.card*p) :
    pr A p (fun D => ((V ∩ D).card : ℝ) < z) ≤ exp (-(V.card*p)/16) := by
  have one : Coin.LocalChange V 1 (fun D => ((V ∩ D).card : ℝ)) := by
    rw [show dα =
      (fun a b => Classical.propDecidable (a=b)) from Subsingleton.elim _ _]
    exact one_change V
  have b := Coin.one_side hp hp' sub one (a := -(1/4:ℝ)) (by norm_num) (V.card*p/8)
  rw [average p sub] at b
  refine (pr_mono hp hp' ?_).trans (b.trans_eq ?_)
  · intro D _ m
    linarith
  congr 1
  norm_num
  ring

theorem joint_tail (hp : 0 ≤ p) (hp' : p ≤ 1) (sub : V ⊆ A)
    (forced : H ⊆ A) (h : 2*z ≤ V.card*p) :
    pr A p (fun D => H ⊆ D ∧ ((V ∩ D).card : ℝ) < z) ≤
      p^H.card * exp (-(V.card*p)/16) := by
  have opp : Opposed A (fun D => H ⊆ D) (fun D => ((V ∩ D).card : ℝ) < z) := by
    intro i _
    refine ⟨Or.inr ?_,Or.inl fun D s => s.trans (subset_insert _ _)⟩
    intro D m
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card
      (inter_subset_inter (Subset.refl _) (subset_insert _ _)))) m
  apply (opposite hp hp' opp).trans
  rw [specified p forced]
  exact mul_le_mul_of_nonneg_left (half_mean hp hp' sub h) (pow_nonneg hp _)

end
end Designs.Lopsided
