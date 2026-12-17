module

public import OrdinaryDesigns.IsolatedTrials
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

open Coin
variable {B : Finset α} {N : α → Finset α} {b : ℝ}

theorem markov (hp : 0 ≤ p) (hs : p ≤ 1) {f : Finset α → ℝ} (pos : ∀ X, 0 ≤ f X)
    (A : Finset α) (b : ℝ) :
    b*pr A p (fun X => b < f X) ≤ mean A p f := by
  rw [← indicator,← linear]
  apply Coin.mono hp hs
  intro X _
  split
  next h => simpa using h.le
  rw [mul_zero]; exact pos _

theorem three {f a b c : Finset α → Prop} (hp : 0 ≤ p) (hs : p ≤ 1)
    (imp : ∀ X ⊆ A, f X → a X ∨ b X ∨ c X) :
    pr A p f ≤ pr A p a + (pr A p b + pr A p c) := by
  rw [pr_split A p f a]
  apply add_le_add
  · exact pr_mono hp hs fun _ _ h => h.2
  rw [pr_split A p _ b]
  exact add_le_add (pr_mono hp hs fun _ _ h => h.2)
    (pr_mono hp hs fun X s h => ((imp X s h.1.1).resolve_left h.1.2).resolve_left h.2)

variable [DecidableEq α]

def Typical (B : Finset α) (N : α → Finset α) (b δ : ℝ) (X : Finset α) :=
  b/4 ≤ ((isolated B N X).card:ℝ) ∧ (X.card:ℝ) ≤ 32*b ∧
    ((X \ isolated B N X).card : ℝ) ≤ 64*δ*b

theorem typical (hp : 0 ≤ p) (hs : p ≤ 1) (dp : 0 < δ) (ds : 256*δ ≤ 1)
    (small : ∀ i ∈ A, p*(N i).card ≤ δ)
    (sub : ∀ i ∈ A, N i ⊆ A) (no : ∀ i ∈ A, i ∉ N i)
    (few : (B.card:ℝ) ≤ δ*A.card) (eq : A.card*p = b) (big : 512 ≤ b) :
    pr A p (fun X => ¬Typical B N b δ X) ≤ 1/8 := by
  have bp : 0 < b := by linarith
  let low := fun X : Finset α => (X.card:ℝ) < b/2
  let high := fun X : Finset α => 32*b < (X.card:ℝ)
  let lost := fun X => 64*δ*b < ((X \ isolated B N X).card : ℝ)
  have l : pr A p low ≤ 1/32 := by
    have z := Lopsided.half_mean hp hs (V := A) (Subset.refl _) (show 2*(b/2) ≤ A.card*p by
      rw [eq]; linarith)
    rw [eq] at z
    apply le_trans _ (z.trans ?_)
    · exact pr_mono hp hs fun X s h => by rw [inter_eq_right.mpr s]; exact h
    rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (b/16)]
  have h : pr A p high ≤ 1/32 := by
    have val : mean A p (fun X => (X.card:ℝ)) = b :=
      (mean_eq (v := fun X => ((A ∩ X).card:ℝ)) (fun X s => by rw [inter_eq_right.mpr s])).trans
        ((Lopsided.average p (Subset.refl _)).trans eq)
    have a := (markov hp hs (fun X => Nat.cast_nonneg X.card) A (32*b)).trans_eq val
    apply le_of_mul_le_mul_left _ bp
    unfold high
    linarith only [a]
  have d : pr A p lost ≤ 1/32 := by
    have e := expected_lost hp hs dp.le small sub no few
    rw [eq] at e
    have a := (markov hp hs (fun X => Nat.cast_nonneg (X \ isolated B N X).card)
      A (64*δ*b)).trans e
    apply le_of_mul_le_mul_left _ (mul_pos dp bp)
    unfold lost
    linarith only [a]
  apply le_trans (three (a := low) (b := high) (c := lost) hp hs ?_)
  · linarith
  intro X _ bad
  by_contra! z
  obtain ⟨a,u,r⟩ := z
  unfold low at a
  unfold high at u
  unfold lost at r
  have v : (X.card:ℝ) = (isolated B N X).card + ((X \ isolated B N X).card:ℝ) := by
    have sub : isolated B N X ⊆ X := filter_subset _ _
    rw [← Nat.cast_add,card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub)]
  exact bad ⟨by linarith [mul_le_mul_of_nonneg_right ds bp.le],le_of_not_gt u,le_of_not_gt r⟩

end
end Designs.Pattern
