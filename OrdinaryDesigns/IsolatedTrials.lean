module

public import OrdinaryDesigns.MarkTrials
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
variable {B : Finset α} {N : α → Finset α}

variable [DecidableEq α]

def isolated (B : Finset α) (N : α → Finset α) (X : Finset α) :=
  X.filter fun i => i ∉ B ∧ ¬meet (N i) X

theorem lost_at {i : α} (m : i ∈ A) (hp : 0 ≤ p) (hs : p ≤ 1)
    (small : p*(N i).card ≤ δ) (dp : 0 ≤ δ) (sub : N i ⊆ A) (no : i ∉ N i) :
    pr A p (fun X => i ∈ X \ isolated B N X) ≤ (if i ∈ B then p else 0) + p*δ := by
  by_cases b : i ∈ B
  · rw [ite_eq_left b]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hp dp))
    apply le_trans _ (Round.present p m).le
    exact pr_mono hp hs fun _ _ h => (mem_sdiff.mp h).1
  have sep (j) (_ : j ∈ A) :
      (∀ X : Finset α, i ∈ insert j X ↔ i ∈ X) ∨
        (∀ X, meet (N i) (insert j X) ↔ meet (N i) X) := by
    by_cases eq : i = j
    · subst j
      right
      intro X
      simp only [meet,mem_insert]
      exact ⟨fun ⟨y,a,b⟩ => ⟨y,a,b.resolve_left (fun eq => no (eq ▸ a))⟩,
        fun ⟨y,a,b⟩ => ⟨y,a,.inr b⟩⟩
    exact .inl fun _ => by simp [eq]
  rw [ite_eq_right b,zero_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left ((meet_le hp hs sub).trans small) hp)
  have ind := pr_independent A p (fun X => i ∈ X) (meet (N i)) sep
  rw [Round.present p m] at ind
  rw [← ind]
  apply pr_mono hp hs
  intro X _ h
  obtain ⟨a,k⟩ := mem_sdiff.mp h
  exact ⟨a,by_contra fun c => k (mem_filter.mpr ⟨a,b,c⟩)⟩

theorem expected_lost (hp : 0 ≤ p) (hs : p ≤ 1) (dp : 0 ≤ δ)
    (small : ∀ i ∈ A, p*(N i).card ≤ δ)
    (sub : ∀ i ∈ A, N i ⊆ A) (no : ∀ i ∈ A, i ∉ N i)
    (few : (B.card:ℝ) ≤ δ*A.card) :
    mean A p (fun X => ((X \ isolated B N X).card:ℝ)) ≤ 2*δ*(A.card*p) := by
  let f (i : α) (X : Finset α) := bit (i ∈ X \ isolated B N X)
  have eq : mean A p (fun X => ((X \ isolated B N X).card:ℝ)) =
      mean A p (fun X => ∑ i ∈ A, f i X) := by
    apply mean_eq
    intro X x
    unfold f
    rw [count_bit,show A.filter (· ∈ X \ isolated B N X) = X \ isolated B N X by
      ext i
      simp only [mem_filter]
      exact and_iff_right_of_imp fun m => x (mem_sdiff.mp m).1]
  have a (i) (m : i ∈ A) :
      mean A p (f i) ≤ (if i ∈ B then p else 0) + p*δ :=
    (@Coin.indicator α A p (fun X => i ∈ X \ isolated B N X)
      (fun _ => Classical.propDecidable _)).trans_le
      (lost_at m hp hs (small i m) dp (sub i m) (no i m))
  rw [eq,expectation_sum]
  apply le_trans (sum_le_sum a)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have le : ((A.filter (· ∈ B)).card:ℝ) ≤ δ*A.card :=
    (Nat.cast_le.mpr (card_le_card fun i m => (mem_filter.mp m).2)).trans few
  linarith only [mul_le_mul_of_nonneg_right le hp]

end
end Designs.Pattern
