module

public import OrdinaryDesigns.SurvivingBlocks
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

open Pattern Balance Extension
variable {C J : ℕ} {T : Face n k} {B : Family n t} {F : Family n k}

variable {M : ℕ} [NeZero M] {δ r : ℝ}

theorem menu_rates (k t h : ℕ) (cp : 0 < c) (cs : c ≤ 1) :
    ∃ p δ : ℝ, 0 < p ∧ p < 1 ∧ 0 < δ ∧ 0 < target k t h p true-δ ∧
      1-c/4 ≤ target k t h p false-δ := by
  let p := c/(8*((b k t:ℝ)+1))
  have pp : 0 < p := by unfold p; positivity
  have pa : p*(8*((b k t:ℝ)+1)) = c := div_mul_cancel₀ _ (by positivity)
  have ps : p < 1 := by nlinarith [mul_nonneg pp.le (Nat.cast_nonneg (b k t) : (0:ℝ) ≤ _)]
  have pos : 0 < chance k t h p := by unfold chance; have := sub_pos.mpr ps; positivity
  obtain ⟨δ,dp,small⟩ := exists_between (show (0:ℝ) < min (chance k t h p) (c/8) by positivity)
  obtain ⟨l,r⟩ := lt_min_iff.mp small
  exact ⟨p,δ,pp,ps,dp,sub_pos.mpr l,by simp [target]; linarith⟩

theorem rich_clean (m : Many J A F e) (small : ρ*J ≤ 1) (rp : 0 < ρ) :
    RichAt ρ A F e := by
  have size : Designs.B n k t ≤ n^Designs.d k t :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  unfold RichAt
  rw [offer_options]
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (size.trans m)) rp.le).trans
  rw [Nat.cast_mul,← mul_assoc]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) small

/-- Put aside a bounded number of rows per tile. This permits an offer
to use several distinct rows of a single tile. -/
theorem menu_selection (ht : t < k) (M : ℕ) [NeZero M] (cp : 0 < c) (cs : c ≤ 1) :
    ∀ᶠ h : ℕ in atTop, ∀ β : ℝ, 0 < β → ∀ J : ℕ, 1 ≤ J → ∃ C : ℕ, 1 ≤ C ∧
      ∀ᶠ n : ℕ in atTop,
      ∀ (tiles : Finset (Family n t)) (A : Family n t) (F : Family n k) (D : ℝ),
        SeparateTiles tiles → Shape h tiles → (∀ T ∈ tiles, T ⊆ A) →
        (∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) → β*Designs.B n k t ≤ D → Before M tiles A F c D →
        ∃ P ⊆ A, (∀ e, Many J A F e → Many C P F e) ∧
          ∃ K : Family n k, Disjoint K F ∧ DenseTests M tiles A P K (c/2) D := by
  filter_upwards [eventual_heavy ht M (show 0 < c/4 by positivity) (b k t)] with h heavy
  intro β bp J jp
  obtain ⟨p,δ,pp,ps,dp,pos,rate⟩ := menu_rates k t h cp cs
  let r := target k t h p true-δ
  obtain ⟨C,sz⟩ := exists_nat_gt ((J:ℝ)/r)
  have rp : 0 < r := pos
  have enough := (div_lt_iff₀ rp).mp sz
  have cp' : 1 ≤ C := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) sz)
  let ρ := min (c*β) (1/(J:ℝ))
  have up : 0 < ρ := by unfold ρ; positivity
  have low : ρ*J ≤ 1 := (le_div_iff₀ (Nat.cast_pos.mpr jp)).mp (min_le_right _ _)
  refine ⟨C,cp',?_⟩
  filter_upwards [all_rows ht h pp.le ps.le up dp] with n choose
  intro tiles A F D sep sh sub cover size before
  obtain ⟨P,v,cap,ok⟩ := choose tiles A F sep sh
  refine ⟨P,v,fun e m => many_kept m (ok e (rich_clean m low up) true) enough.le,
    keptBlocks (legal A F) P,?_,?_⟩
  · exact disjoint_left.mpr fun T m => (mem_filter.mp (mem_filter.mp m).1).2.1
  apply keep_density cp cs sep sub cover before cap (heavy _ sh) _ rate
  intro e m
  apply ok e
  rw [RichAt,offer_star F m]
  apply le_trans _ (before.lower e m)
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left size cp.le)

end
end Designs.Trimming
