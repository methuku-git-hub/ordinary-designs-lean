module

public import OrdinaryDesigns.PatternSteps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

/-- Relative error at a single new vertex, measured against n.
All forbidden coincidences with earlier vertices are included. -/
def OneStep (G : Family n t) (b : ℕ) (a ε : ℝ) : Prop :=
  ∀ V : Finset (Fin n), V.card ≤ b → ∀ S, valid t V S →
    (1-ε)*a^S.card*n ≤ (extensions G V S).card ∧
    ((extensions G V S).card:ℝ) ≤ (1+ε)*a^S.card*n

theorem relative_counts (ap : 0 < a) (al : a ≤ 1) (ep : 0 < ε) (b t : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Family n t,
      Uniform G b a δ → OneStep G b a ε := by
  let δ := ε*a^(2^b)/2
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (b/δ)
  refine ⟨δ,dp,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro G reg V bv S valid
  obtain ⟨l,u⟩ := reg V bv S valid
  have small : 2*δ ≤ ε*a^S.card := by
    unfold δ
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ap.le al (valid.card.trans
          (Nat.pow_le_pow_right (by decide) bv))) ep.le
  have v : (V.card:ℝ) ≤ δ*n := (Nat.cast_le.mpr bv).trans
    ((div_le_iff₀' dp).mp (hN.le.trans (Nat.cast_le.mpr hn)))
  have size : ((fresh V).card:ℝ) + V.card = n := by
    rw [← Nat.cast_add,fresh,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have le : ((fresh V).card:ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) V.card]
  have unit : a^S.card ≤ 1 := pow_le_one₀ ap.le al
  constructor
  · apply le_trans _ l
    calc
      _ = a^S.card*(fresh V).card+a^S.card*V.card-ε*a^S.card*n := by
        rw [← mul_add,size]; ring
      _ ≤ a^S.card*(fresh V).card+δ*n-2*δ*n := by
        apply sub_le_sub (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))
        exact (mul_le_of_le_one_left (Nat.cast_nonneg _) unit).trans v
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left le dp.le]
  apply u.trans
  exact mul_le_mul (by linarith only [small]) le (Nat.cast_nonneg _) (by positivity)

theorem OneStep.at_vertex (h : OneStep G b a ε) (size : ∀ F ∈ P, F.card = t)
    (bv : V.card ≤ b) (hf : Set.InjOn f ↑V) (x : ι) :
    (1-ε)*a^(link P V x).card*n ≤ (extensions G (V.image f) (rowsAt P V x f)).card ∧
    ((extensions G (V.image f) (rowsAt P V x f)).card:ℝ) ≤ (1+ε)*a^(link P V x).card*n := by
  simpa only [rowsAt_card hf] using
    h _ (card_image_le.trans bv) _ (valid_at (x := x) size hf)

end
end Designs.Pattern
