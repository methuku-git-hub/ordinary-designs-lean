module

public import OrdinaryDesigns.ConflictCount
public import OrdinaryDesigns.IsolatedSize
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

open Signed Residual
variable {E : ℕ} {I X : Finset (Fin w ↪ Fin n)} {δ : ℝ}

def expected (n t : ℕ) (U : Finset (Fin w)) (s θ : ℝ) :=
  (Fintype.card (Fin w ↪ Fin n) : ℝ) * sampleRate n t U s θ

theorem mult_comparison (hn : w ≤ n) (size : t ≤ U.card) :
    multiplicity n t U ≤ multiplicity n t (univ : Finset (Fin w)) ∧
    multiplicity n t (univ : Finset (Fin w)) ≤ 2^w * multiplicity n t U := by
  have u : U.card ≤ w := by simpa using card_le_univ U
  have le := size.trans (u.trans hn)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos le)
    rw [multiplicity_count le,multiplicity_count le,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ u)
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos le)
  rw [mul_left_comm (n.choose t) (2^w),multiplicity_count le,multiplicity_count le,
    card_univ,Fintype.card_fin,mul_left_comm (2^w)]
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_two_pow _ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos size)))

theorem expected_upper (hn : w ≤ n) (size : t ≤ U.card) (sp : 0 ≤ s) (tp : 0 < θ) :
    expected n t U s θ ≤ s/θ*n^t := by
  have u : U.card ≤ w := by simpa using card_le_univ U
  have nat : n.descFactorial w ≤ n^t*multiplicity n t U := by
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
    rw [multiplicity_count (size.trans (u.trans hn))]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos size)
  have le : (n.descFactorial w:ℝ) ≤ n^t*(multiplicity n t U:ℝ) := by exact_mod_cast nat
  rw [expected,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,sampleRate]
  apply (mul_le_mul_of_nonneg_right le (div_nonneg (rate_nonneg _ _ _ sp) tp.le)).trans
  calc
    _ = (rate n t U s*multiplicity n t U)/θ*n^t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (rate_bound hn size _) tp.le)
      (by positivity)

theorem rate_lower (hn : w ≤ n) (size : t ≤ U.card) (sp : 0 ≤ s) (ss : s ≤ 1) :
    s/2 ≤ rate n t U s*multiplicity n t U := by
  have pos : (1:ℝ) ≤ multiplicity n t U := by
    exact_mod_cast (show 1 ≤ multiplicity n t U from multiplicity_pos hn size)
  have z : 0 < (multiplicity n t U:ℝ) := by linarith
  rw [← div_le_iff₀ z,div_right_comm]
  exact tick_large (by positivity) ((div_le_one z).mpr (ss.trans pos))

theorem expected_lower (hn : 2*w ≤ n) (size : t ≤ U.card) (sp : 0 ≤ s) (ss : s ≤ 1)
    (tp : 0 < θ) :
    s/θ*n^t ≤ (2*widthCost w:ℝ)*expected n t U s θ := by
  have u : U.card ≤ w := by simpa using card_le_univ U
  have le : (n:ℝ)^t*multiplicity n t U ≤ (widthCost w:ℝ)*n.descFactorial w := by
    exact_mod_cast (Nat.mul_le_mul_left _ (mult_comparison (by omega : w ≤ n) size).1).trans
      (multiplicity_upper hn (size.trans u))
  rw [expected,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,sampleRate]
  calc
    _ = (2/θ)*n^t*(s/2) := by ring
    _ ≤ (2/θ)*n^t*(rate n t U s*multiplicity n t U) :=
      mul_le_mul_of_nonneg_left (rate_lower (by omega) size sp ss) (by positivity)
    _ = 2*(rate n t U s/θ)*(n^t*multiplicity n t U) := by ring
    _ ≤ 2*(rate n t U s/θ)*(widthCost w*n.descFactorial w) :=
      mul_le_mul_of_nonneg_left le (mul_nonneg (by norm_num) (div_nonneg
        (rate_nonneg _ _ _ sp) tp.le))
    _ = _ := by ring

end
end Designs.Trials
