module

public import OrdinaryDesigns.TapeBudget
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

/-- A placement density s is requested only after the budget b and
the fixed probability θ of retaining an offered position are known. -/
def Affordable (b w : ℕ) (θ s : ℝ) :=
  2*s ≤ θ ∧ 32*(2:ℝ)^w*(b+1)*s ≤ θ

theorem affordable_pos (b w : ℕ) (tp : 0 < θ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≤ s₀, Affordable b w θ s := by
  refine ⟨min (θ/2) (θ/(32*2^w*(b+1))),by positivity,?_⟩
  intro s h
  obtain ⟨x,y⟩ := le_min_iff.mp h
  exact ⟨by linarith,(le_div_iff₀' (by positivity)).mp y⟩

theorem bernoulli_trials (ht : 1 ≤ t) (size : t ≤ U.card) (hn : 2*w ≤ n)
    (big : 32*(b+1) ≤ n) (tp : 0 < θ) (sp : 0 < s) (pay : Affordable b w θ s)
    (ok : pr univ (sampleRate n t U s θ)
      (fun X => ¬Succeeds D q H a U G F R X) ≤ 1/4) :
    ∃ m : ℕ, b*m ≤ n^t ∧ Fintype.card (Tape n m w) ≤
        2*(univ.filter (Supplied (m := m) D q H a U G F R)).card := by
  obtain ⟨m,low,large,cost⟩ := draw_count ht big
  let L := multiplicity n t U
  have pos : 0 < (L:ℝ) := Nat.cast_pos.mpr (multiplicity_pos (by omega) size)
  have max : ((n^w:ℕ):ℝ) ≤ 2^w * (2*((b:ℝ)+1)*m)*L := by
    exact_mod_cast (mult_lower hn size).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost))
  have price : 8*((n^w:ℕ):ℝ)*(2*s/θ/L) ≤ m := by
    calc
      _ ≤ 8*(2^w * (2*((b:ℝ)+1)*m)*L)*(2*s/θ/L) := by gcongr
      _ = (32*2^w*((b:ℝ)+1)*s/θ)*m := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one tp).mpr pay.2)
  have hp := div_nonneg (rate_nonneg n t U sp.le) tp.le
  exact ⟨m,low,tape_transfer (by omega) hp (sample_rate_le sp.le tp pay.1 (by omega) size)
    (by positivity) (extra_le price large) ok⟩

theorem mark_transfer (m : t ≤ U.card) (tp : 0 < θ) (ts : θ ≤ 1) (sp : 0 < s)
    (aff : 2*s ≤ θ) (hn : w ≤ n) (bad : Finset (Fin w ↪ Fin n) → Prop) (δ : ℝ) :
    δ * pr univ (sampleRate n t U s θ) (fun S => δ < pr S θ bad) ≤
      pr univ (rate n t U s) bad := by
  have b := bad_marks (div_nonneg (rate_nonneg n t U sp.le) tp.le)
    ((sample_rate_le sp.le tp aff hn m).trans (tick_le _)) tp.le ts univ bad δ
  rw [div_mul_cancel₀ _ tp.ne'] at b
  exact b

end
end Designs.Trials
