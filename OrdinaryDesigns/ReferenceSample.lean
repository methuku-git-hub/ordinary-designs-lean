module

public import OrdinaryDesigns.TrialMultiplicity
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

variable {t h b : ℕ} {H : α → Finset (Fin n)} {G : Family n t}
  {U Y : Finset (Fin n)} {S : Finset (Finset (Fin n))} {x : Fin n} {u ρ : ℝ}

variable {w : ℕ} {D : Finset (Fin w)} {Z : Finset (Fin n)}

open Poisson

/-- Independent selection of ordered injections, calibrated to give
exact row density 1-exp(-s) for the designated points. -/
def rate (n t : ℕ) (D : Finset (Fin w)) (s : ℝ) :=
  tick (s / multiplicity n t D)

theorem rate_nonneg (n t : ℕ) (D : Finset (Fin w)) (sp : 0 ≤ s) : 0 ≤ rate n t D s :=
  tick_pos (by positivity)

theorem rate_le (n t : ℕ) (D : Finset (Fin w)) (s : ℝ) : rate n t D s ≤ 1 := tick_le _

theorem rate_bound (hn : w ≤ n) (m : t ≤ D.card) (s : ℝ) :
    rate n t D s * multiplicity n t D ≤ s := by
  have p : 0 < (multiplicity n t D:ℝ) := Nat.cast_pos.mpr (multiplicity_pos hn m)
  exact (le_div_iff₀ p).mp (tick_small _)

theorem regular_injections (hn : w ≤ n) (big : t < n) (m : t ≤ D.card)
    (sp : 0 ≤ s) (ss : s ≤ 1) :
    Regular univ (points D : (Fin w ↪ Fin n) → Finset (Fin n)) t w
      (rate n t D s) (tick s) ((w:ℝ)/(n-t:ℕ)) := by
  have pos : 0 < (multiplicity n t D:ℝ) := Nat.cast_pos.mpr (multiplicity_pos hn m)
  have le : D.card ≤ w := by simpa using card_le_univ D
  have b := (rate_bound hn m s).trans ss
  constructor
  · intro f _
    rwa [points,card_map]
  · intro Y e
    apply meet_rate (filter_subset _ _)
    change ((containing D Y).card:ℝ)*(s / multiplicity n t D) = s
    rw [← multiplicity_eq D e,mul_div_cancel₀ _ pos.ne']
  · intro Y e
    rwa [multiplicity_eq D e] at b
  intro Y Z a e ne
  have np : 0 < ((n-t:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt big)
  have pair := containing_two D a e ne
  apply le_trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr pair) (rate_nonneg n t D sp))
  apply (le_div_iff₀' np).mpr
  have eq : ((n-t:ℕ):ℝ) * multiplicity n (t+1) D =
      ((D.card-t:ℕ):ℝ)*multiplicity n t D := by exact_mod_cast multiplicity_next big D
  rw [mul_left_comm,eq,mul_left_comm]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) b).trans (by exact_mod_cast
    ((Nat.sub_le D.card t).trans le))

theorem reference_sample (b : ℕ) (m : t ≤ D.card) (sp : 0 ≤ s) (ss : s ≤ 1)
    {ε : ℝ} (ep : 0 < ε) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, pr (univ : Finset (Fin w ↪ Fin n)) (rate n t D s)
      (fun X => ¬Uniform (sample t (points D) X) b (tick s) δ) ≤ ε := by
  obtain ⟨N,big⟩ := exists_nat_gt (((2:ℝ)^b)^2*w/δ)
  filter_upwards [uniform_high b w ep dp,eventually_ge_atTop w,eventually_gt_atTop (N+t)]
    with n h hn tall
  have pos : 0 < ((n-t:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  apply h (regular_injections hn (by omega) m sp ss) (rate_nonneg _ _ _ sp)
    (rate_le _ _ _ _) (tick_pos sp) (tick_le _) (by positivity)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ pos).mpr
  rw [mul_comm δ]
  exact (div_le_iff₀ dp).mp (big.le.trans (by exact_mod_cast (show N ≤ n-t by omega)))

end
end Designs.Pattern
