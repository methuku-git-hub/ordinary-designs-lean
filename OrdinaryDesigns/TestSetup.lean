module

public import OrdinaryDesigns.TestRowCount
public import OrdinaryDesigns.Scales
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {i : Pick n t} {F : Face n t → Site n} {y : Face n t}

def fee (b : ℕ) : ℝ := 2^b * (2*(b.factorial:ℝ))

theorem fee_ge (b : ℕ) : 1 ≤ fee b := by
  have p : 1 ≤ (b.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos b
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_mul_of_one_le_of_one_le (by norm_num) p)

theorem fee_pos (b : ℕ) : 0 < fee b := lt_of_lt_of_le zero_lt_one (fee_ge _)

theorem fee_lower (le : j ≤ b) : 2*(j.factorial:ℝ) ≤ fee b :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le le)) (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

theorem many_initial (j : ℕ) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^j ≤ 2*(j.factorial:ℝ)*(n.choose j:ℝ) := by
  have p : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have l : (1:ℝ)/(2*(j.factorial:ℝ)) < 1/(j.factorial:ℝ) := by
    apply one_div_lt_one_div_of_lt p
    linarith
  filter_upwards [(choose_ratio j).eventually (lt_mem_nhds l),eventually_gt_atTop 0] with n q np
  change 1/(2*(j.factorial:ℝ)) < (n.choose j:ℝ)/(n:ℝ)^j at q
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (2*_)] at q
  exact q.le

structure Setup (G : Family n t) (k b : ℕ) (a δ : ℝ) : Prop where
  ht : t ≤ k
  kb : k ≤ b
  rb : 2*t ≤ b
  hn : b ≤ n
  np : 0 < n
  ap : 0 < a
  dl : δ ≤ 1/2
  cnt : Counts G b a δ
  initial : (n:ℝ)^(2*t) ≤ 2*((2*t).factorial:ℝ)*(n.choose (2*t):ℝ)

variable (h : Setup G k b a δ)
include h

theorem Setup.lower (l : Y.card ≤ j) (s : j ≤ b) :
    scale n j t Y.card a ≤ 2*(b.factorial:ℝ)*(completions G j Y).card := by
  have q := (Counts.cliques h.cnt l s (s.trans h.hn)).1
  have f := Nat.factorial_le ((Nat.sub_le j Y.card).trans s)
  have i := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr f)
    (Nat.cast_nonneg (α := ℝ) (completions G j Y).card)
  have z := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-δ by linarith [h.dl])
    (scale_pos h.ap h.np j t Y.card).le
  linarith only [z,q,i]

theorem Setup.nonempty (l : Y.card ≤ j) (s : j ≤ b) :
    (completions G j Y).Nonempty := by
  have q := (scale_pos h.ap h.np _ _ _).trans_le (h.lower l s)
  by_contra emp
  rw [not_nonempty_iff_eq_empty.mp emp,card_empty,Nat.cast_zero,mul_zero] at q
  exact lt_irrefl _ q

theorem Setup.roots : (univ : Family n (2*t)).Nonempty := by
  rw [← card_pos,card_univ,face_count,N]
  exact Nat.choose_pos (h.rb.trans h.hn)

theorem Setup.rows (y : Face n t) : (completions G k y.val).Nonempty :=
  h.nonempty (y.property.trans_le h.ht) h.kb

theorem Setup.final (Y : Site n) : (finalOptions G k b Y).Nonempty := by
  unfold finalOptions
  split
  · exact h.nonempty (by omega) ‹_›
  exact singleton_nonempty _

end
end Designs.Testing
