module

public import OrdinaryDesigns.TileNeighbourhood
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

open Signed
variable {m h : ℕ} {H Y : Finset (Fin n)} {T : Family n t}

open Filter Topology

def rate (t M : ℕ) (u : ℝ) (h : ℕ) := ((h:ℝ)^t*M) * exp (-(u*h))
def tolerance (t M : ℕ) (u : ℝ) (h : ℕ) := 4*exp 1*h*rate t M u h

theorem rate_pos (t M : ℕ) (u : ℝ) (h : ℕ) : 0 ≤ rate t M u h := by
  unfold rate; positivity

theorem tol_pos (t M : ℕ) (u : ℝ) (h : ℕ) : 0 ≤ tolerance t M u h :=
  mul_nonneg (by positivity) (rate_pos _ _ _ _)

theorem poly_exp (j : ℕ) {u : ℝ} (up : 0 < u) :
    Tendsto (fun h : ℕ => (h:ℝ)^j * exp (-(u*h))) atTop (𝓝 0) := by
  have s := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop up)).const_mul ((u⁻¹)^j)
  rw [mul_zero] at s
  apply s.congr'
  filter_upwards with h
  simp only [Function.comp_apply,← mul_assoc,← mul_pow,inv_mul_cancel₀ up.ne',one_mul]

theorem rate_zero (t M : ℕ) {u : ℝ} (up : 0 < u) :
    Tendsto (rate t M u) atTop (𝓝 0) := by
  have s := (poly_exp t up).const_mul (M : ℝ)
  rw [mul_zero] at s
  exact s.congr' (Eventually.of_forall fun _ => by unfold rate; ring)

theorem tol_zero (j t M : ℕ) {u : ℝ} (up : 0 < u) :
    Tendsto (fun h : ℕ => (h:ℝ)^j*tolerance t M u h) atTop (𝓝 0) := by
  have s := (poly_exp (j+1+t) up).const_mul (4*exp 1*M)
  rw [mul_zero] at s
  exact s.congr' (Eventually.of_forall fun _ => by unfold tolerance rate; rw [pow_add,pow_succ]; ring)

theorem hood_zero (j k t M : ℕ) {u : ℝ} (up : 0 < u) :
    Tendsto (fun h : ℕ => ((2+h^t+2^k : ℕ) : ℝ) * (h:ℝ)^j *
      tolerance t M u h) atTop (𝓝 0) := by
  have s := ((tol_zero j t M up).const_mul (2+(2:ℝ)^k)).add (tol_zero (t+j) t M up)
  rw [mul_zero,add_zero] at s
  apply s.congr'
  filter_upwards with h
  push_cast
  rw [pow_add]
  ring

theorem tile_rate (M : ℕ) [NeZero M] (ht : t < k)
    (large : k ≤ H.card) {u : ℝ} (up : 0 < u) (budget : 2*k*t*u ≤ l)
    (small : rate t M u H.card ≤ 1) :
    ∑ f ∈ localWords M k (tile t H), activity l f ≤ 4*H.card*rate t M u H.card := by
  let m := H.card/k
  have kp : 0 < k := by omega
  have mp : 1 ≤ m := (Nat.le_div_iff_mul_le kp).mpr (by simpa using large)
  have size : m*(k-t) ≤ H.card :=
    (Nat.mul_le_mul_left _ (Nat.sub_le k t)).trans (Nat.div_mul_le_self _ _)
  have bound : H.card ≤ 2*k*m := by
    have a : H.card < (m+1)*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self m)
    exact a.le.trans ((Nat.mul_le_mul_right k (by omega : m+1 ≤ 2*m)).trans_eq (by ring))
  have cost : u*H.card*t ≤ l*m := by
    calc
      _ ≤ u*(2*k*(m:ℝ))*t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast bound) up.le) (Nat.cast_nonneg _)
      _ = 2*k*t*u*m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _)
  apply (tile_bound M ht.le mp size (by positivity) cost).trans
  have p := rate_pos t M u H.card
  have expbd := abs_exp_sub_one_le (show |rate t M u H.card| ≤ 1 by rwa [abs_of_nonneg p])
  rw [abs_of_nonneg p] at expbd
  have y : (((H.card.choose t * M : ℕ) : ℝ) * exp (-(u*H.card))) ≤ rate t M u H.card := by
    unfold rate
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast Nat.mul_le_mul_right M (Nat.choose_le_pow H.card t)) (exp_pos _).le
  have z := (sub_le_sub_right (exp_le_exp.mpr y) 1).trans ((le_abs_self _).trans expbd)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg m)) ?_
  have a : (m:ℝ) ≤ H.card := Nat.cast_le.mpr (Nat.div_le_self _ _)
  exact (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 2*(2*rate t M u H.card))).trans_eq
    (by ring)

end
end Designs.Fourier
