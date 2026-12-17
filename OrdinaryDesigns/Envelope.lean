module

public import OrdinaryDesigns.CostBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Draw
open Finset Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t h m C l D : ℕ}

def decay (a : ℝ) (p : ℕ) (c L : ℝ) := (a*L)^p * exp (-(c*L))

/-- A host-independent majorant. Every summand vanishes at infinity. -/
def envelope (k t h C A n : ℕ) :=
  let L := logRows t n
  let M := pathFactor k t C
  let U := ((n-t:ℕ):ℝ)
  (exp (-(gap k t * L)) + (exp (4*Designs.d k t*(L/U)) - 1) +
    exp (tilt k t*h) * exp (-L)) +
  (collisionFactor k t C * (L^C/U) + (decay M (2*C) 1 L +
    (decay M 2 (gap k t) L + decay ((2:ℝ)*A*M) C 1 L)))

theorem absorb {N B M c L p : ℝ} {q : ℕ} (e : N = exp L)
    (nonneg : 0 ≤ p) (price : p ≤ M*L) (ex : B ≤ exp (-(1+c)*L)) :
    N * (p^q * B) ≤ decay M q c L := by
  rw [e]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ex
    (pow_nonneg nonneg _)) (exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ nonneg price q) (exp_pos _).le) (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add,show L + -(1+c)*L = -(c*L) by ring]
  exact le_rfl

theorem ClockBounds.envelope_le (H : ClockBounds n k t h m C l D) (J K : ℕ) :
    totalCost n k t h m C l D J K (tilt k t) ≤ envelope k t h C (scale k t J K h) n := by
  have eq : (N n t : ℝ) = exp (logRows t n) := (Real.exp_log H.rows).symm
  have two : 2 ≤ 2*C := by have := H.Cpos; omega
  have one : markCost n t h m C C l (tilt k t) ≤ exp (-(1+1)*logRows t n) := by
    convert H.marks_small using 2
    ring
  let A := scale k t J K h
  unfold totalCost envelope
  dsimp only
  refine add_le_add (add_le_add (add_le_add H.inverse_mean
    (sub_le_sub (Real.exp_le_exp.mpr H.shared_small) le_rfl)) ?_)
    (add_le_add H.common_le (add_le_add ?_ (add_le_add ?_ ?_)))
  · refine (mul_le_mul_of_nonneg_left H.finish_small H.rows.le).trans_eq ?_
    rw [eq,← exp_add,← exp_add]
    congr 1; ring
  · unfold crowdCost
    rw [← pow_mul]
    exact absorb eq (price_nonneg _ _ _ _ _) (H.price_le le_rfl) one
  · exact absorb eq (price_nonneg _ _ _ _ _) (H.price_le two) H.pairs_small
  · unfold thinCost
    apply (mul_le_mul_of_nonneg_right H.lower_face
      (mul_nonneg (pow_nonneg (mul_nonneg (by positivity) (price_nonneg _ _ _ _ _)) _)
      (exp_pos _).le)).trans
    apply absorb eq (mul_nonneg (by positivity) (price_nonneg _ _ _ _ _)) _ one
    rw [mul_assoc ((2:ℝ)*A) (pathFactor k t C)]
    exact mul_le_mul_of_nonneg_left (H.price_le le_rfl) (show 0 ≤ (2:ℝ)*A by positivity)

theorem decay_limit (a : ℝ) (p : ℕ) {c : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    Tendsto (fun n => decay a p c (logRows t n)) atTop (𝓝 0) := by
  have g := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
    ((logRows_grow ht).const_mul_atTop hc)).const_mul ((a/c)^p)
  rw [mul_zero] at g
  apply g.congr'
  filter_upwards with n
  simp only [Function.comp_apply,decay,← mul_assoc,← mul_pow]
  rw [div_mul_cancel₀ _ hc.ne']

theorem envelope_limit (hk : t ≤ k) (ht : 1 ≤ t) (h C A : ℕ) :
    Tendsto (envelope k t h C A) atTop (𝓝 0) := by
  have top := logRows_grow ht
  have r (p : ℕ) : Tendsto (fun n => logRows t n ^ p / ((n-t:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa [B, Designs.d] using logRows_over_B (k := t+1) (Nat.lt_succ_self _) ht p
  have base := Real.tendsto_exp_neg_atTop_nhds_zero.comp top
  have left := Real.tendsto_exp_neg_atTop_nhds_zero.comp (top.const_mul_atTop (gap_pos hk))
  have mid := (((r 1).const_mul (4*(Designs.d k t:ℝ))).rexp).sub_const 1
  let M := pathFactor k t C
  have all := ((left.add mid).add (base.const_mul (exp (tilt k t*h)))).add
    (((r C).const_mul (collisionFactor k t C)).add
      ((decay_limit M (2*C) zero_lt_one ht).add
        ((decay_limit M 2 (gap_pos hk) ht).add (decay_limit ((2:ℝ)*A*M) C zero_lt_one ht))))
  unfold envelope
  simpa only [M,Function.comp_apply,mul_zero,exp_zero,sub_self,pow_one,zero_add] using all

end
end Designs.Draw
