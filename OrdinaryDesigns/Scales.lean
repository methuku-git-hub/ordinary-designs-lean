module

public import OrdinaryDesigns.Window
public import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs
open Filter Topology Real Asymptotics
noncomputable section

variable {k t : ℕ}

/-- The centred value of p B, where l = v - 1 and L = log N. -/
def mu (l : ℕ) (x L : ℝ) := L + (l : ℝ) * log L - log l.factorial + x

def logRows (t n : ℕ) := log (N n t)

theorem rows_grow (ht : 1 ≤ t) : Tendsto (fun n => N n t) atTop atTop := by
  refine tendsto_atTop.2 fun b => eventually_atTop.mpr ⟨b+t, ?_⟩
  exact fun n hn => (choose_grows b t ht).trans (Nat.choose_le_choose _ hn)

theorem block_grow (hk : t < k) : Tendsto (fun n => B n k t) atTop atTop := by
  refine tendsto_atTop.2 fun b => eventually_atTop.mpr ⟨b+k, ?_⟩
  intro n hn
  unfold B d
  exact (choose_grows b (k-t) (by omega)).trans (Nat.choose_le_choose _ (by omega))

theorem logRows_grow (ht : 1 ≤ t) : Tendsto (logRows t) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (rows_grow ht))

theorem logRows_over_B (hk : t < k) (ht : 1 ≤ t) (j : ℕ) :
    Tendsto (fun n => logRows t n ^ j / (B n k t : ℝ)) atTop (𝓝 0) := by
  have upper : Tendsto (fun n : ℕ => ((t : ℝ) * log n)^j / ((n : ℝ) - k)) atTop (𝓝 0) := by
    have lim := ((tendsto_pow_log_div_mul_add_atTop 1 (-(k : ℝ)) j one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((t : ℝ)^j)
    simpa only [Function.comp_def, one_mul, ← sub_eq_add_neg, mul_pow, mul_div_assoc, mul_zero] using lim
  refine squeeze_zero' ?_ ?_ upper
  · filter_upwards [(logRows_grow ht).eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (pow_nonneg hn _) (Nat.cast_nonneg _)
  filter_upwards [eventually_gt_atTop k, (rows_grow ht).eventually (eventually_ge_atTop 1),
      (logRows_grow ht).eventually (eventually_ge_atTop 0)] with n hn hN hl
  have np : 0 < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hn)
  have b : (n : ℝ) - k ≤ B n k t := by
    rw [← Nat.cast_sub hn.le, Nat.cast_le]
    unfold B d
    exact (choose_grows (n-k) (k-t) (by omega)).trans (Nat.choose_le_choose _ (by omega))
  have logle : logRows t n ≤ (t : ℝ) * log n := by
    rw [← log_pow]
    apply Real.log_le_log (Nat.cast_pos.mpr hN)
    rw [← Nat.cast_pow, Nat.cast_le]
    exact Nat.choose_le_pow n t
  exact (div_le_div_of_nonneg_left (pow_nonneg hl j) np b).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl logle _) np.le)

theorem mu_ratio (l : ℕ) (x : ℝ) :
    Tendsto (fun y => mu l x y / y) atTop (𝓝 1) := by
  have loglim : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (loglim.const_mul (l : ℝ))).sub
    ((tendsto_const_nhds (x := log l.factorial)).div_atTop tendsto_id)
  have hh := h.add ((tendsto_const_nhds (x := x)).div_atTop tendsto_id)
  simp only [mul_zero, add_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [mu, add_div, sub_div, div_self hy.ne', mul_div_assoc, id]

theorem choose_ratio (j : ℕ) :
    Tendsto (fun r : ℕ => (r.choose j : ℝ) / (r : ℝ)^j) atTop (𝓝 (1 / (j.factorial : ℝ))) := by
  have nz : ∀ᶠ r : ℕ in atTop, (r : ℝ)^j / (j.factorial : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    positivity
  have eq := (isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose j)
  apply (eq.div_const (j.factorial : ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Pi.div_apply]
  have pos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp

/-- A direct quantitative logarithm estimate suffices to remove the binomial correction. -/
theorem exp_correction {p : ℕ → ℝ} {M : ℕ → ℕ} (small : Tendsto p atTop (𝓝 0))
    (sq : Tendsto (fun n => (M n : ℝ) * p n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => exp ((M n : ℝ) * p n) * (1-p n) ^ M n) atTop (𝓝 1) := by
  have pa : Tendsto (fun n => |p n|) atTop (𝓝 0) := by simpa using small.abs
  have lt := pa.eventually (gt_mem_nhds zero_lt_one)
  have bd : Tendsto (fun n => ((M n : ℝ) * p n ^ 2) / (1-|p n|)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using sq.div (tendsto_const_nhds.sub pa) (by simp : (1 : ℝ) - 0 ≠ 0)
  have err : Tendsto (fun n => (M n : ℝ) * (p n + log (1 - p n))) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ bd
    filter_upwards [lt] with n hn
    have b := Real.abs_log_sub_add_sum_range_le (x := p n) hn 1
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, Nat.reduceAdd, sq_abs] at b
    simp only [abs_mul, Nat.abs_cast, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
  have lim := Real.continuous_exp.continuousAt.tendsto.comp err
  rw [Real.exp_zero] at lim
  apply lim.congr'
  filter_upwards [lt] with n hn
  have pos := sub_pos.mpr ((le_abs_self (p n)).trans_lt hn)
  simp only [Function.comp_apply, mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log pos]

end
end Designs
