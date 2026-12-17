module

public import OrdinaryDesigns.Scales
public import OrdinaryDesigns.Incidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs
open Filter Topology Real Finset
noncomputable section
variable {k t : ℕ}

def windowP (k t l : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  mu l x (logRows t n) / B n k t

theorem windowP_bounds (hk : t < k) (ht : 1 ≤ t) (l : ℕ) (x : ℝ) :
    Tendsto (windowP k t l x) atTop (𝓝 0) ∧
    Tendsto (fun n => (B n k t : ℝ) * windowP k t l x n ^ 2) atTop (𝓝 0) := by
  have ratio := (mu_ratio l x).comp (logRows_grow ht)
  have hl := (logRows_grow ht).eventually (eventually_gt_atTop 0)
  have hb := (block_grow hk).eventually (eventually_gt_atTop 0)
  constructor
  · have lim := ratio.mul (logRows_over_B hk ht 1)
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [hl] with n hL
    simp only [Function.comp_apply, pow_one, windowP]
    field_simp
  · have lim := (ratio.pow 2).mul (logRows_over_B hk ht 2)
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [hl,hb] with n hL hB
    have hB' : (0 : ℝ) < B n k t := Nat.cast_pos.mpr hB
    simp only [Function.comp_apply, windowP]
    field_simp

/-- A factorization with a separate scale for each fixed j ≤ l. -/
private theorem scaled_bin {M l j : ℕ} {x y p : ℝ} (hy : 0 < y) (hl : 0 < log y)
    (hm : 0 < M) (hp : p < 1) (hj : j ≤ l) (hM : j ≤ M)
    (eq : p = mu l x (log y) / M) :
    (exp (-x) * l.factorial) * (exp ((M : ℝ) * p) * (1-p) ^ M) *
      ((M.choose j : ℝ) / (M : ℝ)^j) * (mu l x (log y) / log y)^j *
      ((log y ^ (l-j))⁻¹) * (((1-p)^j)⁻¹) = y * bin p M j := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have hfact : (0 : ℝ) < l.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hq := sub_pos.mpr hp
  have e : exp ((M : ℝ) * p) = y * log y ^ l / l.factorial * exp x := by
    rw [eq, mul_div_cancel₀ _ hM'.ne', mu, Real.exp_add, Real.exp_sub, Real.exp_add,
      Real.exp_log hy, Real.exp_nat_mul, Real.exp_log hl, Real.exp_log hfact]
  have ep : mu l x (log y) = p * M := (eq_div_iff hM'.ne').mp eq |>.symm
  unfold bin atom
  rw [e, ep, Real.exp_neg, pow_sub₀ _ hl.ne' hj, pow_sub₀ _ hq.ne' hM, div_pow, mul_pow]
  field_simp

theorem term_limit (hk : t < k) (ht : 1 ≤ t) (l j : ℕ) (hj : j ≤ l) (x : ℝ) :
    Tendsto (fun n => (N n t : ℝ) * bin (windowP k t l x n) (B n k t) j)
      atTop (𝓝 (if j = l then exp (-x) else 0)) := by
  let p := windowP k t l x
  obtain ⟨small,sq⟩ := windowP_bounds hk ht l x
  have correction := exp_correction (M := fun n => B n k t) small sq
  have ratio := (mu_ratio l x).comp (logRows_grow ht)
  have cr := (choose_ratio j).comp (block_grow hk)
  have lp : Tendsto (fun n => (logRows t n ^ (l-j))⁻¹) atTop (𝓝 (if j = l then 1 else 0)) := by
    by_cases h : j = l
    · simp [h]
    rw [ite_eq_right h]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (show l-j ≠ 0 by omega)).comp
      (logRows_grow ht))
  have hlast : Tendsto (fun n => ((1-p n)^j)⁻¹) atTop (𝓝 1) := by
    simpa [p] using ((tendsto_const_nhds (x := (1:ℝ))).sub small).pow j |>.inv₀ (by simp)
  have lim := (((((correction.const_mul (exp (-x) * (l.factorial : ℝ))).mul cr).mul
    (ratio.pow j)).mul lp).mul hlast)
  have target : exp (-x) * (l.factorial : ℝ) * 1 * (1 / j.factorial) * (1:ℝ)^j *
      (if j = l then 1 else 0) * 1 = if j = l then exp (-x) else 0 := by
    by_cases e : j = l
    · subst j
      have hn : (0:ℝ) < l.factorial := Nat.cast_pos.mpr (Nat.factorial_pos l)
      simp only [ite_true, mul_one, one_pow]
      field_simp
    · simp [e]
  rw [target] at lim
  apply lim.congr'
  filter_upwards [(rows_grow ht).eventually (eventually_gt_atTop 0),
    (logRows_grow ht).eventually (eventually_gt_atTop 0),
    (block_grow hk).eventually (eventually_gt_atTop j),
    small.eventually (gt_mem_nhds zero_lt_one)] with n hN hL hB hp
  exact scaled_bin (Nat.cast_pos.mpr hN) hL (Nat.zero_lt_of_lt hB) hp hj hB.le rfl

theorem mean_limit (hk : t < k) (ht : 1 ≤ t) (l : ℕ) (x : ℝ) :
    Tendsto (fun n => psi t (l+1) (∅ : Family n k) (windowP k t l x n))
      atTop (𝓝 (exp (-x))) := by
  have lim := tendsto_finsetSum (f := fun j n => (N n t : ℝ) *
      bin (windowP k t l x n) (B n k t) j) (a := fun j => if j = l then exp (-x) else 0)
    (range (l+1)) (fun j hj => term_limit hk ht l j (Nat.le_of_lt_succ (mem_range.mp hj)) x)
  rw [sum_ite_eq' _ l (fun _ => exp (-x)), ite_eq_left (mem_range.mpr (Nat.lt_succ_self _))] at lim
  apply lim.congr'
  filter_upwards with n
  simp only [psi, degree, filter_empty, card_empty, Nat.sub_zero, sum_const,
    card_univ, face_count, nsmul_eq_mul, lowerTail, mul_sum]

/-- Complete-host critical mean, simultaneously for all indices through h. -/
theorem critical_mean : CriticalMean := by
  intro k t h hk ht _ x ε hε
  have all : ∀ᶠ n : ℕ in atTop, ∀ l ∈ range h,
      |psi t (l+1) (∅ : Family n k) (windowP k t l x n) - exp (-x)| < ε := by
    apply (eventually_all_finset _).mpr
    intro l _
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (mean_limit hk ht l x) ε hε
  apply eventually_atTop.mp
  filter_upwards [all, (block_grow hk).eventually (eventually_gt_atTop 0)] with n good hB
  intro v hv vh p _ _ win
  have eq : p = windowP k t (v-1) x n := by
    apply (eq_div_iff (Nat.cast_pos.mpr hB : (0 : ℝ) < B n k t).ne').mpr
    exact win
  rw [eq]
  have this := good (v-1) (mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel hv] at this

theorem window_of_no_deficiency (ordinary : Ordinary) (rows : NoDeficiency) : Window :=
  window_of_estimates ordinary rows critical_mean

end
end Designs
