module

public import OrdinaryDesigns.RowEstimates
public import OrdinaryDesigns.Critical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace Designs
open Filter Topology Real Finset

variable {n k t v h : ℕ} {p M ε : ℝ}

/-- The lower bound needs no overlap estimate. Either the individual
deficiency probabilities are small or the mean is already large. -/
private theorem avoidance_lower {F : Family n k} (hk : t < k) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hv : 1 ≤ v) (vh : v ≤ h) (hf : (delta t F : ℝ) ≤ 1/4 * B n k t)
    (hε : 0 < ε) (tiny : exp (-M) < ε)
    (rare : (2:ℝ)^h * exp (-(M/4)) < ε)
    (large : M ≤ (N n t : ℝ) * exp (-(2*M)))
    (half : M / (B n k t : ℝ) ≤ 1/2) (hb : 0 < B n k t) :
    exp (-meanBad (allowed F) p v (univ : Family n t)) -
      chance (allowed F) p v (univ : Family n t) ≤ ε := by
  by_cases small : p * B n k t ≤ M
  · have ht : p ≤ 1/2 := ((le_div_iff₀ (Nat.cast_pos.mpr hb : (0:ℝ) < B n k t)).mpr
      small).trans half
    apply (sub_le_self _ (pr_nonneg hp hp' _ _)).trans
    exact (Real.exp_le_exp.mpr (neg_le_neg (large.trans
      (lower_mean F hk hv hp ht small)))).trans tiny.le
  rw [sub_le_comm]
  apply lower_avoidance hp hp' hε.le
  intro e _
  apply (risk_small hf e hk vh hp hp').trans
  apply le_trans _ rare.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- The upper bound uses private rows up to pB = 8 log N and a one-row tail
bound above that cut. -/
private theorem avoidance_upper {F : Family n k} (hk : t < k) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (vh : v ≤ h) (hf : (delta t F : ℝ) ≤ 1/4 * B n k t)
    (hm : 0 ≤ M) (hn : k ≤ n) (hN : 0 < N n t)
    (tiny : exp (-M) < ε) (big : (2:ℝ)^h / N n t ≤ ε)
    (pos : 0 ≤ rowError n k t) (half : rowError n k t ≤ 1/2)
    (weak : 2 * rowError n k t * M ≤ ε) :
    chance (allowed F) p v (univ : Family n t) -
      exp (-meanBad (allowed F) p v (univ : Family n t)) ≤ ε + ε := by
  let S := meanBad (allowed F) p v (univ : Family n t)
  have he := (exp_pos _).trans tiny
  by_cases cut : p * B n k t ≤ 8 * logRows t n
  · have bound := upper_avoidance (A := allowed F) (v := v) hp hp' pos half hm
      (fun _ _ ne => overlap_small _ ne hk hn hp cut) (univ : Family n t)
    change chance _ _ _ _ ≤ exp (-min S M) + _ at bound
    have lim : exp (-min S M) ≤ exp (-S) + ε := by
      rcases le_total S M with hs | hs
      · rw [min_eq_left hs]
        exact le_add_of_nonneg_right he.le
      rw [min_eq_right hs]
      exact tiny.le.trans (le_add_of_nonneg_left (exp_pos _).le)
    change chance _ _ _ _ - exp (-S) ≤ _
    linarith only [lim, bound, weak]
  · have bd : S ≤ ε := (upper_mean hf hk vh hp hp' hN (le_of_not_ge cut)).trans big
    have ok : chance (allowed F) p v (univ : Family n t) ≤ 1 := pr_le_one hp hp' _ _
    change chance _ _ _ _ - exp (-S) ≤ _
    linarith only [ok,bd,he,add_one_le_exp (-S)]

private theorem cutoff (h : ℕ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ exp (-M) < ε ∧ (2:ℝ)^h * exp (-(M/4)) < ε := by
  have a := Real.tendsto_exp_neg_atTop_nhds_zero
  have b : Tendsto (fun M : ℝ => (2:ℝ)^h * exp (-(M/4))) atTop (𝓝 0) := by
    have div : Tendsto (fun M : ℝ => M / 4) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    simpa [Function.comp_def] using (a.comp div).const_mul ((2:ℝ)^h)
  exact ((eventually_gt_atTop 0).and ((a.eventually (gt_mem_nhds hε)).and
    (b.eventually (gt_mem_nhds hε)))).exists

/-- Uniform no-deficiency estimate in the forbidden host. The argument
works for all indices up to h, even without the divisibility conditions. -/
theorem no_deficiency : NoDeficiency := by
  intro k t h hk ht _ ε hε
  let a := ε/3
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨M, hm, tiny, rare⟩ := cutoff h ha
  have nlim : Tendsto (fun n => (N n t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (rows_grow ht)
  have blim : Tendsto (fun n => (B n k t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (block_grow hk)
  have large := nlim.atTop_mul_const (exp_pos (-(2*M)))
  have div := (tendsto_const_nhds (x := M)).div_atTop blim
  have one := (tendsto_const_nhds (x := (2:ℝ)^h)).div_atTop nlim
  have err := rowError_limit k ht
  have weak : Tendsto (fun n => 2 * rowError n k t * M) atTop (𝓝 0) := by
    simpa using (err.const_mul 2).mul_const M
  have half : (0:ℝ) < 1/2 := by norm_num
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop k, (rows_grow ht).eventually (eventually_gt_atTop 0),
    (block_grow hk).eventually (eventually_gt_atTop 0),
    (logRows_grow ht).eventually (eventually_ge_atTop 0),
    large.eventually (eventually_ge_atTop M), div.eventually (gt_mem_nhds half),
    one.eventually (gt_mem_nhds ha), err.eventually (gt_mem_nhds half),
    weak.eventually (gt_mem_nhds ha)] with n hn hN hb hlog lr sm bg er wk
  intro F hf v hv vh _ p hp hp'
  have pos : 0 ≤ rowError n k t := by unfold rowError; positivity
  have lo := avoidance_lower hk hp hp' hv vh hf ha tiny rare lr sm.le hb
  have hi := avoidance_upper hk hp hp' vh hf hm.le hn hN tiny bg.le pos er.le wk.le
  obtain ⟨c,r⟩ := all_rows F p v hk.le
  rw [← c, ← r, abs_lt]
  constructor <;> unfold a at * <;> linarith only [hi,lo,hε]

/-- Paper I, Corollary 3, assuming only Theorem 1. -/
theorem window_of_ordinary (ordinary : Ordinary) : Window :=
  window_of_no_deficiency ordinary no_deficiency

end Designs
