module

public import OrdinaryDesigns.Critical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs
open Filter Topology Real Finset
open scoped Classical
noncomputable section

variable {k t h v : ℕ}


def scale (k t n : ℕ) : ℝ := logRows t n / (B n k t : ℝ)
def elementaryScale (k t n : ℕ) : ℝ :=
  (t : ℝ) * ((d k t).factorial : ℝ) * log n / (n : ℝ)^(d k t)

theorem log_count_ratio (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ => logRows t n / log n) atTop (𝓝 (t : ℝ)) := by
  have p : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ratio := (choose_ratio t).log (one_div_pos.mpr p).ne'
  have l := ratio.div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have a := l.add_const (t : ℝ)
  rw [zero_add] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 1,(rows_grow ht).eventually (eventually_gt_atTop 0)]
    with n hn hN
  have x : (1 : ℝ) < n := by exact_mod_cast hn
  have y : (0 : ℝ) < n.choose t := Nat.cast_pos.mpr hN
  have z := Real.log_pos x
  simp only [Function.comp_apply,logRows,N,log_div y.ne' (by positivity : (n : ℝ)^t ≠ 0),log_pow]
  field_simp
  ring

theorem block_count_ratio (k t : ℕ) :
    Tendsto (fun n : ℕ => (B n k t : ℝ) / (n : ℝ)^(d k t)) atTop
      (𝓝 (1/((d k t).factorial : ℝ))) := by
  have go : Tendsto (fun n : ℕ => n-t) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.mpr ⟨b+t,fun _ _ => by omega⟩
  have shift : Tendsto (fun n : ℕ => ((n-t : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have sub := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (t:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at sub
    apply sub.congr'
    filter_upwards [eventually_gt_atTop t] with n hn
    rw [Nat.cast_sub hn.le,sub_div,div_self ((Nat.cast_pos.mpr (by omega : 0 < n) : (0:ℝ) < n).ne' : (n : ℝ) ≠ 0)]
  have h := ((choose_ratio (d k t)).comp go).mul (shift.pow (d k t))
  rw [one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop t] with n hn
  have a : (0 : ℝ) < ((n-t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Function.comp_apply, B, div_pow]
  field_simp

theorem scale_ratio (hk : t < k) (ht : 1 ≤ t) :
    Tendsto (fun n => scale k t n / elementaryScale k t n) atTop (𝓝 1) := by
  have f : (0 : ℝ) < (d k t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have u : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have a := ((log_count_ratio ht).div (block_count_ratio k t)
    (one_div_pos.mpr f).ne').div_const ((t : ℝ)*(d k t).factorial)
  rw [one_div,div_inv_eq_mul,div_self (mul_pos u f).ne'] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 1,(block_grow hk).eventually (eventually_gt_atTop 0)]
    with n hn hb
  have x : (1 : ℝ) < n := by exact_mod_cast hn
  have z := Real.log_pos x
  have b : (0 : ℝ) < B n k t := Nat.cast_pos.mpr hb
  simp only [Pi.div_apply,scale,elementaryScale]
  field_simp

end
end Designs
