module

public import OrdinaryDesigns.Avoidance
public import OrdinaryDesigns.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs
open Finset Real Filter Topology
noncomputable section

variable {n k t h v : ℕ} {p M : ℝ}

theorem overlap_bound (A : Family n k) {e f : Face n t} (hne : e ≠ f)
    (hk : t < k) (hn : k ≤ n) :
    (n-t) * overlap A e f ≤ B n k t * d k t := by
  have ns : ¬ f.val ⊆ e.val := fun h => hne (Subtype.ext (eq_of_subset_of_card_le
    h (by rw [e.property, f.property])).symm)
  obtain ⟨x,hx,hxe⟩ := not_subset.mp ns
  let U : Face n (t+1) := ⟨insert x e.val, by rw [card_insert_of_notMem hxe, e.property]⟩
  have sub : overlap A e f ≤ degree (univ : Family n k) U.val := by
    apply card_le_card
    intro T hT
    obtain ⟨_, he, hf⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨mem_univ _, insert_subset (hf hx) he⟩
  rw [full_degree U hk] at sub
  apply (Nat.mul_le_mul_left _ sub).trans
  have eq := Nat.add_one_mul_choose_eq (n-(t+1)) (k-(t+1))
  rw [show n-(t+1)+1 = n-t by omega, show k-(t+1)+1 = k-t by omega] at eq
  exact eq.le

def rowError (n k t : ℕ) := (8 * (d k t : ℝ)) * (logRows t n / ((n-t : ℕ) : ℝ))

theorem rowError_limit (k : ℕ) (ht : 1 ≤ t) :
    Tendsto (fun n => rowError n k t) atTop (𝓝 0) := by
  have h := (logRows_over_B (k := t+1) (Nat.lt_succ_self _) ht 1).const_mul
    (8 * (d k t : ℝ))
  simpa [rowError, B, d] using h

theorem overlap_small (A : Family n k) {e f : Face n t} (hne : e ≠ f)
    (hk : t < k) (hn : k ≤ n) (hp : 0 ≤ p) (cut : p * B n k t ≤ 8 * logRows t n) :
    (overlap A e f : ℝ) * p ≤ rowError n k t := by
  have hn' : (0 : ℝ) < (n-t : ℕ) := Nat.cast_pos.mpr (by omega)
  have bound : ((n-t : ℕ) : ℝ) * overlap A e f ≤ (B n k t : ℝ) * d k t := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (overlap_bound A hne hk hn)
  unfold rowError
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hn').mpr
  calc
    _ = p * (((n-t : ℕ) : ℝ) * overlap A e f) := by ring
    _ ≤ p * ((B n k t : ℝ) * d k t) := mul_le_mul_of_nonneg_left bound hp
    _ = p * B n k t * d k t := by ring
    _ ≤ (8 * logRows t n) * d k t := mul_le_mul_of_nonneg_right cut (Nat.cast_nonneg _)
    _ = _ := by ring

theorem risk_small {F : Family n k} (hf : (delta t F : ℝ) ≤ 1/4 * B n k t)
    (e : Face n t) (hk : t < k) (vh : v ≤ h) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    rowRisk (allowed F) p v e ≤ (2:ℝ)^h * exp (-(p * B n k t / 4)) := by
  have lim : (degree F e.val : ℝ) ≤ 1/4 * B n k t :=
    (Nat.cast_le.mpr (degree_le_delta F e)).trans hf
  have hb : (0:ℝ) ≤ B n k t := Nat.cast_nonneg _
  have le : degree F e.val ≤ B n k t := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  rw [risk_eq, allowed_degree F e hk.le]
  apply (lowerTail_le hp hp' vh _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, Nat.cast_sub le]
  linarith only [mul_le_mul_of_nonneg_left lim hp, mul_nonneg hp hb]

theorem upper_mean {F : Family n k} (hf : (delta t F : ℝ) ≤ 1/4 * B n k t)
    (hk : t < k) (vh : v ≤ h) (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 0 < N n t)
    (big : 8 * logRows t n ≤ p * B n k t) :
    meanBad (allowed F) p v (univ : Family n t) ≤ (2:ℝ)^h / N n t := by
  have pos : (0:ℝ) < N n t := Nat.cast_pos.mpr hn
  have eq : exp (-(2 * logRows t n)) = ((N n t : ℝ)^2)⁻¹ := by
    rw [Real.exp_neg, show (2:ℝ) * logRows t n = ((2:ℕ):ℝ) * log (N n t) by
      rw [Nat.cast_ofNat]; rfl, Real.exp_nat_mul, Real.exp_log pos]
  unfold meanBad
  apply (sum_le_sum (s := (univ : Family n t)) fun e _ =>
    risk_small hf e hk vh hp hp').trans
  rw [sum_const, card_univ, face_count, nsmul_eq_mul]
  have a : exp (-(p * B n k t / 4)) ≤ ((N n t : ℝ)^2)⁻¹ := by
    rw [← eq, Real.exp_le_exp]
    linarith only [big]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a
    (show (0:ℝ) ≤ 2^h by positivity)) pos.le).trans
  exact le_of_eq (by field_simp)

private theorem empty_lower (hp : 0 ≤ p) (hp' : p ≤ 1/2) (b : ℕ) :
    exp (-(2 * (p * b))) ≤ (1-p)^b := by
  have hq : 0 < 1-p := by linarith
  have inv : (1-p)⁻¹ ≤ 1 + 2*p := by
    rw [inv_le_iff_one_le_mul₀ hq]
    linarith only [mul_le_mul_of_nonneg_left hp' hp]
  have lg := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at lg
  have h : -(2*p) ≤ log (1-p) := by linarith
  calc
    _ = exp ((b : ℝ) * (-(2*p))) := by congr 1; ring
    _ ≤ exp ((b : ℝ) * log (1-p)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hq]

theorem lower_mean (F : Family n k) (hk : t < k) (hv : 1 ≤ v) (hp : 0 ≤ p)
    (hp' : p ≤ 1/2) (small : p * B n k t ≤ M) :
    (N n t : ℝ) * exp (-(2*M)) ≤ meanBad (allowed F) p v (univ : Family n t) := by
  have b (e : Face n t) : exp (-(2*M)) ≤ rowRisk (allowed F) p v e := by
    rw [risk_eq, allowed_degree F e hk.le]
    calc
      _ ≤ exp (-(2 * (p * B n k t))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (1-p) ^ B n k t := empty_lower hp hp' _
      _ ≤ (1-p) ^ (B n k t - degree F e.val) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)
      _ ≤ _ := lowerTail_ge hp (by linarith) hv _
  have h := sum_le_sum (s := (univ : Family n t)) fun e _ => b e
  rwa [sum_const, card_univ, face_count, nsmul_eq_mul] at h

end
end Designs
