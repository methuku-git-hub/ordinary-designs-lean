module

public import OrdinaryDesigns.ReachTail
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

theorem absorb_polynomial (m : ℕ) (C : ℝ) (up : 0 < u) :
    ∀ᶠ D : ℝ in atTop, C*D^m*exp (-(u*D)) ≤ 1 := by
  have s := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_id.const_mul_atTop up)).const_mul (C*(u⁻¹)^m)
  rw [mul_zero] at s
  filter_upwards [s.eventually (ge_mem_nhds zero_lt_one)] with D le
  apply le_trans _ le
  simp only [Function.comp_apply,id_eq]
  rw [mul_pow,inv_pow]
  exact le_of_eq (by field_simp)

theorem price_limit (k t h m : ℕ) (up : 0 < u) (mp : 1 ≤ m) :
    ∀ᶠ D : ℝ in atTop, price k t h m u D ≤ exp (-(u*D*m/2)) := by
  let C := ((m:ℝ)+1)*2^((1+h^t)*(m*b k t))*2
  have pos : 0 < u*m/2 := by positivity
  filter_upwards [absorb_polynomial m C pos] with D z
  have eq : price k t h m u D =
      (C*D^m*exp (-(u*m/2*D))) * exp (-(u*D*m/2)) := by
    unfold price C
    rw [mul_assoc _ (exp _) (exp _),← exp_add,
      show -(u*m/2*D)+ -(u*D*m/2) = -(u*D*m) by ring]
    ring
  rw [eq]
  exact mul_le_of_le_one_left (exp_pos _).le z

theorem price_small (k t h q : ℕ) (up : 0 < u) (rp : 0 < ρ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, ρ*log n ≤ D →
      (n:ℝ)^t*price k t h m u D ≤ ((n:ℝ)^q)⁻¹ := by
  obtain ⟨m,z⟩ := exists_nat_gt (2*((t:ℝ)+q)/(u*ρ))
  have mp : 1 ≤ m := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) z)
  have s := (div_lt_iff₀ (by positivity)).mp z
  obtain ⟨L,b⟩ := eventually_atTop.mp (price_limit k t h m up mp)
  have grow : Tendsto (fun n : ℕ => ρ*log n) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop rp
  refine ⟨m,mp,?_⟩
  filter_upwards [eventually_ge_atTop 1,grow.eventually (eventually_ge_atTop L)] with n pn h
  intro D d
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right (b D (h.trans d)) (by positivity : 0 ≤ (n:ℝ)^t)).trans
  apply power_decay pn t q
  have ln := log_nonneg (Nat.one_le_cast.mpr pn : (1:ℝ) ≤ n)
  linarith [mul_le_mul_of_nonneg_right s.le ln,
    mul_le_mul_of_nonneg_left d (show 0 ≤ u*m by positivity)]

def LocalBad (tiles : Finset (Family n t)) (K : Family n k) (p d : ℝ)
    (m : ℕ) (Q : Family n k) :=
  ∀ e : Face n t, (reach tiles (Draw.star Q e) ∩ bad t K p d Q).card < 2*m

theorem local_bad (k t h q : ℕ) (rp : 0 < ρ) (cp : 0 < c) (ap : 0 < a)
    (scale : a*b k t ≤ 1) (cheap : 2*(a*b k t)^2 ≤ a*c) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (tiles : Finset (Family n t)) (K : Family n k) (p D : ℝ),
      SeparateTiles tiles → Shape h tiles → 0 ≤ p → p ≤ 1 →
      (delta t K:ℝ)*p ≤ D → ρ*log n ≤ D → 1 ≤ D → (b k t:ℝ) ≤ c*D →
      pr K p (fun Q => ¬LocalBad tiles K p (2*(c*D)) m Q) ≤ ((n:ℝ)^q)⁻¹ := by
  obtain ⟨m,mp,ev⟩ := price_small k t h q (by positivity : 0 < a*c/2) rp
  refine ⟨m,mp,?_⟩
  filter_upwards [ev] with n best
  intro tiles K p D sep sh hp hp' budget high dp large
  apply le_trans _ (best D high)
  apply root_bound hp hp'
    (fun e Q => 2*m ≤ (reach tiles (Draw.star Q e) ∩ bad t K p (2*(c*D)) Q).card)
    _ (reach_tail sep sh hp hp' budget large ap.le scale cheap dp m)
  · unfold price
    have : 0 < D := by linarith
    positivity
  intro Q _ no
  unfold LocalBad at no
  simpa using no

end
end Designs.Trimming
