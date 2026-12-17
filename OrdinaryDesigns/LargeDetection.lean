module

public import OrdinaryDesigns.TestDecay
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

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

open Filter Topology
variable {z ρ : ℝ}

theorem power_decay (hn : 1 ≤ n) (t p : ℕ) (big : ((t:ℝ)+p)*log n ≤ z) :
    exp (-z)*(n:ℝ)^t ≤ ((n:ℝ)^p)⁻¹ := by
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply (mul_le_mul_iff_left₀ (pow_pos pn p)).mp
  rw [inv_mul_cancel₀ (by positivity),mul_assoc,← pow_add,← exp_log (pow_pos pn (t+p)),
    log_pow,← exp_add,exp_le_one_iff,Nat.cast_add]
  linarith

theorem scale_budget (cp : 0 < c) (lp : 0 < l) :
    ∀ᶠ z : ℝ in atTop, l ≤ c*z/64 ∧ 2*exp (-(c*z/64))*z ≤ l/2 := by
  have u : Tendsto (fun z : ℝ => c*z/64) atTop atTop :=
    (tendsto_id.const_mul_atTop cp).atTop_div_const (by norm_num)
  have van := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp u).const_mul (128/c)
  rw [mul_zero] at van
  filter_upwards [u.eventually (eventually_ge_atTop l),
    van.eventually (ge_mem_nhds (half_pos lp))] with z h cost
  refine ⟨h,?_⟩
  simp only [Function.comp_apply,pow_one] at cost
  apply le_trans _ cost
  apply le_of_eq
  field_simp
  ring

theorem large_detection (ht : t < k) (tp : 1 ≤ t) (M : ℕ) [NeZero M] (cp : 0 < c) :
    ∀ᶠ h : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ → ∀ q : ℕ, ∃ s : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ (tiles : Finset (Family n t)) (A : Family n t) (K : Family n k) (D p : ℝ),
        SeparateTiles tiles → Shape h tiles → (∀ T ∈ tiles, T ⊆ A) →
        (∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) → (delta t K : ℝ) ≤ D →
        Detect M tiles A K (c*D) → 0 ≤ p → p ≤ 1 → ρ*log n ≤ p*D →
        pr K p (fun Q => ¬ConnectedDetection M tiles A Q s (c*(p*D)/2)) ≤
          ((n:ℝ)^q)⁻¹ := by
  obtain ⟨l,_,_,lp,_,_,_,ls,lim,_⟩ := thin_constants k t cp
  filter_upwards [eventual_light ht tp M lp (half_pos lp)] with h light
  intro ρ rp q
  obtain ⟨s,sb⟩ := exists_nat_gt (((t:ℝ)+q)*64/(c*ρ))
  have sm := (div_lt_iff₀ (mul_pos cp rp)).mp sb
  obtain ⟨L,hL⟩ := eventually_atTop.1 (scale_budget cp lp)
  have high : Tendsto (fun n : ℕ => ρ*log n) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop rp
  refine ⟨s,?_⟩
  filter_upwards [eventually_ge_atTop 1,high.eventually (eventually_ge_atTop L)] with n hn big
  intro tiles A K D p sep sh sub cover size det hp hp' mass
  obtain ⟨lb,toll⟩ := hL _ (big.trans mass)
  let z := c*(p*D)/64
  have pay : l/2+2*(exp (-z)*p)*delta t K ≤ l := by
    have b : 2*(exp (-z)*p)*delta t K ≤ 2*exp (-z)*(p*D) := by
      rw [show 2*(exp (-z)*p)*delta t K = 2*exp (-z)*p*delta t K by ring,← mul_assoc]
      exact mul_le_mul_of_nonneg_left size (by positivity)
    change 2*exp (-z)*(p*D) ≤ _ at toll
    linarith
  have e : c*(p*D)/2 = 32*z := by unfold z; ring
  rw [e]
  have low (f) (m : f ∈ reps M k tiles A) : 64*z*wt f ≤ (detects K f).card*p := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (det f m) hp)
    unfold z
    exact le_of_eq (by ring)
  apply (connected_tail sep sub cover hp hp' lp.le lb low (light tiles sh sep) pay lim s).trans
  have le : (A.card:ℝ) ≤ (n:ℝ)^t := by
    have h := card_le_univ A
    rw [face_count,N] at h
    exact_mod_cast h.trans (Nat.choose_le_pow n t)
  have b1 : (1:ℝ) ≤ b k t := by exact_mod_cast Nat.choose_pos ht.le
  have small : l/2 ≤ 1 := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (Nat.cast_nonneg _ : (0:ℝ) ≤ A.card) small).trans le) (exp_pos _).le)
  apply power_decay hn t q
  have ln := log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n)
  linarith [mul_le_mul_of_nonneg_right sm.le ln,
    mul_le_mul_of_nonneg_left mass (show 0 ≤ c*s by positivity)]

end
end Designs.Fourier
