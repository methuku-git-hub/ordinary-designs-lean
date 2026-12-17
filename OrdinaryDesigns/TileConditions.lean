module

public import OrdinaryDesigns.TileLimit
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

def bound (k t h : ℕ) := 2+h^t+2^k

theorem local_mass (M : ℕ) [NeZero M] (ht : t < k)
    (large : k ≤ h) {u : ℝ} (up : 0 < u) (budget : 2*k*t*u ≤ l)
    (small : rate t M u h ≤ 1) (limit : (bound k t h : ℝ)*h^t*tolerance t M u h ≤ 1)
    (p : IsPacking t Q) (sep : SeparateTiles tiles) (sh : Shape h tiles) :
    LocalMass M k tiles Q l (tolerance t M u h) := by
  intro T m
  obtain ⟨H,e,rfl⟩ := sh _ m
  subst h
  have a := tile_rate M ht large up budget small
  have nb : ((hood tiles Q (tile t H)).card : ℝ) ≤ (bound k t H.card : ℝ)*H.card^t := by
    unfold bound
    exact_mod_cast (hood_bound p sep sh (tile t H)).trans (Nat.mul_le_mul_left _
      (tile_size_bound sh m))
  have b := (mul_le_mul_of_nonneg_right nb (tol_pos _ _ _ _)).trans limit
  exact (mul_le_mul a (exp_le_exp.mpr b) (exp_pos _).le
    (mul_nonneg (by positivity) (rate_pos _ _ _ _))).trans_eq (by unfold tolerance; ring)

/-- The detection estimate is needed just on minimum-weight words. -/
def Detect (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (Q : Family n k) (γ : ℝ) :=
  ∀ f ∈ reps M k tiles A, γ * wt f ≤ (detects Q f).card

theorem decay_bound {γ : ℝ} (rp : 0 < r) (rs : r < 1) (d : 0 ≤ δ)
    (pay : 2*δ*(bound k t h : ℝ) ≤ l) (gain : 3*l ≤ -log r * γ)
    (p : IsPacking t Q) (sep : SeparateTiles tiles) (sh : Shape h tiles)
    (det : Detect M tiles A Q γ) :
    Decays M tiles A Q r (1+2*δ) l := by
  intro f m
  have b : ((hood tiles Q (supp f)).card : ℝ) ≤ (bound k t h : ℝ)*wt f := by
    unfold bound wt
    exact_mod_cast hood_bound p sep sh (supp f)
  have toll : ((hood tiles Q (supp f)).card : ℝ)*(2*δ) ≤ l*wt f := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*δ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg _)
  have a := mul_le_mul_of_nonpos_right (det f (mem_filter.mp m).1) (log_neg rp rs).le
  have g := mul_le_mul_of_nonneg_right gain (Nat.cast_nonneg (wt f))
  have c : 1+2*δ ≤ exp (2*δ) := by rw [add_comm]; exact add_one_le_exp _
  unfold cost
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c _) (by positivity)).trans
  rw [← exp_nat_mul,← exp_log rp,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith

/-- All estimates that depend on the tile size alone hold uniformly
before the reference density is fixed. -/
theorem large_tile (k t M : ℕ) {u b : ℝ} (up : 0 < u) (lp : 0 < l) (bp : 0 < b) :
    ∀ᶠ h : ℕ in atTop, k ≤ h ∧ rate t M u h ≤ 1 ∧
      (bound k t h : ℝ)*h^t*tolerance t M u h ≤ 1 ∧
      2*tolerance t M u h ≤ b ∧ 2*tolerance t M u h ≤ 1 ∧
      2*tolerance t M u h*(bound k t h : ℝ) ≤ l := by
  have d : Tendsto (fun h => 2*tolerance t M u h) atTop (𝓝 0) := by
    simpa only [mul_zero,pow_zero,one_mul] using (tol_zero 0 t M up).const_mul 2
  have a : Tendsto (fun h => 2*tolerance t M u h*(bound k t h : ℝ)) atTop (𝓝 0) := by
    have z := (hood_zero 0 k t M up).const_mul 2
    rw [mul_zero] at z
    refine z.congr' (Eventually.of_forall fun h => ?_)
    unfold bound
    ring
  filter_upwards [eventually_ge_atTop k,(rate_zero t M up).eventually (ge_mem_nhds zero_lt_one),
    (hood_zero t k t M up).eventually (ge_mem_nhds zero_lt_one),
    d.eventually (ge_mem_nhds bp),d.eventually (ge_mem_nhds zero_lt_one),
    a.eventually (ge_mem_nhds lp)] with h s d e f g j
  exact ⟨s,d,e,f,g,j⟩

end
end Designs.Fourier
