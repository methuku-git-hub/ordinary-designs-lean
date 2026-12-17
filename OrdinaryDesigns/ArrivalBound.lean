module

public import OrdinaryDesigns.ArrivalWords
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Poisson
open Finset Real Filter Topology Draw
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [DecidableEq β] {A B : Finset β} {i : β}
  {f g : Finset β → Prop} {x u p R : ℝ} {m : ℕ}

def extra (N m : ℕ) (R x : ℝ) := (R⁻¹)^m*exp (R*N*x)

theorem extra_step (N m : ℕ) (hp : 0 < R) (x : ℝ) :
    HasDerivAt (extra N (m+1) R) (N*extra N m R x) x := by
  have h := ((((hasDerivAt_id' x).const_mul (R*N)).exp).const_mul ((R⁻¹)^(m+1)))
  unfold extra
  convert h using 1
  rw [pow_succ]
  field_simp

variable [Fintype α] [Nonempty α]

def slack (v : α ↪ β) (m : ℕ) (R : ℝ) (f : Finset β → Prop) (x : ℝ) :=
  value (univ.image v) f x + extra (univ.image v).card m R x -
    exp ((univ.image v).card*x) * miss v m f

theorem step (v : α ↪ β) (m : ℕ) (hp : 0 < R) (f : Finset β → Prop) (x : ℝ) :
    HasDerivAt (slack v (m+1) R f)
      (∑ i ∈ univ.image v, slack v m R (place i f) x) x := by
  let S := univ.image v
  have e := ((hasDerivAt_id' x).const_mul (S.card:ℝ)).exp
  have h := ((value_deriv S f x).add (extra_step S.card m hp x)).sub
    (e.mul_const (miss v (m+1) f))
  unfold slack
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,miss_sum,sum_const,nsmul_eq_mul]
  convert h using 1
  unfold S
  ring

theorem nonneg (v : α ↪ β) (r : 1 ≤ R) (m : ℕ) (d : Down f) (z : 0 ≤ x) :
    0 ≤ slack v m R f x := by
  have rp : 0 < R := by linarith
  induction m generalizing f x with
  | zero =>
    have le : exp ((univ.image v).card*x) ≤ extra (univ.image v).card 0 R x := by
      rw [extra,pow_zero,one_mul,exp_le_exp]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) r) z
    exact sub_nonneg.mpr ((mul_le_of_le_one_right (exp_pos _).le (miss_le _ _ _)).trans
      (le.trans (le_add_of_nonneg_left (value_pos _ _ z))))
  | succ m ih =>
    have grow : MonotoneOn (slack v (m+1) R f) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun y _ => (step v m rp f y).continuousAt.continuousWithinAt)
        (fun y _ => (step v m rp f y).hasDerivWithinAt)
      exact fun y hy => sum_nonneg fun i _ => ih (d.next i) (interior_subset hy)
    apply le_trans _ (grow (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) z z)
    rw [slack,start,mul_zero,exp_zero,one_mul]
    have pos : 0 ≤ extra (univ.image v).card (m+1) R 0 := by unfold extra; positivity
    linarith [down_zero d v (m+1)]

/-- Comparison between m draws with replacement and independent
inclusion. The free parameter R permits arbitrarily large polynomial
accuracy even when m is a small multiple of log n. -/
theorem one_row (v : α ↪ β) (r : 1 ≤ R) (m : ℕ) (d : Down f) (z : 0 ≤ x) :
    miss v m f ≤ pr (univ.image v) (tick x) f + extra (Fintype.card α) m R x := by
  have h := nonneg v r m d z
  rw [slack,value,sub_nonneg] at h
  rw [← card_univ,← card_image_of_injective _ v.injective]
  apply (mul_le_mul_iff_right₀ (exp_pos ((univ.image v).card*x))).mp
  rw [mul_add]
  apply h.trans
  apply add_le_add le_rfl
  have rp : 0 < R := by linarith
  exact le_mul_of_one_le_left (by unfold extra; positivity)
    (one_le_exp_iff.mpr (by positivity))

end
end Designs.Poisson
