module

public import OrdinaryDesigns.PatternCounts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A : Finset α} {I : Finset ι} {V : ι → Finset α}
  {P : ι → Finset α → Prop} {p a s δ C : ℝ} {n : ℕ}

variable {u : ℝ}

theorem quadratic (hp : 0 ≤ p) (up : 0 ≤ u) (cp : 0 ≤ C)
    (small : ∀ i ∈ I, p*((V i).card:ℝ) ≤ C)
    (ap : 0 ≤ a) (limit : ∀ x ∈ A, a*(hits I V x).card ≤ C*u) :
    ∑ x ∈ A, p*(a*(hits I V x).card)^2 ≤ C*u*a*(I.card*C) := by
  have total : p * ∑ x ∈ A, ((hits I V x).card : ℝ) ≤ I.card*C := by
    rcases hp.eq_or_lt with h|h
    · rw [← h,zero_mul]; positivity
    apply (mul_le_mul_of_nonneg_left (total_hits A (C := C/p)
      (fun i m => (le_div_iff₀' h).mpr (small i m))) h.le).trans_eq
    field_simp
  apply le_trans _ (mul_le_mul_of_nonneg_left total (show 0 ≤ C*u*a by positivity))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro x h
  rw [sq,mul_left_comm (C*u*a) p,mul_assoc (C*u)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (limit x h) (by positivity)) hp

/-- A bound on the expected number of bits read suffices even for
events that inspect many independent rare bits. -/
theorem sparse_tail (hp : 0 ≤ p) (hp' : p ≤ 1) (up : 0 < u) (cp : 0 ≤ C)
    (one : C*u ≤ 1) (budget : 2*C^2*u ≤ δ)
    (ne : I.Nonempty) (use : Uses I V P)
    (small : ∀ i ∈ I, p*((V i).card:ℝ) ≤ C)
    (rare : ∀ x ∈ A, n*((hits I V x).card:ℝ) ≤ C*I.card)
    (low : ∀ i ∈ I, s ≤ pr A p (P i)) :
    pr A p (fun X => count I P X < (s-δ)*I.card) ≤ exp (-(u*δ/2*n)) := by
  let a := u*n/I.card
  have ap : 0 ≤ a := by unfold a; positivity
  have num : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have eq : a*I.card = u*n := div_mul_cancel₀ _ num.ne'
  have lim (x) (m : x ∈ A) : a*(hits I V x).card ≤ C*u := by
    apply (mul_le_mul_iff_left₀ num).mp
    calc
      _ = a*I.card*(hits I V x).card := by ring
      _ ≤ _ := by rw [eq]; linarith [mul_le_mul_of_nonneg_left (rare x m) up.le]
  have z := Coin.bounded hp hp' (change use ap A) (fun x m => (lim x m).trans one)
  let E := fun X => count I P X < (s-δ)*I.card
  let r := -a*((s-δ)*I.card)
  have le : exp r * pr A p E ≤ Coin.mean A p (fun X => exp (-a*count I P X)) := by
    rw [← Coin.indicator,← Coin.linear]
    apply Coin.mono hp hp'
    intro X _
    split
    next b =>
      rw [mul_one]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt b) (neg_nonpos.mpr ap))
    rw [mul_zero]; exact (exp_pos _).le
  apply (mul_le_mul_iff_right₀ (exp_pos r)).mp
  apply (le.trans z).trans
  rw [← exp_add,exp_le_exp,Coin.linear]
  have upper := quadratic hp up.le cp small ap lim
  have v := mul_le_mul_of_nonpos_left (mean_count A p low) (neg_nonpos.mpr ap)
  apply (add_le_add v upper).trans
  unfold r
  calc
    _ = -a*((s-δ)*I.card) + (C^2*u-δ)*(a*I.card) := by ring
    _ ≤ _ := by rw [eq]; linarith [mul_le_mul_of_nonneg_right budget (show 0 ≤ u*n by positivity)]

theorem tail (hp : 0 ≤ p) (hp' : p ≤ 1) (up : 0 < u) (cp : 0 ≤ C)
    (one : C*u ≤ 1) (budget : 2*C^2*u ≤ δ)
    (ne : I.Nonempty) (use : Uses I V P)
    (small : ∀ i ∈ I, ((V i).card:ℝ) ≤ C)
    (rare : ∀ x ∈ A, n*((hits I V x).card:ℝ) ≤ C*I.card)
    (low : ∀ i ∈ I, s ≤ pr A p (P i)) :
    pr A p (fun X => count I P X < (s-δ)*I.card) ≤ exp (-(u*δ/2*n)) := by
  apply sparse_tail hp hp' up cp one budget ne use _ rare low
  exact fun i m => (mul_le_of_le_one_left (Nat.cast_nonneg _) hp').trans (small _ m)

theorem constants (cp : 0 < C) (dp : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ C*u ≤ 1 ∧ 2*C^2*u ≤ δ := by
  exact ⟨min (1/C) (δ/(2*C^2)),by positivity,
    (le_div_iff₀' cp).mp (min_le_left _ _),
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)⟩

end
end Designs.Pattern
